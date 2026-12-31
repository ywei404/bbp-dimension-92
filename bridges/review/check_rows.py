"""Compare the actual TeX rows to Lean statements and archived coefficient exports.
Usage: python -B check_rows.py PATH_TO_REPOSITORY [OUTPUT_DIRECTORY] [EXPANDED]
First run python -B lean/compact.py in the repository. Standard library only.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib, csv, json, sys, re, ast

def check(cond, message):
    if not cond:
        raise ValueError(message)

def val(x):
    s = x.strip().strip('$').replace(r'\cdot','*').replace(' ','')
    s = re.sub(r'\^\{(\d+)\}',r'**\1',s)
    def Q(t):
        if isinstance(t,ast.Constant) and type(t.value) is int: return F(t.value)
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):return -Q(t.operand)
        if isinstance(t,ast.BinOp):
            a,b = Q(t.left),Q(t.right)
            if isinstance(t.op,ast.Div):return a/b
            if isinstance(t.op,ast.Mult):return a*b
            if isinstance(t.op,ast.Pow) and b.denominator==1 and abs(b)<=100:return a**int(b)
        raise ValueError(x)
    return Q(ast.parse(s,mode='eval').body)

def normalized_tex(x):
    # Transcribe only the finite grammar used in the three appendices.
    x=x.replace(r'\sqrt3','√3').replace(r'\pi','π').replace('\\','')
    x=re.sub(r'sqrt\{(\d+)\}',r'√\1',x)
    x=re.sub(r'\^\{(.*?)\}',r'^(\1)',x)
    x=re.sub(r'W_\{(\d+)\}\((\d+)\)',r'W\1(\2)',x)
    return x.replace(' ','')

def normalized_lean(x):
    s=''.join(x.replace('Real.','').split())
    s=re.sub(r'\(\((\d+):ℕ\):ℝ\)',r'\1',s)
    s=re.sub(r'\((\d+(?:/\d+)?):ℝ\)',lambda m:m[0].replace(':ℝ','') if '/' in m[1] else m[1],s)
    s=s.replace(':ℝ','').replace('sqrt','√').replace('pi','π')
    s=re.sub(r'\(sin\((\d+)\*π/7\)\)⁻¹',lambda m:'csc('+('' if m[1]=='1' else m[1])+'π/7)',s)
    s=s.replace('(2^(1/3))^2','2^(2/3)')
    s=re.sub(r'\(∑j∈Finset\.Icc1\((11|13)/2\),\(w\1j\)\*sin\(2\*π\*(\d+)\*j/\1\)\)',r'W\1(\2)',s)
    return s.replace('*','')

def audit(root,src):
    txt=lambda p:p.read_text(encoding='utf8')
    tex=txt(root/'paper/BBP_Dimension_92.tex')
    check(tex==txt(src/'manuscript/BBP_Dimension_92.tex'),'TeX copy')
    check(hashlib.sha256((root/'paper/BBP_Dimension_92.tex').read_bytes()).hexdigest()=='569e3a85f47d660268d6c1db10b4a527d1b9bdfc82d12f390a399303733f816a','edition')
    for path,h in json.loads(txt(src/'SHA256.json')).items():
        check(hashlib.sha256((src/path).read_bytes()).hexdigest()==h,path)
    sharp=txt(src/'SharpBasis.lean')
    principal=txt(src/'PrincipalData.lean')
    cubic=txt(src/'CubicTen.lean')
    plane=txt(src/'PlaneFinish.lean')
    table={}; offsets={}; vec_line={}
    active=None
    for i,l in enumerate(tex.splitlines(),1):
        m=re.search(r'\\hypertarget\{(?:val-|dv-)([RD]\d+)\}',l)
        if m:
            cells=[c.strip().strip('$') for c in l.split('&')]
            check(m[1] not in table,m[1])
            table[m[1]]=(i,val(cells[2]),int(cells[3]),cells[4],val(cells[5]),int(cells[6]))
        m=re.search(r'\\hypertarget\{(?:vec-|dc-)([RD]\d+)\}',l)
        if m:
            active=m[1]
            check(active not in offsets,active)
            offsets[active]={};vec_line[active]=i
        if active and (m or l.lstrip().startswith('&')):
            cells=[c.strip() for c in l.rstrip().removesuffix('\\\\').split('&')[1:]]
            check(len(cells)%2==0,(active,i))
            for r,c in zip(cells[::2],cells[1::2]):
                if not r and not c:continue
                j=int(r)
                check(j not in offsets[active] and val(c).denominator==1 and val(c)!=0,(active,j))
                offsets[active][j]=val(c)
        if r'\bottomrule' in l:active=None
    check(len(table)==len(offsets)==114,'TeX inventory')
    for p in (11,13):
        v=re.findall(r'w_\{'+str(p)+r'\}\s*(?:&)?=\(([^)]+)\)',tex)
        w=re.search(r'def w'+str(p)+r' .*?\[0,([^]]+)\]',sharp)[1]
        check(len(v)>=2 and all(x.replace(' ','')==w for x in v),('weights',p))
    st=sharp.split('theorem stars_catalogue :')[1].split(':=')[0]
    star=re.findall(r'HasSum \(term 1 (\S+) (\d+) (A\d+)\) \((.*?)\s*\*\s*(?:Real\.pi|π)\)',st)
    dt=cubic.split('theorem degree_two_catalogue :')[1].split(':=')[0]
    double=[a.strip() for a in dt.split('∧')]
    check(len(star)==12 and len(double)==10,'sum inventories')
    check('HasSum (term 1 (base i) (len i) (num i)) (rows i * π)' in principal,'has92')
    branches=re.findall(r'· exact (.+)',principal.split('theorem has92')[1])
    check(len(branches)==92,'has92 branches')
    allrows=[]
    for kind,file,log,count in [('R','catalogue','CatalogueAudit',104),('D','degree_two','DegreeAudit',10)]:
        catalogue=json.loads(txt(root/'programs'/(file+'.json')))
        exports=[l for l in txt(src/'records'/(log+'.log')).splitlines() if l.startswith('ROW ')]
        check(len(catalogue)==len(exports)==count,kind)
        for j,(row,l) in enumerate(zip(catalogue,exports),1):
            tag=kind+str(j)
            i,B,N,L,h,nz=table[tag]
            check((row['id'],F(row['base']),row['length'],row['lambda_tex'],F(row['h']))==(tag,B,N,L,h),tag+' parameters')
            expected=offsets[tag]
            check(len(expected)==len(row['terms'])==nz and expected=={int(k):F(v) for k,v in row['terms']},tag+' printed coefficients')
            _,num,base,length,sparse=l.split()
            check((j,B,N)==(int(num),F(base),int(length)),tag+' export')
            pairs=[a.split('=') for a in sparse.split(',')]
            actual={int(k):F(q) for k,q in pairs}
            check(len(pairs)==len(actual)==nz and all(1<=k<=N for k in set(actual)|set(expected)),tag+' support')
            for k in range(1,N+1):
                check(h*expected.get(k,0)==actual.get(k,0),(tag,k))
            if kind=='R' and j<=92:
                mat=re.search(r'theorem value'+str(j)+r'\s*:\s*rows\s+'+str(j-1)+r'\s*=\s*(.*?)\s*:=',sharp,re.S)
                check(mat,tag+' value theorem')
                expr=' '.join(mat[1].split())
                check(branches[j-1]=='first'+str(j) if j<=5 else branches[j-1].startswith('withValue value'+str(j)+' '),tag+' has92 case')
                witness=f"PrincipalData.has92[{j-1}] via {branches[j-1]} and SharpBasis.value{j}"
                loc='SharpBasis.lean:'+str(sharp.count('\n',0,mat.start())+1)
            elif kind=='R':
                b,n,a,expr=star[j-93]
                check((val(b),int(n),a)==(B,N,'A'+str(j)),tag+' star')
                witness=f'stars_catalogue conjunct {j-92}'
                loc='SharpBasis.lean:'+str(sharp[:sharp.index('theorem stars_catalogue :')].count('\n')+1)
            else:
                match=re.fullmatch(r'HasSum \(term 2 (\S+) (\d+) (\w+)\) \((.*?)\)',double[j-1],re.S)
                b,n,a,result=match.groups()
                check((val(b),int(n),a)==(B,N,'d7' if j==7 else 'coefD'+str(j)),tag+' degree two')
                check(result.endswith('π^2'),tag)
                expr=result.removesuffix('π^2').rstrip().removesuffix('*').strip() or '1'
                witness=f'degree_two_catalogue conjunct {j}'
                loc='CubicTen.lean:'+str(cubic[:cubic.index('theorem degree_two_catalogue :')].count('\n')+1)
            check(normalized_tex(L)==normalized_lean(expr),(tag,L,expr,normalized_tex(L),normalized_lean(expr)))
            allrows.append([tag,i,vec_line[tag],str(B),N,L,str(h),nz,witness,loc,expr,'Matched'])
    for j in range(1,7):
        m=re.search(r'\\hypertarget\{type-L'+str(j)+r'\}.*',tex)
        _,n,b,x,h,c=[v.strip().strip('$') for v in m[0].removesuffix('\\\\').split('&')]
        vec=[val(h)*F(w) for w in c[1:-1].split(',')]
        r=re.search(r'theorem L'+str(j)+r'_sum\s*:\s*HasSum \(term (\S+) (\d+) !\[([^\]]+)\]\)\s*\((.*?) \* π\)',plane,re.S)
        check((int(n),val(b),vec,normalized_tex(x))==(int(r[2]),val(r[1]),[F(a.strip()) for a in r[3].split(',')],normalized_lean(r[4])),('plane',j))
        i=tex.count('\n',0,m.start())+1
        allrows.append([f'L{j}',i,i,b,int(n),x,h,sum(bool(a) for a in vec),f'L{j}_sum','PlaneFinish.lean:'+str(plane.count('\n',0,r.start())+1),r[4],'Matched'])
    for j in range(1,121):
        t,k=divmod(j//3-1,8)
        predicted=9*F(1,16)**t*table['D2'][4]*offsets['D2'].get(k+1,0) if j%3==0 else 0
        check(table['D8'][4]*offsets['D8'].get(j,0)==predicted,('D8 lift',j))
    # Table of six pairs. Angles are measured in units of pi/12.
    admit=txt(src/'AdmitTable.lean')
    mix=txt(src/'MixRows.lean')
    def array(text,name):
        return re.search('def '+name+r' : Row .*?!\[([^]]+)\]',text)[1].split(',')
    def angle(t):
        return 0 if t=='0' else F(12,int(t.split('/')[1]))
    extracted=re.findall(r'(?m)^(\d+) & (\d+) & (\d+) & (\d+) & \$(\d+/\d+)\$ & \\hyperlink\{type-L(\d+)\}\{L\6\} & \\hyperlink\{type-D(\d+)\}\{D\7\}',tex)
    check(len(extracted)==6,'angle rows')
    for r,(b,d,t,p,q,l,k) in enumerate(extracted):
        u,v=angle(array(admit,'beta')[r]),angle(array(admit,'delta')[r])
        check((u,v,6-u-v,6-u+v,F(array(admit,'qrow')[r]))==(int(b),int(d),int(t),int(p),F(q)),('angles',r))
        check(int(k)==r+1 and int(l)==[2,3,1,4,6,5][r],('links',r))
        check((int(array(mix,'len')[r]),F(array(mix,'base')[r]))==(table['D'+k][2],table['D'+k][1]),('pair type',k))
    # Check the two mixed rows, the integer scale and both ways of packing.
    basis=txt(src/'CubicBasis.lean')
    def pick(tag,j):return table[tag][4]*offsets[tag].get(j,0)
    def packed(a,B,n):
        q,r=divmod(n-1,len(a))
        return a[r]/F(B)**q
    raw=tex.split(r'\label{toc:sec19.4}')[1].split(r'\bottomrule')[0]
    signed=re.findall(r'(?m)^\$(\d+)\$ & \$(-?\d+)\$ & \$(\d+)\$ & \$(-?\d+)\$',raw)
    check(len(signed)==15,'signed table')
    for k in (1,2):
        v=[pick('R2'+str(k),i) for i in range(1,61)]
        a,b=re.search('def R2'+str(k)+r'.*?:=\s*([0-9/]+) \* entry \[([^]]+)\]',basis,re.S).groups()
        check(v==[F(a)*F(j.strip()) for j in b.split(',')],('R embedded',k))
        line=re.search(r'(?m)^\$'+str(k)+r'\$ & \$([0-9,]+)\$ & \$([0-9,/-]+)\$',tex.split(r'\label{cl:signed}')[1])
        fix={int(j):F(f) for j,f in zip(line[1].split(','),line[2].split(','))}
        b,d=re.search(r'def correction'+str(k)+r'.*?entry \[([^]]+)\] j(?: / (\d+))?',basis).groups()
        corr=[F(j.strip())/int(d or 1) for j in b.split(',')]
        check(len(fix)==4 and corr==[fix.get(j,0) for j in range(1,13)],('correction',k))
        sv=[32*packed(v,-1024,j+30)*(F(232,9) if j%5==0 else F(-16,3)) for j in range(1,61)]
        sp={int(t[2*k-2]):F(t[2*k-1])/64 for t in signed}
        check(len(sp)==15 and sv==[sp.get(j,0) for j in range(1,61)],('signed',k))
        for j in range(1,121):
            mixed=packed(sv,-1024,j)+(4*packed(corr,16,j//2) if j%2==0 else 0)
            check(F(9,14)*mixed==pick('D'+str(8+k),j),('mixed',k,j))
    # 34 integer weights and 68 encoded arguments. The paper has two columns.
    triples=re.findall(r'(?m)^\$(-?\d+)\$ & \$(\d{8})\$ & \$(\d{8})\$ & \$(-?\d+)\$ & \$(\d{8})\$ & \$(\d{8})\$',tex)
    tt=[tuple(map(int,t[i:i+3])) for i in [0,3] for t in triples]
    pp=re.findall(r'def row(\d+) : Row := ⟨(-?\d+),(\d+),(\d+),',txt(src/'PentTable.lean'))
    check(len(tt)==len(pp)==34 and all(int(r)==j and tuple(map(int,(a,b,c)))==tt[j-1] for j,(r,a,b,c) in enumerate(pp,1)),'34 pairs')
    return allrows

fields=['Row','TeX index line','TeX vector line','Base','Length','Multiplier TeX','h','Nonzero','Proof locator','Expanded source','Lean multiplier','Review']
if __name__=='__main__':
    if len(sys.argv) not in [2,3,4]:sys.exit('Usage: python -B check_rows.py REPO [OUTPUT_DIRECTORY] [EXPANDED]')
    repo=Path(sys.argv[1]).resolve()
    src=Path(sys.argv[3]).resolve() if len(sys.argv)==4 else repo/'lean/build'
    rows=audit(repo,src)
    with ((Path(sys.argv[2]) if len(sys.argv)>2 else Path.cwd())/'formulae.csv').open('w',newline='',encoding='utf-8-sig') as f:
        w=csv.writer(f);w.writerow(fields);w.writerows(rows)
    print('Matched 104 R rows, 10 D rows, 6 L rows, 6 pairs, 34 triples, mixed blocks, and all 360 D8-D10 positions.')
