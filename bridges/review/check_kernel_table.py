"""Exact rational check of the local-polynomial to short-row map in Proposition 30.
Run from the audit folder with python -B check_kernel_table.py REPO [OUTDIR] [EXPANDED].
No numeric dilogarithm values are used. The output is an external calculation.
"""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import sys, re, csv
from check_rows import check, audit

def divide(a,b):
    # Descending powers, monic polynomials.
    a=a[:]
    q=[]
    for i in range(len(a)-len(b)+1):
        v=a[i];q.append(v)
        for k,bk in enumerate(b):a[i+k]-=v*bk
    check(not any(a),'exact polynomial division')
    return q

def trace(poly,c,N):
    # beta runs over roots. z=1/beta. Return sum beta^k by Newton's identities.
    d=len(poly)-1
    check(poly[0]==1 and poly[-1]!=0,'monic factor')
    # Divisibility by Y^N - c^(N/2) verifies the common exponential period.
    divide([1]+[0]*(N-1)+[-c**(N//2)],poly)
    @lru_cache(None)
    def t(k):
        if k==0:return F(d)
        w=poly if k>0 else [F(a)/poly[-1] for a in reversed(poly)]
        s=1 if k>0 else -1
        j=abs(k)
        return -sum(w[r]*t(k-s*r) for r in range(1,min(d,j-1)+1))-(j*w[j] if j<=d else 0)
    return t

def dyadic(text):
    paragraph=text.split('Coefficients in the local bases')[1].split(r'\bottomrule')[0]
    rows=re.findall(r'& \$([^$]+)\$',paragraph)
    check(len(rows)==12,'§12 vector count')
    dims=[2,2,2,2,4,4,8]
    result=[]
    for eq in rows[:7]:
        pairs=re.findall(r'([+-]?)(\d*)e_\{?(\d+)\}?',eq)
        check(''.join(a+b+'e_'+c for a,b,c in pairs)==eq.replace('{','').replace('}',''),'vector parser')
        v={int(j):(-1 if sign=='-' else 1)*int(b or '1') for sign,b,j in pairs}
        check(len(v)==len(pairs) and max(v)<24,'dyadic coordinates')
        result.append([{j:v[i+j] for j in range(d) if i+j in v} for i,d in zip((0,2,4,6,8,12,16),dims)])
    return result

def local_rows(text):
    # The orbit order, norm and degree identify the split factors in §12.
    c=F(2)
    y20=divide([1]+[0]*4+[-8]+[0]*4+[32],[1,2,2])
    p=[[1,0,-2],[1,0,2],[1,-2,2],[1,2,2],[1,0,-2,0,4],[1,-2,2,-4,4],y20]
    check([abs(sum(f)) for f in p]==[1,3,1,5,3,1,5],'dyadic norms')
    yield c,120,p,dyadic(text),['z8','zr','zi','extra1','extra2','extra3','extra4']
    yield F(3),24,[[1,0,-3],[1,0,3],[1,-3,3]],[
      [{0:2},{0:-1},{0:-1}],[{},{1:1},{0:3,1:-2}]],['d3','t3']
    c=F(3,2)
    yield c,24,[[1,0,-c],[1,-3,3+c,-3*c,c*c]],[
      [{0:-2},{0:1}],[{},{2:1,-2:-c*c,1:-1,-1:c}]],['d5','t32']
    c=F(4,3)
    yield c,12,[[1,0,-c],[1,-2,c]],[[{0:-1},{0:1}]],['d4']

def arrays(src):
    def lean(m):return (src/(m+'.lean')).read_text('utf8')
    for name,B in [('z8',16),('zr',-1024),('zi',-1024),('extra1',4096),('extra2',4096),('extra3',4096),('extra4',4096),('d3',729),('d4',F(4,3)**6),('d5',F(3,2)**12)]:
        s=lean('MixRows' if name.startswith('d') else 'ShortRows')
        a,b=re.search(r'def '+name+r' \(j : ℕ\).*?:=\s*\(([0-9/]+)\) \* \(\(\[([^]]+)\]',s,re.S).groups()
        yield name,([F(a)*int(j) for j in b.split(',')],F(B))
    # ShortLog.K uses 1, sqrt(3), i, i*sqrt(3).
    def prod(x,y):
        a,b,c,d=x;e,f,g,h=y
        return a*e+3*b*f-c*g-3*d*h,a*f+b*e-c*h-d*g,a*g+3*b*h+c*e+3*d*f,a*h+b*g+c*f+d*e
    s=lean('LogGridRows')
    def point(key):return tuple(map(F,re.search('def '+key+r' : K := ⟨([^⟩]+)',s)[1].split(',')))
    for name,a,b,B in [('t3','y1','y2',F(3)**12),('t32','q1','q2',F(3,2)**12)]:
        z,w=point(a),point(b)
        x=y=(1,0,0,0)
        v=[]
        for j in range(24):
            x=prod(x,z);y=prod(y,w)
            v.append(3*(y[3]-x[3])) # rational part of i sqrt(3) (z^j - w^j)
        check(x==y==(1/B,0,0,0),'atom period')
        yield name,(v,B)

def solve(cols,y):
    a=[list(map(F,row)) for row in zip(*cols,y)]
    n=len(cols)
    for j in range(n):
        i=next(i for i in range(j,len(a)) if a[i][j])
        a[j],a[i]=a[i],a[j]
        q=a[j][j]
        a[j]=[x/q for x in a[j]]
        for k in range(len(a)):
            if k!=j and a[k][j]:
                q=a[k][j]
                a[k]=[x-q*b for x,b in zip(a[k],a[j])]
    check(all(not any(r) for r in a[n:]),'outside span')
    result=[r[-1] for r in a[:n]]
    check(all(sum(c[i]*x for c,x in zip(cols,result))==v for i,v in enumerate(y)),'residual')
    return result

def integrals(data,src):
    """Coefficient bridge for Proposition 31, with no use of quadrature."""
    sc=(src/'ShortCert.lean').read_text('utf8')
    def mul(z,w):
        a,b=z; x,y=w
        return a*x-b*y,a*y+b*x
    def power(z,k):
        w=(F(1),F(0))
        for _ in range(k):w=mul(w,z)
        return w
    z=(F(1,2),F(1,2))
    y=power(z,2);w=tuple(-a for a in power(z,5))
    for label,(r,i) in [('Z',z),('Zsq',y),('Zneg5',w)]:
        coeff=tuple(map(F,re.search('def '+label+r' : K := ⟨([^⟩]+)',sc)[1].split(',')))
        check(coeff==(r,0,i,0),label)
    for label,part,terms in [
            ('z8',0,[(1,1,z),(2,F(-1,2),(F(1,2),F(0)))]),
            ('zr',0,[(2,2,y),(5,-1,w),(1,1,z)]),
            ('zi',1,[(2,2,y),(5,-1,w),(1,-1,z)])]:
        v,B=data[label]
        for m,a,t in terms:
            check(len(v)%m==0 and power(t,len(v)//m)==(1/B,0),'period '+label)
        for j,b in enumerate(v,1):
            # j times the coefficient of x^j in sum a * ell(t x^m).
            check(b==sum(a*m*power(t,j//m)[part] for m,a,t in terms if j%m==0),(label,j))
    # The combined function uses the conjugate of z. Integration divides
    # each j-th coefficient by j. Thus 5*(2/2,-1/5,1) = (5,-1,5).
    check([5*F(a,m) for a,m in [(2,2),(-1,5),(1,1)]]==[5,-1,5],'weights')
    check((5*F(3,80),-5*F(1,5))==(F(3,16),-1),'target')

def check_table(text,src):
    t=text.split(r'\label{b:twelve}')[1].split(r'\bottomrule')[0]
    table=[re.findall(r'\$([^$]+)\$',l) for l in t.splitlines() if '&' in l and 'Vector' not in l]
    check(len(table)==12,'printed entries')
    vals=dict(z8=(F(1,32),0,0),zr=(F(3,80),0,0),zi=(0,F(-1,5),0),
              extra1=(F(1,72),0,0),extra2=(F(1,36),0,0),extra3=(0,F(1,3),0),
              extra4=(0,0,F(-5,12)),d3=(1,0,0),t3=(0,0,F(1,6)),d5=(1,0,0),t32=(0,0,F(-5,12)),d4=(1,0,0))
    def read_odd(x):
        if x=='0':return 0,0
        items=re.findall(r'([+-]?)(\d*)([GJ])(/?\d*)',x)
        check(''.join(''.join(a) for a in items)==x,'G,J grammar')
        return tuple(sum((-1 if sign=='-' else 1)*F(int(a or 1),int(b[1:] or 1)) for sign,a,z,b in items if z==w) for w in 'GJ')
    data=dict(arrays(src))
    integrals(data,src)
    cubic=(src/'CubicBasis.lean').read_text('utf8')
    for i in '345':
        h,arr=re.search('def coefD'+i+r' \(j : ℕ\).*?:=\s*\(([0-9/]+)\) \* \(\(\[([^]]+)\]',cubic,re.S).groups()
        check(data['d'+i][0]==[F(h)*int(x) for x in arr.split(',')],'coefD'+i)

    out=[]
    for c,N,poly,rows,names in local_rows(text):
        tt=[trace(a,c,N) for a in poly]
        cols=[]
        for key in names:
            v,B=data[key]
            check(N%len(v)==0 and B**(N//len(v))==c**(N//2),'period')
            cols.append([v[j%len(v)]/B**(j//len(v)) for j in range(N)])
        for i,parts in enumerate(rows,1):
            line=table[len(out)]
            if i==1:check(F(line[0])==c,'radix')
            check(int(line[-3])==i,'order')
            answers=[];forms=[]
            for sign in [1,-1]:
                # A(beta) and A(conj beta) evaluated at beta with conj beta = c/beta.
                y=[sum(x*(t(k-j)+sign*c**k*t(-k-j))/2 for t,p in zip(tt,parts) for k,x in p.items()) for j in range(1,N+1)]
                solution=solve(cols,y)
                forms.append(' + '.join(str(q)+'*'+key for key,q in zip(names,solution) if q).replace('+ -','- ') or '0')
                answers.append(tuple(sum(v*vals[k][h] for k,v in zip(names,solution)) for h in range(3)))
            check(answers==[(F(line[-2]),0,0),(0,*read_odd(line[-1]))],(c,i,forms,answers,line))
            out.append([str(c),i,N,*forms,str(answers[0][0]),str(answers[1][1]),str(answers[1][2]),'Exact coefficient match'])
    return out

fields=['Radix','Local index','Length','Even combination','Odd combination','pi^2','G','J','Check']
if __name__=='__main__':
    if len(sys.argv) not in [2,3,4]:sys.exit('Usage: python -B check_kernel_table.py REPO [OUTPUT_DIRECTORY] [EXPANDED]')
    repo=Path(sys.argv[1]).resolve()
    src=Path(sys.argv[3]).resolve() if len(sys.argv)==4 else repo/'lean/build'
    audit(repo,src)
    result=check_table((repo/'paper/BBP_Dimension_92.tex').read_text('utf8'),src)
    with ((Path(sys.argv[2]) if len(sys.argv)>2 else Path.cwd())/'kernel_table.csv').open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f);w.writerow(fields);w.writerows(result)
    print('Proposition 30: matched all 12 pairs of projections by exact arithmetic. Proposition 31: three periodic coefficient identities matched.')
