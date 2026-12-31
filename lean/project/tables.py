"""Read the Lean exports as sparse rational arrays. Compare all offsets."""
import json, re, zipfile
from fractions import Fraction
from pathlib import Path
from hashlib import sha256

def need(p, msg):
    if not p: raise ValueError(msg)

def arrays(data,raw,kind,total):
    refs = json.loads(data)
    lines = [x for x in raw.decode("utf8").splitlines() if x.startswith("ROW ")]
    need(len(lines)==len(refs)==total,kind)
    count=0
    nz=0
    for i,(row,line) in enumerate(zip(refs,lines),1):
        _,num,base,length,sparse=line.split()
        n=int(length)
        label=kind+str(i)
        need(row['id']==label and i==int(num) and row['length']==n and
             Fraction(row['base'])==Fraction(base), label)
        def norm(entries,h):
            result={}
            for j,v in entries:
                j=int(j)
                need(j not in result and 1<=j<=n and Fraction(v), (label,j))
                result[j]=h*Fraction(v)
            return result
        expected=norm(row['terms'],Fraction(row['h']))
        actual=norm([s.split('=') for s in sparse.split(',')],1)
        for j in range(1,n+1):
            need(actual.get(j,0)==expected.get(j,0),(label,j))
        count+=n
        nz+=len(actual)
    return count,nz

def verify(root,logs):
    with zipfile.ZipFile(root/'BBP_Public_v13.zip') as z:
        need(z.testzip() is None, 'Archive CRC')
        r=arrays(z.read('catalogue.json'),(logs/'CatalogueAudit.log').read_bytes(),'R',104)
        d=arrays(z.read('degree_two.json'),(logs/'DegreeAudit.log').read_bytes(),'D',10)
        need(r==(46140,4284) and d==(454,186),(r,d))
        raw=[tuple(map(int,x.split())) for x in z.read('bbp_cubic_abel.txt').decode().splitlines()]
    ms=(root/'manuscript/BBP_Dimension_92.tex').read_text('utf8')
    digest=sha256((root/'BBP_Public_v13.zip').read_bytes()).hexdigest()
    need(all(digest[i:i+32] in ms for i in (0,32)), 'release digest')
    table=ms.split(r'\label{cb:table}')[1].split(r'\bottomrule')[0]
    pairs=[tuple(map(int,x)) for x in re.findall(r'\$(-?\d+)\$ & \$(\d{8})\$ & \$(\d{8})\$',table)]
    source=(root/'PentTable.lean').read_text('utf8')
    actual=[tuple(map(int,x)) for x in re.findall(r'(?m)^def row\d+ : Row := ⟨(-?\d+),(\d+),(\d+),',source)]
    order=re.search(r'def table : List Row := \[([^\]]+)\]',source)
    need(order and [v.strip() for v in order[1].split(',')]==['row%02d'%i for i in range(1,35)],'row order')
    need(len(raw)==34 and raw==pairs[::2]+pairs[1::2]==actual,'signed certificate')
    print('PASS  104 degree-one and 10 degree-two arrays, 46594 positions and 34 weighted pairs.')

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    verify(here,here/'records')
