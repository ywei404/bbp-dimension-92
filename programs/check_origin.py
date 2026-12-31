"""Check the two length-eight blocks and their recombination by exact arithmetic.

The argument bounds and Baker's theorem are used in the manuscript. This
calculation verifies the algebraic steps and the printed rational vectors.
"""
from paper_input import PAPER
from fractions import Fraction as Q
import json, re
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run without -O to keep the assertions enabled.')
ROOT=Path(__file__).resolve().parent
text=(ROOT/PAPER).read_text(encoding='utf8')
table={r['id']:r for r in json.loads((ROOT/'catalogue.json').read_text(encoding='utf8'))}
source=text.split(r'\label{eq:origin}',1)[1].split(r'\end{equation}',1)[0]
compact=re.sub(r'\s','',source)
assert r'\pi=\sqrt{\sqrt2-1}\sum_{n=0}^{\infty}' in compact
pattern=r'\\frac\{\(-1\)\^n\}\{(\d+)\^n\}\\left\[(.*?)\\right\]'
parts=re.findall(pattern,compact)
assert len(parts)==2 and compact.count(r'\frac')==8 and r'&+\frac{(-1)^n}{64^n}' in compact
def coeffs(src):
    out={}
    for term in re.split(r'\+\\frac',src.replace(r'\frac','',1)):
        t=re.fullmatch(r'(\d+)\{(?:(\d+)\()?8n\+([1357])\)?\}',term)
        assert t,term
        p,q,r=t.groups()
        assert int(r) not in out
        out[int(r)]=Q(int(p),int(q or 1))
    return [out.get(r,Q()) for r in range(1,8,2)]
assert [int(b) for b,_ in parts]==[4,64]
first,second=(coeffs(src) for _,src in parts)
assert first==[4,2,0,1] and second==[0,Q(1,2),Q(1,4),Q(1,16)]

# Arithmetic in Q(i), stored as pairs. Here a^2 = 1+i.
one=(Q(1),Q(0))
ii=(Q(0),Q(1))
w=(Q(1),Q(1))
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def power(x,n):
    if n<0:
        u,v=x
        return power((u/(u*u+v*v),-v/(u*u+v*v)),-n)
    y=one
    for _ in range(n):
        y=mul(y,x)
    return y
# The numerator plus denominator of the first Gaussian quotient, after
# division by a common factor, vanishes since 1-i times a^2 is 2.
assert mul((1,-1),w)==(2,0)
assert power(w,4)==(-4,0) and (-4)**3==-64
for j,r in enumerate(range(1,8,2)):
    c=mul(add(one,power(ii,-r)),power(w,-(r+1)//2))
    d=mul(power((1,-1),-r),power(w,-(r+1)//2))
    assert first[j]==-4*c[1] and second[j]==4*d[1]
    assert d==mul((Q(1,2**r),0),power(w,(r-1)//2))
A=[Q(0)]*24
for r,b,d in zip(range(1,8,2),first,second):
    for j in range(3):
        A[8*j+r-1]+=Q(-4)**(-j)*b
    A[3*r-1]+=3*d
def row(name):
    t=table[name]
    assert t['base']=='-64' and t['length']==24
    v=[Q()]*24
    for k,c in t['terms']:
        v[k-1]=Q(t['h'])*c
    return v
assert A==row('R93')==[x+y for x,y in zip(row('R17'),row('R18'))]
assert A[8]==Q(1,2)
display=text.split(r'\label{mid:ancestor}',1)[1].split(r'\end{equation}',1)[0]
values=re.search(r'=\(([-\d,]+)\)',display).group(1)
assert [16*x for x in A[::2]]==list(map(int,values.split(',')))
print('PASS: both signed bases, 8 odd coefficients, all 24 merged entries, R93 = R17 + R18.')
