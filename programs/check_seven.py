"""Exact checks for the type and coefficient arguments in Sections 15-21."""
from paper_input import PAPER
from pathlib import Path
import re
from fractions import Fraction as F
from math import gcd
from cubic_verify import coeff
from check_lifts import shifted
from odd_bounds import block,zeros
if not __debug__:
    raise RuntimeError("Run without -O")
root=Path(__file__).resolve().parent
src=(root/PAPER).read_text(encoding='utf8')
src = re.sub(r'\\hyper(?:target|link)\{type-([LD]\d+)\}\{\1\}', r'\1', src)
def vec(label):
    s=src.split('\\label{'+label+'}',1)[1].split('\\end{equation}')[0]
    return [int(x) for x in re.findall(r'-?\d+',s.split('&=(',1)[1])]
D=vec('cb:eq:dseven')
B=vec('cb:bellvec')
assert len(B)==len(D)==20
x,y=F(1),F(0)
for j in range(1,41):
    x,y=(x-y)/2,(x+y)/2
    s=(-1)**j
    scale=F(1) if j<=20 else F(-1,1024)
    # Taylor coefficients of the value, including the dilation at powers of 5.
    assert scale*D[(j-1)%20]*F(5,192)==F(16,3)*(15+10*s-25*s*(j%5==0))*x
    # Coefficients of the phase derivative, normalized to pi.
    assert scale*B[(j-1)%20]/64==(8+8*s-20*s*(j%5==0))*y
assert (x,y)==(F(1,2**20),0)
assert F(1,2)**3*F(5,2)**2==F(50,64)
print('D7 and Bellard: both printed vectors agree with exact Gaussian expansions.')
def table(marker):
    sub=src.split(marker,1)[1].split(r'\midrule',1)[1].split(r'\bottomrule',1)[0]
    return [re.findall(r'\$(-?\d+)\$',line) for line in sub.splitlines() if '&' in line]
ab=table(r'\label{cb:table}')
assert len(ab)==17
assert [' '.join(v[i:i+3]) for i in [0,3] for v in ab]==(root/'bbp_cubic_abel.txt').read_text().splitlines()
cols=table(r'\subsection{Integer coefficients for direct use}')
assert len(cols)==16
for row in cols:
    s,k,*cs=map(int,row)
    assert len(cs)==5
    for j,w in enumerate(cs):
        assert w==65536*coeff((k+j)*3+(2*s)%3,s)
signed=table(r'\subsection{The signed block in integers}')
assert len(signed)==15
for s in (1,2):
    i=2*s-2
    assert {int(v[i]):int(v[i+1]) for v in signed}=={j:64*shifted(s,j) for j in range(1,61) if shifted(s,j)}
print('Printed 34 Abel relations and length-120 and signed length-60 tables matched.')
def rank(rows):
    base={}
    for row in rows:
        r=list(map(F,row))
        for j in range(len(r)):
            if not r[j]:continue
            if j not in base:
                base[j]=[x/r[j] for x in r]
                break
            r=[x-y*r[j] for x,y in zip(r,base[j])]
    return len(base)
# Compute all seven real parts directly. For beta=sqrt(2)*exp(2pi i j/120)
# and k, the real part of beta^k equals
# 2^floor(k/2) times the real part of zeta^(jk) multiplied, for odd k,
# by zeta^15+zeta^-15. Work modulo Phi_120(X) = Phi_30(X^4).
def realval(j,row):
    b,n=block(j)
    a=[0]*120
    for k in range(n):
        for t in ((15,-15) if k%2 else (0,)):
            for sign in (1,-1):
                a[(sign*(j*k+t))%120]+=row.get(b+k,0)*2**(k//2)
    # Phi_30 = X^8+X^7-X^5-X^4-X^3+X+1.
    for k in range(119,31,-1):
        m=a[k]
        for r,c in [(0,1),(4,1),(12,-1),(16,-1),(20,-1),(28,1),(32,1)]:
            a[k-32+r]-=c*m
    assert not any(a[1:]) and a[0]%2==0
    return a[0]//2
allrows=[[realval(j,v) for j in range(120)] for v in zeros[1]]
assert rank(allrows)==4
four=[allrows[i] for i in [0,1,2,5]]
for j in range(120):
    b,n=block(j)
    exp={0:(-1,-1,-2,-3),2:(0,-1,0,0),4:(1,0,0,0),6:(0,0,0,-1),
         8:(0,1,0,0),12:(0,0,1,0),16:(0,0,0,1)}
    assert tuple(row[j] for row in four)==(exp[b] if n else (0,)*4)
for d in range(2,121):
    if 120%d: continue
    rows=[[v[j]-v[(j+120//d)%120] for v in four] for j in range(120)]
    assert rank(rows)==(3 if d==2 else 4)
    if d==2: assert all(not r[1] for r in rows)
print('Dyadic real kernel: dimension 4. Only the contraction by 2 survives, on the doubled D1 line.')
# Other real lines. Weights of the four types are listed at common phases.
for M,weights in ((12,{0:2,6:2,3:-1,9:-1,1:-1,11:-1}),
                  (24,{0:-2,12:-2,1:1,23:1,5:1,19:1}),
                  (12,{0:-1,6:-1,1:1,11:1})):
    for d in range(2,M+1):
        if M%d==0:
            assert any(weights.get(j,0)!=weights.get((j+M//d)%M,0) for j in range(M))
types=[(6,F(64)),(8,F(16)),(12,F(729)),(12,F(4096,729)),
       (24,F(531441,4096)),(12,F(-64)),(20,F(-1024))]
for L,D in types:
    for N,B in types:
        assert not any(N%(L*k)==0 and B==D**k and N>L for k in range(1,N//L+1))
# The seventh phase j=3 mod 120 forces the sign and the exponent.
for b in range(1,61):
    assert ((6*b)%120 in [0,60])==(b%10==0)
    if b%10==0: assert 1-(6*b%120)//30==(-1)**(b//10)
print('Other real lines, D7 sign and absence of proper lifts between the seven rows checked.')
