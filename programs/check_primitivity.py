"""Exact finite checks for analytic primitivity (Sections 13.4 and 15.7-15.8).
The projection argument for arbitrary lengths is given in the paper.
Run with Python 3.10 or later and assertions enabled.
"""
from paper_input import PAPER
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import re
from odd_bounds import zeros
if not __debug__:
    raise RuntimeError("Run without -O")
src=Path(__file__).with_name(PAPER).read_text(encoding="utf8")
src = re.sub(r'\\hyper(?:target|link)\{type-([LD]\d+)\}\{\1\}', r'\1', src)
def eq(key):
    return src.split('\\label{'+key+'}',1)[1].split('\\end{equation}',1)[0]
# Read the three printed vectors, including their external multipliers.
four=list(map(F,re.search(r'^L3 & 4 & \$-4\$ & \$1\$ & \$1\$ & \$\((.*?)\)',src,re.M)[1].split(',')))
eight=[F(0)]*8
entries=re.findall(r'([+-]?)\\frac(\d+)\{8n\+(\d+)\}',eq('eq:classic'))
assert len(entries)==4
for sign,a,r in entries:
    eight[int(r)-1]=F(sign+a)
assert r'\tfrac1{64}P(1,-1024,20,C_{\rm B})' in eq('cb:bellvec')
twenty=[F(int(a),64) for a in re.findall(r'-?\d+',eq('cb:bellvec').split('&=(',1)[1])]
assert (len(four),len(eight),len(twenty))==(4,8,20)
def proper(C,B):
    N=len(C)
    for k in range(1,N+1):
        if N%k:continue
        for m in range(1,N//k+1):
            if N%(k*m) or k*m==1:continue
            L=N//(k*m)
            # A rational kth root of an integral power of 2 is integral.
            b=abs(B).bit_length()-1
            assert abs(B)==1<<b
            if b%k:continue
            for D in (1<<(b//k),-(1<<(b//k))):
                if D**k!=B:continue
                A=[v/m for v in C[m-1:m*L:m]]
                R=[F(0)]*N
                for t in range(k):
                    for j,v in enumerate(A,1):
                        R[m*(t*L+j)-1]=m*F(D)**(-t)*v
                if R==C:yield (L,D,k,m)
assert not list(proper(eight,16))
assert not list(proper(twenty,-1024))
print('No proper literal lift gives either printed vector.')
def mul(z,w):
    x,y=z
    a,b=w
    return (x*a-y*b,x*b+y*a)
def minus(z):return (1-z[0],-z[1])
def plus(z):return (1+z[0],z[1])
z=F(1,2),F(1,2)
zz=[(F(1),F(0))]
for j in range(1,121):zz.append(mul(zz[-1],z))
assert mul(minus(z),minus((z[0],-z[1])))==(F(1,2),0)
assert mul(minus(zz[2]),minus(zz[2]))==mul((2,0),mul(minus(z),plus(zz[5])))
assert zz[8]==(F(1,16),0) and zz[20]==(F(-1,1024),0)
assert zz[2]==(0,F(1,2)) and zz[5]==(-F(1,8),-F(1,8))
def extend(C,B):
    return [C[j%len(C)]*F(B)**(-(j//len(C))) for j in range(120)]
H4,H8,H20=extend(four,-4),extend(eight,16),extend(twenty,-1024)
ZR,ZI,Z8=[],[],[]
for j,(x,y) in enumerate(zz[1:],1):
    q=4*(j%2==0)-5*(-1)**j*(j%5==0)
    ZR.append((q+1)*x)
    ZI.append((q-1)*y)
    Z8.append(x-F(j%2==0,2**(j//2)))
    assert H4[j-1]==4*y
    assert H20[j-1]==4*q*y
    assert H8[j-1]==4*(x+y)-4*F(j%2==0,2**(j//2))
    assert H8[j-1]-H4[j-1]==4*Z8[-1]
    assert H20[j-1]-H4[j-1]==4*ZI[-1]
for U,N,B in [(Z8,8,16),(ZR,20,-1024),(ZI,20,-1024)]:
    assert extend(U[:N],B)==U
print('Gaussian products and all three zero series checked at a common length of 120.')
# Verification in Q. At odd r the second functional is recorded after division by sqrt(2).
def T8(H):
    cos=[1,F(1,2),0,F(-1,2),-1,F(-1,2),0,F(1,2)]
    return sum(v*2**((r+1)//2)*cos[r%8] for r,v in enumerate(H,1))
def T20(H):
    def t(r):return 2**(r//2)*H[r-1]
    return (t(25)-t(1),t(15)-t(39))
assert T8(H4)==0 and T8(H8)==240 and T8(Z8)==60
assert T20(Z8)==T20(H4)==T20(H8)==(0,0)
u,v= T20(ZR),T20(ZI)
assert u==(F(5,2),F(5,2)) and v==(F(5,2),-F(5,2))
assert 2*(u[0]*v[1]-u[1]*v[0])==-25
assert T20(H20)==(10,-10)
print('T8(BBP) = 240, T20(Bellard)/sqrt(2) = (10,-10), determinant = -25.')
# Step 4 of Section 13.3. On a d-fold contraction all d translates must occur.
S={s*j%120 for s in (1,-1) for j in (0,3,5,10,15,21,27,30,35,45,50,51,60)}
def order(j):return 60//gcd(60,j)
def ds(j):
    return {d for d in range(2,121) if 120%d==0 and
            all((j+k*120//d)%120 in S for k in range(d))}
assert ds(15)=={2,4,8}
J={j for j in S if order(j)==20}
assert len(J)==8 and all(ds(j)=={5} for j in J)
assert {5*j%120 for j in J}=={15,105}
assert all((24*j)%120==0 for j in S-J)
assert [b for b in range(1,4) if 2*b*15%60==0]==[2]
assert all((2*b*j)%60!=0 for b in range(1,10) for j in J)
assert [1-(-4),1-4,1-16]==[5,-3,-15]
print('Contractions at phase pi/4 and order 20 match the proof.')
def rank(rows):
    V=[[F(x) for x in row] for row in rows]
    k=0
    for j in range(len(V[0])):
        p=next((i for i in range(k,len(V)) if V[i][j]),None)
        if p is None:continue
        V[p],V[k]=V[k],V[p]
        v=V[k][j]
        V[k]=[x/v for x in V[k]]
        for i in range(k+1,len(V)):
            v=V[i][j]
            V[i]=[x-v*y for x,y in zip(V[i],V[k])]
        k+=1
    return k
A=[[v.get(i,0) for i in range(24)] for v in zeros[1]]
assert rank(A)==7
orders=[1]*2+[2]*2+[4]*4+[6]*4+[12]*4+[20]*8
for N,sgn,expected in [(8,1,1),(20,-1,2)]:
    allowed={order(j) for j in S if N*j%120==(0 if sgn==1 else 60)}
    forbidden=[i for i,x in enumerate(orders) if x not in allowed]
    K=[[a[j] for j in forbidden] for a in A]
    assert 7-rank(K)==expected
    print('Length',N,'orders',sorted(allowed),'kernel dimension',expected)
