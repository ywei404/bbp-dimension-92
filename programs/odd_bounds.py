"""Rational interval checks of the odd projections for the dyadic kernel.
All calculations except the final optional decimal display use integers.
"""
from math import gcd,factorial
from fractions import Fraction as F
from functools import lru_cache
Q=10**23
zeros={
  1:[{0:-1,4:1},{0:-1,2:-1,8:1},{0:-2,12:1},
     {2:-2,10:2,13:-2,14:1},{0:-4,15:1},{0:-3,6:-1,16:1},
     {0:-8,5:-4,7:4,21:1}],
  2:[{4:-2,6:2,7:2,12:2,14:1,15:-1,18:1},
     {5:-8,6:16,7:8,12:16,13:-8,14:8,15:-8,23:1}],
  3:[{1:-2,3:-3,5:1},{1:12,3:12,7:4,16:-8,17:8,18:-4,19:-2,20:2,22:-1,23:1}],
  5:[{1:-3,3:1,4:8,5:-4,6:-10,7:-5,9:-1,12:-4,13:2,14:-2,15:2}]
}
def block(j):
    n=60//gcd(60,j)
    if n==1:return 0,2
    if n==2:return 2,2
    if n==4:return (4 if j%8 in (1,7) else 6),2
    if n==6:return 8,4
    if n==12 and j%8 in (3,5):return 12,4
    if n==20 and j%8 in (3,5):return 16,8
    return 0,0
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def scl(n,x):return (n*x[0],n*x[1]) if n>=0 else (n*x[1],n*x[0])
def div(x,d):return (x[0]//d,-((-x[1])//d))
def mul(x,y):
    p=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
    return div((min(p),max(p)),Q)
def atan(d):
    a=sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(22))
    b=a+F(1,45*d**45)
    return (int(Q*a),int(Q*b)+1)
pi=add(scl(16,atan(5)),scl(-4,atan(239)))
@lru_cache(None)
def sin(j,N):
    if j>N//2:return scl(-1,sin(N-j,N))
    if j>N//4:return sin(N//2-j,N)
    theta=div(scl(2*j,pi),N)
    u=scl(-1,mul(theta,theta))
    v=theta
    total=v
    for k in range(1,20):
        v=div(mul(v,u),2*k*(2*k+1))
        total=add(total,v)
    assert Q*2**41<factorial(41)
    return add(total,(-1,1))
def rho(h):
    a,b=0,Q
    while b-a>1:
        m=(a+b)//2
        if 2*m**(2*h)<=Q**(2*h):a=m
        else:b=m
    return a,b
@lru_cache(None)
def kernel(h):
    N=120*h
    r=rho(h)
    assert r[1]*16 < 15*Q
    q=(Q,Q)
    powers=[]
    for n in range(1,N+1):
        q=mul(q,r)
        powers.append(div(q,n*n))
    # tail abs <= 2^-60 * 16
    e=(16*Q)//2**60+1
    L={}
    for j in range(N):
        b,m=block(j)
        if not m:continue
        y=(-e,e)
        for n,p in enumerate(powers,1):
            y=add(y,mul(p,sin((-j*n)%N,N)))
        L[j]=y
    return L
def test(h,u):
    N=120*h
    assert gcd(u,N)==1
    r=int(h!=1)
    row=[]
    for v in zeros[h]:
        val=(0,0)
        for j,y in kernel(h).items():
            b,m=block(j)
            w=(0,0)
            for k in range(m):
                c=v.get(b+k,0)
                if c:
                    p=(r+h*k)*j
                    # sqrt(2) = zeta^(N/8)+zeta^(-N/8), then apply zeta |-> zeta^u.
                    for d in ((N//8,-N//8) if k%2 else (0,)):
                        w=add(w,scl(c*2**(k//2),sin(u*(p+d)%N,N)))
            val=add(val,mul(w,y))
        row.append(val)
    return row
def show(x):
    assert x[1]-x[0]<Q//10**11
    print('[%s,%s]/10^23'%(x[0],x[1]),'approx.',x[0]/Q)
def main():
    for h,u in [(1,1),(1,7),(2,1),(2,11),(3,1),(5,1)]:
        print(h,u)
        for p in test(h,u):show(p)
    a,b=test(2,1)
    c,d=test(2,11)
    det=add(mul(a,d),scl(-1,mul(b,c)))
    print('h=2 determinant')
    show(det)
    assert det[0]>23*Q
    assert test(3,1)[0][1]<-Q
    assert test(5,1)[0][1]<-3*Q
if __name__=='__main__':main()
