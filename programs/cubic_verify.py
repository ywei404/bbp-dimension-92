"""Exact certificate for the cubic evaluations in degree two.
Run python cubic_verify.py with Python 3.10+ in the folder containing the table.
All arithmetic is integral or rational. Cubic field tuples encode six
coefficients followed by their common denominator. See Sections 16-18.
"""
from math import gcd
if not __debug__: raise RuntimeError('Assertions must be enabled.')
from pathlib import Path
from collections import defaultdict
def norm(x):
    g=gcd(*x)
    if x[-1]<0:g=-g
    assert x[-1]
    return tuple(a//g for a in x)
def mul(x,y):
    c=[0]*6
    for j,a in enumerate(x[:6]):
        for k,b in enumerate(y[:6]):
            h=j%3+k%3
            l=j//3+k//3
            c[(h%3)+3*(l%2)]+=a*b*(-1 if l>1 else 1)*(2 if h>2 else 1)
    return norm(c+[x[-1]*y[-1]])
def conj(x):return tuple(a if j<3 or j==6 else -a for j,a in enumerate(x))
def inv(x):
    a,b,c,u,v,w,h=mul(x,conj(x))
    assert u==v==w==0
    y=(h*(a*a-2*b*c),h*(2*c*c-a*b),h*(b*b-a*c),0,0,0,a**3+2*b**3+4*c**3-6*a*b*c)
    z=mul(y,conj(x))
    assert mul(z,x)==(1,0,0,0,0,0,1)
    return z
def sub(x):
    a,b,c,d,e,f,h=x
    return h-a,-b,-c,-d,-e,-f,h
def sym(x):
    y=sub(x);u=inv(x);v=inv(y)
    return [x,sub(u),v,y,u,sub(v)]
def dec(t):
    a,b,c,d,e,f,h,j=map(int,t)
    return sym(norm((a-1,b-1,c-1,d-1,e-1,f-1,h)))[j]
def abel(x,y):
    z=mul(x,y)
    w=inv(sub(z))
    return [(1,x),(1,y),(-1,z),(-1,mul(mul(x,sub(y)),w)),(-1,mul(mul(y,sub(x)),w))]
def key(x):
    u=sym(x)+sym(conj(x))
    k=min(u)
    t={1 if j%6<3 else -1 for j,q in enumerate(u) if q==k}
    return k,0 if len(t)==2 else next(iter(t))
def main():
    d=defaultdict(int)
    def add(n,x):
        k,s=key(x)
        d[k]+=s*n
    for line in Path(__file__).with_name('bbp_cubic_abel.txt').read_text().splitlines():
        n,x,y=line.split()
        for t,z in abel(dec(x),dec(y)):
            add(t*int(n),z)
    print('Certificate rows after symmetries:',{k:v for k,v in d.items() if v})
    L=[(-26,(0,0,1,0,0,0,2)),(-54,(0,0,-1,0,0,0,2)),(-14,(0,-1,0,0,0,0,2)),(32,(0,1,0,0,1,0,2)),(8,(0,0,-1,0,0,1,4))]
    for n,x in L:
        add(-9*n,x);add(n,mul(mul(x,x),x))
    assert not any(d.values()),{k:v for k,v in d.items() if v}
    print('Cubic Gaussian 34 Abel pentagons verified over Q exactly')

from fractions import Fraction as Fr
from functools import reduce

one=(1,0,0,0,0,0,1)
q=(0,0,1,0,0,0,2)
half=(1,0,0,0,0,0,2)
plus=(1,0,0,1,0,0,1)
def power(a,n):
    if n<0:return power(inv(a),-n)
    return reduce(mul,[a]*n,one)
def negative(a):return tuple(-x for x in a[:6])+(a[-1],)
def arguments():
    s=mul(q,q)
    items=[(q,-26,2),(negative(q),-54,2),(negative(s),-14,4)]
    for unit in [plus,conj(plus)]:
        items.extend([(mul(unit,s),16,1),(negative(mul(unit,mul(q,half))),4,5)])
    for z,n,k in items:
        # Every embedding has the prescribed modulus.
        assert power(z,24)==power(half,4*k)
    return items
def product_checks():
    items=arguments()
    for w,expected in [([-4,-6,-1,4,0,4,0],(2**8,3**4)),([30,30,0,-40,4,-40,4],(3**20,2**60))]:
        t=one
        for (z,n,k),b in zip(items,w):t=mul(t,power(sub(z),b*k))
        assert t==norm((expected[0],0,0,0,0,0,expected[1]))
    for r in (1,3):
        t=one
        for z,n,k in items:t=mul(t,power(sub(power(z,r)),n*k))
        assert t==norm((2**(52*r),0,0,0,0,0,3**(36*r)))
    print('Two exact logarithmic products verified.')
def series(power_of_z,weights,s,M):
    # Return a truncated sum in the basis 1,u,u^2. The last three
    # coordinates cancel exactly under the involution fixing u.
    result=[Fr(0)]*6
    for z,n,k in arguments():
        t=power(z,power_of_z)
        x=one
        for j in range(1,M+1):
            x=mul(x,t)
            for i,y in enumerate(x[:6]):
                if y:result[i]+=Fr(y*weights(n,k),x[6]*j**s)
    assert result[3:]==[0]*3
    return result[:3]
def atan_bound(v):
    a=sum(Fr((-1)**j,v**(2*j+1)*(2*j+1)) for j in range(84))
    return a,a+Fr(1,169*v**169)
def enclose():
    M=180
    low=Fr(1259921049894873,10**15)
    high=low+Fr(1,10**15)
    assert low**3<2<high**3
    a,b=atan_bound(5)
    c,d=atan_bound(239)
    pl,pu=16*a-4*d,16*b-4*c
    assert 3<pl<pu<4
    rho=Fr(9,10)
    assert rho**6>Fr(1,2)
    # All conjugates of z and z^3 have absolute value below rho.
    def tail(s):return rho**(M+1)/((M+1)**s*(1-rho))
    def mid(v,complex_pair):
        a,b,c=v
        t=b*low+c*low**2
        e=abs(b)*(high-low)+abs(c)*(high**2-low**2)
        return a+(-t/2 if complex_pair else t),e
    a,b,c=series(1,lambda n,k:-n*k,1,M)
    # sqrt(3)/2 < 1, so an upper bound on the imaginary part suffices.
    err=abs(b*low-c*low**2)+abs(b)*(high-low)+abs(c)*(high**2-low**2)
    err+=sum(abs(n*k) for z,n,k in arguments())*tail(1)
    assert err<Fr(1,1000)
    H=series(1,lambda n,k:n,2,M)
    C=series(3,lambda n,k:n,2,M)
    V=[9*v-w for v,w in zip(H,C)]
    for complex_pair,goal in [(False,28),(True,-14)]:
        val,error=mid(V,complex_pair)
        error+=10*sum(abs(n) for z,n,k in arguments())*tail(2)
        assert abs(val-goal*pl**2)+error+abs(goal)*(pu**2-pl**2)<pl**2/1000
        print('Re(9H-C)/pi^2 in',goal,'+/- 1/1000')
    print('Archimedean estimates verified using rational bounds, M =',M)
def trig(k):
    # cos(k*pi/4)=a+b*sqrt(2)
    return [(1,0),(0,Fr(1,2)),(0,0),(0,-Fr(1,2)),(-1,0),(0,-Fr(1,2)),(0,0),(0,Fr(1,2))][k%8]
def dval(j):
    a,b=trig(j)
    a*=32;b*=32
    if j%2==0:a-=104+216*(-1)**(j//2)
    if j%4==0:a-=224*(-1)**(j//4)
    if j%5==0:
        c,d=trig(3*(j//5))
        a+=200*c;b+=200*d
    return a,b
def coeff(j,s):
    if (j-2*s)%3:return Fr(0)
    l=(2*s-j)//3
    a,b=dval(j)
    if l%2:
        assert a==0
        return b*Fr(2)**((l+1)//2)
    assert b==0
    return a*Fr(2)**(l//2)
def vectors():
    D7=[512,0,-256,-1280,-768,0,64,320,32,0,-16,-80,-8,0,24,20,2,0,-1,0]
    x=one
    for j in range(1,41):
        x=mul(x,mul(plus,half))
        f=15+10*(-1)**j-25*(-1)**j*(j%5==0)
        val=Fr(16,3)*Fr(x[0],x[6])*f
        assert val==Fr(5,192)*D7[(j-1)%20]*Fr(-1,1024)**((j-1)//20)
    print('D7 signed period and entries checked.')
    for s in (1,2):
        v=[coeff(j,s) for j in range(1,121)]
        assert all(coeff(j+120,s)==v[j-1]/2**20 for j in range(1,121))
        assert sum(t!=0 for t in v)==40
        u=[2**16*t for t in v if t]
        assert all(a.denominator==1 for a in u)
        print('s =',s,'; nonzero entries of 65536 C in offset order:')
        print(','.join(str(int(a)) for a in u))
    # Independent original series evaluations by intervals.
    a,b=atan_bound(5);c,d=atan_bound(239)
    lo,hi=16*a-4*d,16*b-4*c
    def root_floor(n,d):
        low,high=0,2*d
        while low+1<high:
            m=(low+high)//2
            if m**3<n*d**3:low=m
            else:high=m
        assert low**3<n*d**3<high**3
        return Fr(low,d),Fr(high,d)
    for s in (0,1,2):
        B=-1024 if not s else 2**20
        v=[Fr(5,192)*x for x in D7] if not s else [Fr(9,14)*coeff(j,s) for j in range(1,121)]
        L,H=(1,1) if not s else root_floor(2**s,10**106)
        N=len(v); M=38 if not s else 20
        S=sum(Fr(1,B)**r*sum(y/(r*N+j)**2 for j,y in enumerate(v,1) if y) for r in range(M))
        T=Fr(1,abs(B))**M*sum(abs(y) for y in v)/(1-Fr(1,abs(B)))
        l,r=S-T-hi**2*H,S+T-lo**2*L
        assert l<=0<=r and r-l<Fr(1,10**100)
        print('s =',s,'residual contains 0, interval width below 10^-100')
if __name__=='__main__':
    main()
    product_checks()
    enclose()
    vectors()
    print('All checks passed.')
