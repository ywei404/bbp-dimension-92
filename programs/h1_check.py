"""Numerical consistency tests only. The proof uses identities, not a tolerance."""
from math import sqrt,pi
from cmath import exp
from odd_bounds import zeros,block

def L(z,k=2):
    return sum(z**j/j**k for j in range(1,512))

def evaluate(items,c):
    def p(s,part):
        return sum(part(w)*L(exp(-1j*t)/sqrt(c),s) for t,w in items)
    x=p(1,lambda w:w)
    a=p(2,lambda w:w.real)
    b=p(2,lambda w:1j*w.imag)
    assert max(abs(x),abs(a.imag),abs(b.imag))<1e-11
    return a.real/pi**2,b.real
G=2*L((1+1j)/2).imag + 0.25*pi*__import__('math').log(2)
# D((1+i)/2)=G and D(exp(i*pi/3)/2)=5 C/6.
G=G/2
H=sqrt(3)*6/5*(L(exp(1j*pi/3)/2).imag+pi/6*__import__('math').log(2))
def dyadic(v):
    for j in range(120):
        t=pi*j/60
        beta=sqrt(2)*exp(1j*t)
        b,m=block(j)
        yield t,sum(beta**k*v.get(b+k,0) for k in range(m))
data=[evaluate(list(dyadic(v)),2) for v in zeros[1]]
def pair(t,w):
    return [(t,w),(-t,w.conjugate())]
def basepair(k):
    return [(0,k),(pi,k)]
data.append(evaluate(basepair(2)+pair(pi/2,-1)+pair(pi/6,-1),3))
data.append(evaluate(pair(pi/2,1j*sqrt(3))+pair(pi/6,-1j*sqrt(3)),3))
data.append(evaluate(basepair(-2)+pair(pi/12,1)+pair(5*pi/12,1),1.5))
data.append(evaluate(pair(pi/12,1j*sqrt(3)/2)+pair(5*pi/12,-1j*sqrt(3)/2),1.5))
data.append(evaluate(basepair(-1)+pair(pi/6,1),4/3))
print('G, sqrt(3) C',G,H)
for n,(a,b) in enumerate(data,1):
    print(n,'even/pi^2',round(a,10),'odd',round(b,10))
expected=[(1/16,0),(1/72,0),(1/18,0),(-1/36,-5*H/6-4*G/3),(1/9,-4*G/3),
          (9/80,0),(1/5,8*G/5),(-1/18,0),(0,H/3),(1/8,0),(0,-5*H/12),(1/9,0)]
for n,((a,b),(x,y)) in enumerate(zip(data,expected),1):
    assert max(abs(a-x),abs(b-y))<1e-11,(n,a,b,x,y)
print('All twelve numerical tests passed.')