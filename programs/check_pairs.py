"""Exact finite verification for Sections 13 and 14.
Python 3.10+, standard library. The support and independence lemmas, the
complex identity and the scope of the classification are proved in the paper.
"""
from paper_input import PAPER
import math, re
from fractions import Fraction as F
from pathlib import Path

from math import gcd,lcm
if not __debug__:
    raise RuntimeError("Python assertions must be enabled.")
root=Path(__file__).resolve().parent
def get(n):return (root/n).read_text(encoding='utf8')
def check_support():
    # Each label consists of the order n of eta^2, and (where split)
    # the sign of the quadratic character at the phase exponent mod 2n.
    rules={
        '2': (120,8, {1:0,2:0,4:0,6:0,12:1,20:1}),
        '3': (12,12,{1:0,2:0,6:1}),
        '3/2': (24,24,{1:0,12:1}),
        '4/3': (12,12,{1:0,6:1})}
    signs={8:[1,7],12:[1,11],24:[1,5,19,23]}
    def phases(M,D,rules):
        S=set()
        for j in range(M):
            n=M//2//gcd(j,M//2)
            if n not in rules:continue
            if rules[n]:
                assert (2*j*n)%M==0
                if ((2*j*n//M)%D) not in signs[D]:continue
            S.add(j)
        return S
    expected={
        '2':{2:[0,20,30,60,90,100],3:[15,30,90,105],4:[0,60],5:[15,105],6:[60],8:[0]},
        '3':{2:[0,6],4:[0]},
        '3/2':{2:[0]},
        '4/3':{2:[0]}}
    for c,(M,D,labels) in rules.items():
        S=phases(M,D,labels)
        image={}
        for d in range(2,M+1):
            if M%d:continue
            J={d*j%M for j in S if all((j+k*M//d)%M in S for k in range(d))}
            if J:image[d]=sorted(J)
        print('Radix',c,'allowed indices',sorted(S),'images',image)
        assert image==expected[c]
    # Norms at the exceptional image points.
    assert [(1-u)**2+v*v for u,v in [(0,2),(2,2),(4,4)]]==[5,5,25]

# Angles in units pi/12. Keys are (beta,delta).
qmap={(2,0):F(1,4),(3,0):F(1,2),(2,2):F(1,3),
      (4,0):F(3,4),(3,2):F(2,3),(2,3):F(1,2)}
def seq(pair,M):
    # p_j=z^j+w^j in the basis (1,u), u=exp(-2i beta).
    b,d=pair
    q=qmap[pair]
    c={2:F(1,2),3:F(0),4:F(-1,2)}[b]
    def mul_u(v):
        x,y=v
        return -y,x+2*c*y
    old=(F(2),F(0));p=(F(1),F(-1))
    a=[];t=[]
    for j in range(1,M+1):
        # Im(p_j)/sin(2 beta) = -p[1].
        # Scale so the logarithmic sum equals pi or sqrt(3)pi.
        a.append(-p[1]*F(6,b)*(F(1) if b==3 else F(3,2)))
        t.append((p[0]+c*p[1]-(2*q**(j//2) if j%2==0 else 0)))
        old,p=p,tuple(x-y+q*v for x,y,v in zip(p,mul_u(p),mul_u(old)))
    return a,t
def normalize(xs):
    den=lcm(*(x.denominator for x in xs))
    v=[int(den*x) for x in xs]
    g=gcd(*v)
    return F(g,den),tuple(a//g for a in v)
def check_period(seq,B,N):
    inv=F(1)/B
    assert all(t==s*inv for s,t in zip(seq,seq[N:]))
    for d in range(1,N):
        if seq[d]==0:continue
        s=seq[d]/seq[0]
        assert any(x!=s*y for x,y in zip(seq[d:],seq))
def rows():
    M=96
    p={k:seq(k,M) for k in qmap}
    data={}
    for i,(k,B,N) in enumerate([((2,2),-3,2),((2,0),-8,3),((3,0),-4,4),((4,0),F(-64,27),6),((2,3),-64,12),((3,2),F(-729,64),12)],1):
        a=p[k][0]
        if i==1:
            check_period(a,-27,6)
            a=[6*F(-1,3)**(j//2) if j%2==0 else F(0) for j in range(M)]
        check_period(a,B,N)
        data['L'+str(i)]=(N,F(B),*normalize(a[:N]))
    for i,(k,B,N) in enumerate([((2,0),64,6),((3,0),16,8),((2,2),729,12),((4,0),F(4096,729),12),((3,2),F(531441,4096),24),((2,3),-64,12)],1):
        a=p[k][1]
        if i==6:
            check_period(a,4096,24)
            x=p[3,0][1]
            a=[F(144,5)*(b-c) for b,c in zip(x,a)]
        else:
            a=[v*F(144,k[0]**2) for v in a]
        check_period(a,B,N)
        data['D'+str(i)]=(N,F(B),*normalize(a[:N]))
    return data


def printed(data):
    tex=get(PAPER)
    tex = re.sub(r'\\hyper(?:target|link)\{type-([LD]\d+)\}\{\1\}', r'\1', tex)
    found=set()
    def parse_vector(txt):
        text=txt.replace('\\qquad','').replace('\\','').replace('&','')
        return tuple(map(int,text.split(',')))
    for row in re.findall(r'^[LD][1-6] & .*$',tex,flags=re.M):
        key,n,b,*tail=[f.strip().strip('$') for f in row[:-2].split('&')]
        assert key not in found
        found.add(key)
        if key.startswith('L'):
            assert tail.pop(0)==('1' if key in ('L3','L6') else r'\sqrt3')
        h,vec=tail
        if key in ('D4','D5'):
            i=key[-1]
            assert vec.startswith('C_'+i+'$ in ')
            pattern=r'C_'+i+r'&=\(([^)]+)\)'
            body=re.findall(pattern,tex)
            assert len(body)==1
            C=parse_vector(body[0])
            num,den=h.split('/')
            assert (r'\pi^2&=\frac{'+num+'}{'+den+'}P(2,'+b+','+n+',C_'+i+')') in tex
        else:
            assert vec.startswith('(') and vec.endswith(')')
            C=parse_vector(vec[1:-1])
        assert (int(n),F(b),F(h),C)==data[key],(key,n,b,h,C)
    assert found==set(data)
    print('Factors, types, targets and',sum(len(t[-1]) for t in data.values()),'integer entries in the twelve printed rows agree.')
def atan_bounds(n):
    # Enclose atan(1/n) between two successive partial sums.
    t=sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(82))
    return t,t+F(1,165*n**165)
def direct(data):
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    lo,hi=16*a-4*d,16*b-4*c
    scale=10**115
    g=math.isqrt(3*scale**2)
    assert 0<lo<hi and g*g<3*scale**2<(g+1)**2
    for key,(N,B,h,C) in data.items():
        if key.startswith('D'):
            s,L,U=2,lo**2,hi**2
        elif key in ('L3','L6'):
            s,L,U=1,lo,hi
        else:
            s,L,U=1,lo*g/scale,hi*(g+1)/scale
        inv=1/B
        major=h*sum(abs(x) for x in C)/(1-abs(inv))
        m=0
        partial=F(0)
        w=F(1)
        while major*abs(w)>F(1,10**100):
            partial+=h*w*sum(F(x,(N*m+j)**s) for j,x in enumerate(C,1) if x)
            w*=inv
            m+=1
        error=major*abs(w)/(N*m+1)**s
        lower,upper=partial-error-U,partial+error-L
        assert lower<=0<=upper and upper-lower<F(1,10**100),key
        print(key,'blocks',m,'residual interval contains 0 and has width < 10^-100')
def check_shifts():
    # All possible supports for mixtures at radius 1/sqrt(2).
    # Retained shared frequencies are 0 and 12. They cancel together.
    unique=[{2,22,10,14,6,18},{3,21},{1,23,7,17}]
    for mask in range(1,8):
        for shared in (True,False):
            if not shared and mask in (1,2,4):continue
            S={0,12} if shared else set()
            for i,T in enumerate(unique):
                if mask>>i&1:S.update(T)
            for n in range(1,25):
                phases={k*n%24 for k in S}
                if len(phases)>1:continue
                assert phases in ({0},{12})
                # Test D1 dilated twice, D2, and D6 at this radius.
                assert (phases=={0} and (n%12==0 or n%8==0)) or (n%12==0 and phases=={n%24})
    print('Dyadic frequency supports and signed shifts passed.')
if __name__=='__main__':
    check_support()
    check_shifts()
    data=rows()
    printed(data)
    direct(data)

