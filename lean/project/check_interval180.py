"""Independent exact arithmetic for Section 18.3.

The six coordinates are 1, u, u^2, i, iu, iu^2, with u^3=2 and i^2=-1.
This check uses all seven arguments, whereas Lean pairs the two signs of i
before it evaluates the sums. No Lean proof imports this script.
"""
from fractions import Fraction as F
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
M = 180
ZERO = (F(0),)*6
ONE = (F(1),)+ZERO[1:]

def check(cond, label):
    if not cond:
        raise ArithmeticError(label)

def mul(x,y):
    result = list(ZERO)
    for j,a in enumerate(x):
        for k,b in enumerate(y):
            if not a or not b:
                continue
            deg = j%3 + k%3
            imag = j//3 + k//3
            result[deg%3+3*(imag%2)] += a*b*(2 if deg>=3 else 1)*(-1 if imag==2 else 1)
    return tuple(result)

def coordinate_sum(power,degree):
    x = (0,0,F(1,2),0,0,0)
    square = mul(x,x)
    minus = lambda point: tuple(-a for a in point)
    terms = [(x,-26,2),(minus(x),-54,2),(minus(square),-14,4)]
    for sign in (1,-1):
        unit = (1,0,0,sign,0,0)
        terms += [(mul(unit,square),16,1),(mul(unit,tuple(-a/2 for a in map(F,x))),4,5)]
    coeff = list(ZERO)
    for z,m,k in terms:
        ratio = z if power==1 else mul(mul(z,z),z)
        weight = -m*k if degree==1 else m
        t = ONE
        for n in range(1,M+1):
            t = mul(t,ratio)
            for i,y in enumerate(t):
                coeff[i] += weight*y/(n**degree)
    check(coeff[3:]==list(ZERO[3:]),'imaginary coordinates')
    return coeff[:3]

def atan(v,n):
    return sum(F((-1)**j,v**(2*j+1)*(2*j+1)) for j in range(n))

def audit():
    g = coordinate_sum(1,1)
    t = [9*h-c for h,c in zip(coordinate_sum(1,2),coordinate_sum(3,2))]
    text = (BASE/'I180Numbers.lean').read_text('utf8')
    pairs = re.findall(r'(?m)^def ([gt][012]) : ℚ := (-?\d+) / (\d+)$',text)
    check(len(pairs)==6,'six rational literals')
    for k,num,den in pairs:
        check(F(int(num),int(den))=={'g':g,'t':t}[k[0]][int(k[1])],k)
    check(len(set(k for k,_,_ in pairs))==6,'distinct coordinates')
    low = F(1259921049894873,10**15)
    high = low+F(1,10**15)
    check(low**3<2<high**3,'cubic endpoints')
    pl = 16*atan(5,84)-4*atan(239,85)
    pu = 16*atan(5,85)-4*atan(239,84)
    check(3<pl<pu<4,'Machin endpoints')
    rho = F(9,10)
    tail = lambda j: rho**181/(181**j*(1-rho))
    eps = lambda b,c: abs(b)*(high-low)+abs(c)*(high**2-low**2)
    a,b,c = g
    upper = abs(b*low-c*low**2)+eps(b,c)+288*tail(1)
    check(upper<F(1,1000),'imaginary logarithmic error')
    print('PASS  six rational coordinates and three imaginary cancellations per sum')
    print('G upper bound (rounded for display)',format(float(upper),'.9g'))
    a,b,c = t
    for k,factor in ((28,1),(-14,F(-1,2))):
        mid = a+factor*(b*low+c*low**2)
        delta = abs(mid-k*pl**2)+eps(b,c)+1340*tail(2)+abs(k)*(pu**2-pl**2)
        check(delta<pl**2/1000,'real enclosure')
        print('T/pi^2 at',k,'error bound (rounded for display)',format(float(delta/pl**2),'.9g'))
    print('PASS  Section 18.3, M = 180')

if __name__=='__main__':
    audit()
