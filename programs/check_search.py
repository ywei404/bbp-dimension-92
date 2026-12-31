"""Exact checks for Sections 5 and 6 of BBP_Dimension_92.tex. Python 3.9+, standard library.

Run with: python check_search.py
The finite search and polynomial checks do not verify analytic log branches.
Polynomial lists are in ascending order, with coefficients in Q.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

def check(condition, message):
    if not condition:
        raise ValueError(message)

def fifth_search():
    """Evaluate all 2^4 * 5^4 candidates in Q[X]/(2 X^5-1)."""
    def multiply(v, s, d):
        return tuple(v[j] - s * v[(j - d) % 5] / (2 if j < d else 1)
                     for j in range(5))

    def powers(v, s, d):
        for a in range(1, 6):
            v = multiply(v, s, d)
            yield a, v

    one = (F(1), F(0), F(0), F(0), F(0))
    count, hits = 0, []
    for signs in product((1, -1), repeat=4):
        s1, s2, s3, s4 = signs
        den = list(powers(one, s4, 4))
        for a, v in powers(one, s1, 1):
            for b, w in powers(v, s2, 3):
                for c, u in powers(w, s3, 2):
                    for d, t in den:
                        count += 1
                        k = next(j for j, vj in enumerate(t) if vj)
                        if all(x*t[k] == y*u[k] for x,y in zip(u,t)):
                            hits.append((signs, (a,b,c,d), u[k]/t[k]))
    check(count == 10000, "incorrect search size")
    check(hits == [((1,-1,1,1), (2,2,1,5), F(4,5))], "unexpected hits")
    print("Fifth-root search:", count, "choices,", hits)

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a

def mul(a, b):
    if not a or not b:
        return []
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def divide(a, b):
    r, b = trim(map(F, a)), trim(map(F, b))
    q = [F(0)] * max(0, len(r) - len(b) + 1)
    while len(r) >= len(b):
        j = len(r) - len(b)
        q[j] = r[-1]/b[-1]
        for i, y in enumerate(b):
            r[i+j] -= q[j]*y
        r = trim(r)
    return q, r

# Arithmetic in Q[z] / (Phi_24), where Phi_24(z) = z^8 - z^4 + 1.
PHI = [1,0,0,0,-1,0,0,0,1]
UNITS = [h for h in range(24) if gcd(h,24)==1]

def zpow(k):
    return divide([0]*(k % 24)+[1], PHI)[1]

def add(a, b):
    out = [F(0)] * max(len(a),len(b))
    for v in (a,b):
        for j,y in enumerate(v):
            out[j] += y
    return trim(out)

def times(a, b):
    return divide(mul(a,b),PHI)[1]

def orbit(c, k):
    values = set()
    for h in UNITS:
        s2 = add(zpow(3*h),zpow(-3*h))
        s3 = add(zpow(2*h),zpow(-2*h))
        root = {F(2):s2, F(3):s3, F(3,2):times([F(1,2)], times(s2,s3))}[c]
        values.add(tuple(times(root, zpow(k*h))))
    return values

def check_factor(c, k, f):
    roots = orbit(c, k)
    check(len(roots)==len(f)-1, "orbit size")
    for root in roots:
        value = []
        for a in reversed(f):
            value = add(times(root,value),[a])
        check(not value, "orbit evaluation")

def factors():
    c = F(3,2)
    cases = [
        (F(2),3,[9,4,5],[5,7,13],14,F(-9),
         [[2,2,1], [4,0,2,0,1], [4,4,2,2,1]]),
        (F(3),5,[10,4,1],[7,13,73],10,F(-80),
         [[3,3,1], [9,0,3,0,1], [81,0,0,0,-9,0,0,0,1]]),
        (c,5,[3,2,4,7],[13,7,19,61],8,F(-5,16),
         [[c*c,0,0,0,1], [c*c,0,-c,0,1], [c*c,0,c,0,1],
          [c*c,F(9,2),F(9,2),3,1]])]
    for c,d,ks,ps,dimension,complement,fs in cases:
        D = [F(1)]
        for k,p,f in zip(ks,ps,fs):
            check_factor(c,k,f)
            check(sum(f).numerator==p and gcd(p,24*d)==1, "prime test")
            D = mul(D,f)
        G, r = divide([-c**12]+[0]*23+[1],D)
        check(not r and sum(G)==complement, "complementary factor")
        check(25-len(D)==dimension, "dimension")
        if c==2:
            check(D==[32,64,80,80,72,56,36,20,10,4,1], "J")
        print("c =", c, "degree =",len(D)-1,"dimension =",dimension,
              "D =", [str(x) for x in D])

if __name__ == "__main__":
    fifth_search()
    factors()
