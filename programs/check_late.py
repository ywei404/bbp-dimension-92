"""Exact certificates for the 46 rows of groups 17, 19, 20, 21 and 22.

Use Python 3.9+ with catalogue.json in this directory, or pass a catalogue path.
The checks use integer and rational arithmetic throughout. The analytic
estimates, the projection formula and the trigonometric reductions are
proved in the accompanying paper. No lattice search is needed.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path
import json
import sys


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# B0, H and I are abbreviated as B, H and I, respectively.
F = {
    "A": (1, 0, -2), "B": (1, 0, 2),
    "C": (1, 2, 2), "D": (1, -2, 2),
    "E": (1, 0, -2, 0, 4), "F": (1, 0, 2, 0, 4),
    "G": (1, -2, 2, -4, 4), "K": (1, 2, 2, 4, 4),
    "H": (1, -2, 2, 0, -4, 0, 8, -16, 16),
    "I": (1, 0, -2, 0, 4, 0, -8, 0, 16),
    "T": (1, 2, 2, 0, -4, 0, 8, 16, 16)
}
U = dict(E=1, G=1, A=-1, B=-1)
W = dict(D=2, G=1, A=-4, F=-7)
V = dict(A=1, C=1, D=1, H=-1)
NINE = dict(H=1, A=-2, B=-3, C=-1, D=-1)
ELEVEN = dict(B=4, I=11, T=1, A=-3, C=-4, D=-1, E=-4, K=-4)
THIRTEEN = dict(A=4, B=2, T=4, C=-6, D=-4, E=-2, G=-13, K=-9)
# degree d, angular period M, exponents, reduced residue, half-phase entries.
# For d=9 the entries are the relative winding numbers for j=0,...,8.
CASES = [
    (7, 24, U, {4: 4}, (-6, 2, -4)),
    (7, 24, W, {0: Q(4, 7)}, (-28, -14, 0)),
    (7, 40, V, {5: 8}, (-4, 6, 2)),
    (9, 40, NINE, {0: Q(2, 3), 3: Q(4, 3), 6: Q(32, 3)},
     (0, 0, -1, 0, 0, 0, 0, 1, 0)),
    (11, 120, ELEVEN, {1: Q(11, 4)}, (-20, -62, -16, -80, -34)),
    (13, 120, THIRTEEN, {6: Q(64, 13)}, (38, 24, 62, 74, 34, 72)),
]


def mul(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i + j] += x*y
    return p


def poly(e, sign):
    a = [1]
    for name, k in e.items():
        for _ in range(sign*k):
            a = mul(a, F[name])
    return a


def fold(a, d):
    s = (d+1)//2
    v = [Q(0)]*d
    for j, x in enumerate(a):
        v[j % d] += Q(x, 2**(s*(j//d)))
    return v


def product_test(d, e, target):
    r = [target.get(j, 0) for j in range(d)]
    left = fold(poly(e, 1), d)
    right = fold(mul(poly(e, -1), r), d)
    require(left == right, ("product", d, e))


def ninth_search():
    # In degree 9 a quotient belongs to Q[X^3] precisely if the numerator
    # lies in the span of the three shifts of the denominator.
    hits = []
    for a,b,c in product(range(4), range(4), range(2)):
        den = poly(dict(A=a, B=b, C=c, D=c), 1)
        cols = [fold([0]*k+den, 9) for k in (0,3,6)] + [fold(F["H"],9)]
        rank = 0
        for i in range(9):
            p = next((j for j in range(rank, 4) if cols[j][i]), None)
            if p is None:
                continue
            cols[rank], cols[p] = cols[p], cols[rank]
            x = cols[rank]
            for j in range(rank+1, 4):
                y = cols[j]
                cols[j] = [u*x[i]-v*y[i] for u,v in zip(y,x)]
            rank += 1
        if rank == 3:
            hits.append((a,b,c))
    require(hits == [(2,3,1)], ("ninth search", hits))


@lru_cache(None)
def derivative(name, limit):
    f = F[name]
    degree = len(f)-1
    b = [0]
    for n in range(1, limit+1):
        b.append((n*f[n] if n <= degree else 0)
                 -sum(f[i]*b[n-i] for i in range(1,min(n,degree)+1)))
    return b


def weighted(e, limit):
    b = [0]*(limit+1)
    for name, k in e.items():
        f = derivative(name, limit)
        for n in range(1, limit+1):
            b[n] += k*f[n]
    return b


# Arithmetic for the principal sine and radial powers.
D = 10**20
PI = Q(314159265358979323846,D)
ERR = Q(1,D)


def constant_checks():
    def atan(n):
        return sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(16))
    pc = 16*atan(5)-4*atan(239)
    pe = Q(16,33*5**33)+Q(4,33*239**33)
    require(abs(pc-PI)+pe < ERR, "Machin bound")
    require((PI+ERR)**37/factorial(37) < ERR, "sine Taylor bound")
    rho = Q(9737,10000)
    require(2*rho**26 > 1, "radial bound")
    require(Q(13*160,3)*rho**601/(601*(1-rho)) < Q(1,200000),
            "logarithm tail bound")


@lru_cache(None)
def sine(j,d):
    # Error < 3/D from argument, Taylor truncation and downward rounding.
    if j > d//2:
        j -= d
    y = 2*j*PI/d
    v = sum((-1)**k*y**(2*k+1)/factorial(2*k+1) for k in range(18))
    return Q((v*D)//1,D)


@lru_cache(None)
def radius(h,d):
    # floor(D * x^h) by integral bisection, with x=2^(-s/d).
    s = (d+1)//2
    left, right = 0,D+1
    goal = D**d
    while right-left > 1:
        m = (left+right)//2
        if (m**d << (s*h)) <= goal:
            left = m
        else:
            right = m
    return Q(left,D)


def branches(d,e,lifts):
    s = (d+1)//2
    require(sum(abs(k)*(len(F[n])-1) for n,k in e.items()) <= 160,
            "linear factor count")
    b = weighted(e,600)
    c = [sum(Q(b[n],n*2**(s*(n//d))) for n in range(h,601,d))
         for h in range(1,d)]
    z = [sum(ch*radius(h,d)*sine((j*h)%d,d) for h,ch in enumerate(c,1))
         for j in range(d)]
    # Each x^h sine product has absolute error < 4/D.
    ez = 4*ERR*sum(map(abs,c))
    for j,w in enumerate(lifts, start=0 if d == 9 else 1):
        if d == 9:
            ref = (0,1,8)[j % 3]
            v,t,ev = z[j]-z[ref],2*w,2*ez
        else:
            v,t,ev = d*z[j],w,d*ez
        require(abs(v-t*PI)+ev+abs(t)*ERR < Q(1,1000), ("branch",d,j,w))


def compare(rows,ids,d,M,e,kind):
    s = (d+1)//2
    b = weighted(e,d*M)
    for r in range(1,d):
        v,a = divmod(s*r,d)
        if d == 9 and r%3 == 0:
            continue
        if kind in ("U","V"):
            J = 4 if kind == "U" else 5
            m = r*pow(J,-1,7) % 7
            q = Q(7*(-1)**(m+1),2**v)
        elif kind == "second":
            q = Q(7 if r in (1,2,4) else -7,2**v)
        elif d == 9:
            q = Q(-9 if 4*r%18 < 9 else 9,4*2**v)
        else:
            q = Q(d*d,2*2**v)
        row = rows["R"+str(ids[a-1])]
        require(Q(row["base"]) == 2**(M//2) and row["length"] == d*M,
                ("block", row["id"]))
        expected = [(r+d*l, q*b[r+d*l]/2**(s*l)) for l in range(M)
                    if b[r+d*l]]
        actual = [(int(i),Q(row["h"])*int(t)) for i,t in row["terms"]]
        require(actual == expected, ("coefficient", row["id"]))


def main():
    constant_checks()
    ninth_search()
    u,w = weighted(U,24),weighted(W,24)
    ratios = [Q(w[n], u[n]) for n in range(1,25)]
    require(Counter(ratios)=={3:12, 0:4, -1:4, 9:2, 11:1, -7:1}, 'seventh ratios')
    require(all((x == 3) == bool(n%3 and n%4) for n,x in enumerate(ratios,1)),
            'locations of the cancellations')
    for d,M,e,target,lifts in CASES:
        product_test(d,e,target)
        branches(d,e,lifts)
        for name in e:
            n = len(F[name])-1
            coeff = derivative(name,M+n)
            require(all(coeff[k+M] == 2**(M//2)*coeff[k] for k in range(1,n+1)),
                    ("period",M,name))
        print("Product and branches verified for d =",d, "and M =",M, e)
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("catalogue.json")
    rows = {row["id"]:row for row in json.loads(path.read_text(encoding="utf-8-sig"))}
    second = {name:3*U.get(name,0)-W.get(name,0) for name in F}
    compare(rows,[43,45,47,49,51,53],7,24,U,"U")
    compare(rows,[44,46,48,50,52,54],7,24,second,"second")
    compare(rows,[59,60,61,62,63,64],7,40,V,"V")
    compare(rows,[65,66,None,67,68,None,69,70],9,40,NINE,"nine")
    compare(rows,[71,72,73,74,75,76,77,78,79,80],11,120,ELEVEN,"weighted")
    compare(rows,[81,82,83,84,85,86,87,88,89,90,91,92],13,120,THIRTEEN,"weighted")
    print("46 sparse vectors, including their normalizations, match the catalogue.")


if __name__ == "__main__":
    main()
