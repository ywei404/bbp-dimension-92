"""Exact finite certificates for groups 1-16, 18 and the six original companions.

Python 3.9+ with the standard library. Run python certify.py [catalogue.json].
All comparisons are exact. The logarithmic filter, convergence and trace
identities are mathematical steps explained in the accompanying text.
This is an independent arithmetic check, not a Lean proof.
"""
import json
import re
import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from pathlib import Path


def check(ok, *reason):
    if not ok:
        raise ValueError(reason)


# Polynomials in increasing order. The empty tuple represents zero.
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b):
    c = list(a) + [0]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)


def scale(a, s):
    return trim(s*x for x in a) if s else ()


def mul(a, b):
    c = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i+j] += x*y
    return trim(c)


def divide(a, b):
    check(b[-1] == 1, "monic divisor")
    r = list(a)
    q = [0]*max(0, len(a)-len(b)+1)
    while len(r) >= len(b):
        i = len(r)-len(b)
        x = q[i] = r[-1]
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i+j] -= x*y
        r.pop()
    return trim(q), trim(r)


@lru_cache(None)
def cyclotomic(M):
    f = (-1,)+(0,)*(M-1)+(1,)
    for d in range(1, M):
        if M % d == 0:
            f, rest = divide(f, cyclotomic(d))
            check(not rest, "cyclotomic division")
    return f


class Ring:
    """An exact representation of Q[z]/Phi_M(z), z = exp(2 pi i/M)."""
    def __init__(self, M):
        self.M, self.f = M, cyclotomic(M)
        self.powers = [self.red((0,)*k+(1,)) for k in range(M)]
        self.I = self.root(1, 4)

    def red(self, a):
        return divide(a, self.f)[1]

    def times(self, a, b):
        return self.red(mul(a, b))

    def root(self, numerator, denominator):
        check(self.M % denominator == 0, "phase not on grid")
        return self.powers[(self.M // denominator * numerator) % self.M]

    def radical(self, c):
        def pair(k):
            return add(self.root(1, k), self.root(-1, k))
        if c == 2:
            a = pair(8)
        elif c == 3:
            a = pair(12)
        elif c == 5:
            a = add((1,), scale(pair(5), 2))
        elif c == 6:
            a = self.times(pair(8), pair(12))
        elif c == Q(3, 2):
            a = scale(self.radical(6), Q(1, 2))
        else:
            raise ValueError(c)
        check(self.times(a, a) == (c,), "radical square", c)
        return a

    def trig(self, op, p, q):
        z, w = self.root(p, 2*q), self.root(-p, 2*q)
        sine = scale(self.times(self.I, add(z, scale(w, -1))), Q(-1, 2))
        cosine = scale(add(z, w), Q(1, 2))
        if op == "sin":
            return sine
        if op == "cos":
            return cosine
        check(op == "tan", "trigonometric function")
        # Evaluate i(1+r)/(1-r) at r=-exp(2 pi i p/q).
        # The finite geometric derivative evaluates 1/(1-r).
        r = scale(self.root(p, q), -1)
        inv, rk = (), (1,)
        for k in range(self.M):
            inv = add(inv, scale(rk, Q(self.M-1-k, self.M)))
            rk = self.times(rk, r)
        tan = self.times(self.I, self.times(add((1,), r), inv))
        check(self.times(tan, cosine) == sine and cosine, "tangent")
        return tan


def target(K, c, e, value):
    """Parse the printed target into u^a T with u=c^(1/e), T in Q(z)."""
    a = 0
    prefix = "(3/2)" if c == Q(3, 2) else str(c)
    m = re.match(re.escape(prefix) + r"\^\{(\d+)/(\d+)\}", value)
    if m:
        a, r = divmod(e*int(m[1]), int(m[2]))
        check(not r, "fractional radial exponent")
        value = value[m.end():]
    if value in ("", "1"):
        return a, (1,)
    m = re.fullmatch(r"\\sqrt\{(\d+)\}", value)
    if m:
        return a, K.radical(int(m[1]))
    m = re.fullmatch(r"\\(sin|cos|tan)\((\d*)\\pi/(\d+)\)", value)
    if m:
        return a, K.trig(m[1], int(m[2] or 1), int(m[3]))
    if value in (r"(3+\sqrt{5})", r"(3-\sqrt{5})"):
        return a, add((3,), scale(K.radical(5), 1 if "+" in value else -1))
    if value == r"(4\sin(\pi/5)-3\sin(2\pi/5))":
        return a, add(scale(K.trig("sin", 1, 5), 4), scale(K.trig("sin", 2, 5), -3))
    if value == r"(3\sin(\pi/5)+4\sin(2\pi/5))":
        return a, add(scale(K.trig("sin", 1, 5), 3), scale(K.trig("sin", 2, 5), 4))
    raise ValueError(value)


# Integer interval endpoints in units of 10^(-18). No machine floats.
S = 10**18
TERMS = 600


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def atan_inverse(k):
    a = sum(Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(24))
    return a, a+Q(1, 49*k**49)


# Machin's identity with bounds from the alternating series.
a0, a1 = atan_inverse(5)
b0, b1 = atan_inverse(239)
PI = floor(S*(16*a0-4*b1)), ceil(S*(16*a1-4*b0))


def product_interval(x, y):
    z = [a*b for a in x for b in y]
    return min(z)//S, -((-max(z))//S)


def scale_interval(x, k):
    a, b = x[0]*k, x[1]*k
    return min(a, b), max(a, b)


@lru_cache(None)
def sine(M, k):
    # Reduce to [0,pi/2]. On that interval the alternating-series
    # remainder is bounded by the next term. Lipschitz constant one
    # accounts for the interval width in pi.
    check(0 <= k < M and M % 4 == 0)
    if k > M//2:
        return scale_interval(sine(M, M-k), -1)
    if k > M//4:
        return sine(M, M//2-k)
    x = Q(2*k*PI[0], M*S)
    err = Q(2*k*(PI[1]-PI[0]), M*S)
    term, total = x, Q(0)
    for j in range(16):
        total += term
        term *= -x*x/((2*j+2)*(2*j+3))
    return floor((total-err)*S), ceil((total+term+err)*S)


@lru_cache(None)
def powers(c, e):
    # Directed interval for the positive e-th root of 1/c.
    lo, hi = 0, S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**e * c.numerator <= S**e * c.denominator:
            lo = mid
        else:
            hi = mid
    r = lo, hi
    p = [(S, S)]
    for _ in range(TERMS+1):
        p.append(product_interval(p[-1], r))
    # Bound S times sum_{n>K} r^n/n.
    tail = ceil(Q(S*p[-1][1], (TERMS+1)*(S-hi)))
    return p, tail


@lru_cache(None)
def argument(M, k, c, e):
    """Enclose Im Log(1 - c^(-1/e) exp(-2 pi i k/M))."""
    P, tail = powers(c, e)
    lo, hi = -tail, tail
    for j in range(1, TERMS+1):
        a, b = product_interval(P[j], sine(M, (j*k) % M))
        lo += a//j
        hi -= (-b)//j
    return lo, hi


# Each grid gives c, e, M for u = c^(1/e) and the cyclotomic order M.
GRIDS = {
    1:(3,2,12), 2:(2,2,8), 3:(2,2,24), 4:(2,3,12), 5:(3,4,24),
    6:(3,6,12), 7:(2,2,40), 8:(2,10,40), 9:(2,4,48), 10:(2,4,24),
    11:(2,6,120), 12:(2,10,120), 13:(2,5,60), 14:(2,6,72),
    15:(3,10,120), 16:(Q(3,2),10,120)
}


def primitive(values):
    den = lcm(*(Q(x).denominator for x in values))
    nums = [int(x*den) for x in values]
    g = gcd(*nums)
    return tuple(x//g for x in nums) if g else ()


def product_check(K, phases, d, inverse, row):
    """Check prod(delta_j^e_j)=(-1)^m, clearing all negative powers.

    Work in Q[z]/(Phi_M)[Y]/(Y^d - u^(-d)) with Y = u^(-1).
    Polynomial reduction is sufficient even if the quotient splits.
    """
    def side(sign):
        v = [(1,)]+[()]*(d-1)
        for j, s in enumerate(phases):
            for _ in range(sign*row[j]):
                # Simultaneous update by 1 - z^(-s)Y.
                shift = [K.times(inverse, v[-1])] + v[:-1]
                factor = scale(K.powers[-s % K.M], -1)
                v = [add(a, K.times(factor, b)) for a,b in zip(v, shift)]
        return v
    return side(1) == [scale(x, (-1)**(row[-1] % 2)) for x in side(-1)]


def coefficients(rec):
    h = Q(rec["h"])
    v = {i: h*int(n) for i,n in rec["terms"]}
    check(h > 0 and len(v) == len(rec["terms"]) and v, rec["id"])
    check(all(1 <= i <= rec["length"] and n for i,n in v.items()), rec["id"])
    return v


def verify_filter(rec):
    rid, B, N = rec["id"], Q(rec["base"]), rec["length"]
    A = coefficients(rec)
    if rec["group"] == 23:
        c, e, M = (2,4,48 if N == 24 else 80)
    else:
        c, e, M = GRIDS[rec["group"]]
    c = Q(c)
    check(abs(B)**e == c**N and c > 1, rid, "radius")
    K = Ring(M)
    d = e//2 if e % 2 == 0 else e
    inverse = scale(K.radical(c), 1/c) if e == 2*d else (1/c,)
    a, T = target(K, c, e, rec["lambda_tex"])
    V = scale(K.times(K.I, T), -1)
    check(M % N == 0 and (B > 0 or M % (2*N) == 0), rid, "phase grid")
    phases = [j*(M//N) + (M//(2*N) if B < 0 else 0) for j in range(N)]
    weights = []
    radial = {}
    for r, val in A.items():
        m, rem = divmod(r-a, e)
        check(rem == 0 or rem == d, rid, "residue", r, a)
        rad = (1,) if rem == 0 else K.radical(c)
        radial[r] = scale(rad, -val*c**m/N)
    for s in phases:
        W = ()
        for r, v in radial.items():
            W = add(W, K.times(v, K.powers[s*r % M]))
        weights.append(W)
    result = []
    for k in range(len(K.f)-1):
        row = primitive([v[k] if k < len(v) else 0 for v in weights+[V]])
        if not row:
            continue
        check(product_check(K, phases, d, inverse, row), rid, k, "product")
        lo, hi = scale_interval(PI, -row[-1])
        for j, power in enumerate(row[:-1]):
            if power:
                x, y = scale_interval(argument(M, phases[j], c, e), power)
                lo, hi = lo+x, hi+y
        check(4*max(abs(lo), abs(hi)) < PI[0], rid, k, "branch", lo, hi)
        result.append((k, row[-1]))
    check(result, rid, "empty target")
    print(rid, "verified coordinate/lift pairs", result)
    return len(result)


ONE, X = (1,), (0,1)
J = (1,0,0,0,2)
TRACE_MOD = (Q(1,2),0,0,0,1,0,0,0,1)


def verify_trace_product():
    """Verify the 16 sign choices for G and determine its upper-half lifts."""
    X3, X5 = (0,)*3+ONE, (0,)*5+ONE
    terms = [X, mul(J, X), X3, mul(J, X3), X5]
    good = []
    for signs in product([1,-1], repeat=4):
        p, q = ONE, ONE
        for f, s in zip(terms, (1,)+signs):
            p = mul(p, add(ONE, scale(f, s)))
            q = mul(q, add(ONE, scale(f, -s)))
        quotient, remainder = divide(add(p, q), TRACE_MOD)
        if not remainder:
            good.append((1,)+signs)
            check(quotient == scale(mul((-1,0,1), (1,0,2,0,4,0,3,0,4,0,2)), -4),
                  "eighth-root factorization")
    check(good == [(1,1,1,1,-1)], "sign choice", good)
    # t has argument j*pi/16. J is i at j=3 mod 8 and -i at j=5 mod 8.
    for j in (3,5,11,13):
        phase_J = 8 if j % 8 == 3 else -8
        phases = [j, j+phase_J, 3*j, 3*j+phase_J, 5*j+16]
        check(all(v % 16 for v in phases), "phase on real axis")
        npos = sum(v % 32 < 16 for v in phases)
        # Each signed imaginary part of atanh lies in (0, pi/4)
        # or (-pi/4, 0). Among (2m+1)pi/2 only +pi/2 fits.
        check([a for a in range(-5,6) if a%2 and npos-5 < 2*a < npos] == [1],
              "unexpected lift", j)


def trace4(m, b):
    """Tr(t^m J^b)/4 for the exponents needed below."""
    if m % 4:
        return Q(0)
    check(m >= 0)
    i, sign = b % 2, (-1)**((b//2) % 2)
    v, w = Q(2), Q(-1)
    for _ in range(m//4):
        v, w = w, -w-v/2
    return sign*(v+2*i*w)


def verify_trace(rec):
    rid, B, N = rec["id"], Q(rec["base"]), rec["length"]
    check((B,N) == (-2**30,240), rid, "trace grid")
    m = re.fullmatch(r"2\^\{(-\d+)/8\}\\(sin|cos)\((\d*)\\pi/16\)", rec["lambda_tex"])
    check(m, rid, "trace multiplier")
    h, b = int(m[3] or 1), int(m[2]=="sin")
    check(h in (1,3) and int(m[1]) == h-4, rid, "trace target")
    # At upper nodes, J=+/-i. After pairing opposite nodes,
    # i sum_j exp(-ijh*pi/16) = 2sqrt(2) cos(h*pi/16)
    # and -i sum_j J_j exp(-ijh*pi/16) = 2sqrt(2) sin(h*pi/16).
    K = Ring(32)
    v = ()
    for j in (3,5,11,13):
        k = 8 if j%8 == 3 else -8
        v = add(v, K.root(8-h*j + b*(16+k), 32))
    check(v == scale(K.times(K.radical(2), K.trig(m[2], h, 16)), 2), rid, "trace")
    # In each atanh series with argument J^q t^p and Taylor exponent k,
    # multiply numerator and denominator by p to place it at offset pk.
    # The shift by 240/p is a multiple of 16, and t^240 = -2^(-30).
    A = {}
    for p, q, direction in ((1,0,1),(1,1,1),(3,0,1),(3,1,1),(5,0,-1)):
        check(N % (16*p) == 0)
        for k in range(1, N//p+1, 2):
            r = p*k
            A[r] = A.get(r, 0) + direction*(-1)**b*p*trace4(r-h, q*k+b)
    check({i:x for i,x in A.items() if x} == coefficients(rec), rid, "trace coefficients")
    print(rid, "verified trace weights and all", N, "offsets")



def companion_checks(rows):
    """Recover the four length-40 vectors and then merge both pairs of blocks."""
    table = {r["id"]: r for r in rows}
    K = Ring(80)
    E = [int(j in (3,7,11,19,35))-int(j in (15,23,27,31,39)) for j in range(40)]
    F = [-v for v in reversed(E)]
    phases = [2*j+1 for j in range(40)]
    for lst in (E,F):
        check(product_check(K, phases, 2, scale(K.radical(2),Q(1,2)), lst+[1]),
              "companion product")
        lo, hi = scale_interval(PI, -1)
        for j, power in enumerate(lst):
            if power:
                a,b = scale_interval(argument(80, phases[j], Q(2), 4), power)
                lo,hi = lo+a,hi+b
        check(4*max(abs(lo),abs(hi)) < PI[0], "companion branch")
    transforms = {}
    for r in range(1,41):
        for tag,lst in enumerate((E,F)):
            v = ()
            for s,x in zip(phases,lst):
                if x:
                    v = add(v, scale(K.root(-s*r,80),x))
            transforms[r,tag] = v
    count = 0
    for rid in ("R95","R96","R97","R98"):
        rec = table[rid]
        p,T = target(K,Q(2),4,rec["lambda_tex"])
        V = scale(K.times(K.I,T),-1)
        basis = [scale(K.powers[k],w) for k,w in enumerate(V) if w]
        hits = []
        for assignment in product((0,1),repeat=len(basis)):
            count += 1
            vec = {}
            for r in range(1,41):
                z = ()
                for f,tag in zip(basis,assignment):
                    z = add(z,K.times(f,transforms[r,tag]))
                if not z:
                    continue
                if r%2 == 0:
                    break
                # The inverse Fourier coefficient is -u^(p-r) z.
                v, rem = divmod(p-r,4)
                check(rem in (0,2))
                if rem:
                    z = K.times(z,K.radical(2))
                if len(z) > 1:
                    break
                vec[r] = -Q(2)**v*z[0]
            else:
                hits.append(vec)
        check(hits == [coefficients(rec)], rid, "inverse Fourier search")
    check(count == 72, "assignment count")

    def merge(k, h, c, d):
        v = {j:Q(0) for j in range(1,8*k+1)}
        for r, a, b in zip((1,3,5,7),c,d):
            for j in range(k):
                v[8*j+r] += Q(a,(-4)**j)
            v[k*r] += Q(k*b,h)
        return v

    for ids, v, w in (
        (("R93","R94","R18","R17"),
         merge(3,16,(4,2,0,1),(0,8,4,1)),
         merge(3,16,(0,-2,2,1),(32,8,0,-1))),
        (("R97","R95","R96","R98"),
         merge(5,128,(4,0,-2,2),(128,32,4,0)),
         merge(5,128,(4,-4,2,0),(-128,0,4,1)))):
        plus = {j:(v[j]+w[j])/2 for j in v}
        minus = {j:(v[j]-w[j])/2 for j in v}
        for rid, vec in zip(ids,(v,w,plus,minus)):
            check({i:x for i,x in vec.items() if x} == coefficients(table[rid]),
                  rid, "merged length-eight blocks")
    print("PASS: 72 assignments, 2 auxiliary products and 8 merged vectors.")


def main(path):
    rows = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    filters = [r for r in rows if r["group"] in GRIDS or r["id"] in {"R93","R94","R95","R96","R97","R98"}]
    traces = [r for r in rows if r["group"] == 18]
    required = set(range(1,43)) | set(range(93,99))
    check(len(filters)==48 and {r["id"] for r in filters} == {"R"+str(n) for n in required})
    check(len(traces)==4 and {r["id"] for r in traces} == {"R55","R56","R57","R58"})
    coordinates = sum(verify_filter(r) for r in filters)
    companion_checks(rows)
    verify_trace_product()
    for rec in traces:
        verify_trace(rec)
    print("PASS:", len(filters), "logarithmic rows,", coordinates,
          "exact products and branch tests,", len(traces), "trace rows.")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("catalogue.json"))
