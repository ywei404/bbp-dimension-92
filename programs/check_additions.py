"""Exact arithmetic for Sections 12.11 and 20.4, independent of the rank programs.
Run with Python 3.11+ and assertions enabled. Only the standard library is needed.
The rational intervals are cross-checks. The analytic proofs are in the paper.
"""
from paper_input import PAPER
from fractions import Fraction as F
from pathlib import Path
from math import gcd, comb
import re
import json

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")
root = Path(__file__).resolve().parent
tex = (root / PAPER).read_text(encoding="utf8")
tex = re.sub(r'\\hyper(?:target|link)\{type-([LD]\d+)\}\{\1\}', r'\1', tex)
# Canonical plain labels for the table parser. A mismatched hyperlink
# remains visible to the parser and fails the expected table shape.
tex = re.sub(r'\\hyperlink\{val-(R\d+)\}\{\1\}', r'\1', tex)
catalogue = {a["id"]: a for a in json.loads((root / "catalogue.json").read_text(encoding="utf8"))}


def equation(label):
    return tex.split(r"\label{" + label + "}", 1)[1].split(r"\end{equation}", 1)[0]


def product(f, g):
    ans = [0] * (len(f) + len(g) - 1)
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            ans[j+k] += a*b
    return ans


def quotient(f, g):
    """Exact division by a monic polynomial. Coefficients in ascending order."""
    assert g[-1] == 1
    rem = f.copy()
    z = [0] * (len(f) - len(g) + 1)
    for j in reversed(range(len(z))):
        z[j] = rem[j+len(g)-1]
        for k, b in enumerate(g):
            rem[j+k] -= z[j]*b
    assert not any(rem)
    return z


def determinant_mod(A, q):
    A = [line[:] for line in A]
    acc = 1
    for i in range(len(A)):
        j = next(j for j in range(i, len(A)) if A[j][i])
        if i != j:
            A[i], A[j] = A[j], A[i]
            acc = -acc
        acc = acc*A[i][i] % q
        for j in range(i+1, len(A)):
            c = A[j][i]*pow(A[i][i], -1, q) % q
            A[j] = [(x-c*y) % q for x, y in zip(A[j], A[i])]
    return acc


q, N, h, E = 1009, 840, 7, 60
G = product([-64]+[0]*11+[1], [4, 0, 0, 0, 1])
for m in (3, 5):
    G = product(G, quotient([2**m]+[0]*(m-1)+[-2**((m+1)//2)]+[0]*(m-1)+[1], [2, 2, 1]))
Q = quotient([-2**60]+[0]*119+[1], G)
assert (len(G)-1, len(Q)-1, Q[0]) == (28, 92, 2**46)
Cq = (pow(2, q-1, q*q)-1)//q * pow(14, -1, q) % q
rhoN = pow(2, -E, q)
assert (Cq, rhoN) == (763, 967)
P = [0]*N
for i in range(1, q+1):
    c = Cq if i == q else -pow(i, -1, q)
    P[i % N] = (P[i % N] + c*pow(rhoN, i//N, q)) % q
# Direct multiplication by a finite geometric series in F_q[X]/(X^N-rhoN).
inv = pow(1-pow(rhoN, q, q), -1, q)
d = [0]*N
for k in range(N):
    div, shift = divmod(q*k, N)
    coeff = inv*pow(rhoN, div, q) % q
    for j, p in enumerate(P):
        wrap, index = divmod(j+shift, N)
        d[index] = (d[index]+p*coeff*(rhoN if wrap else 1)) % q
for j in range(N):
    wrap, i = divmod(q+j, N)
    assert (d[i]-d[j]*pow(rhoN, wrap, q)-P[i]) % q == 0


def row(u):
    v = []
    chi = -1 if u % 8 in (3, 5) else 1
    for k in range(120):
        wrap, j = divmod(u*(1+7*k), N)
        v.append(chi**k*d[j]*pow(2, (1-u)*k//2+E*wrap, q) % q)
    return [sum(a*b for a, b in zip(v[i:], Q)) % q for i in range(28)]


U = [i for i in range(1, 108) if gcd(i, N) == 1]
M = [row(i) for i in U]
assert len(U) == 25
det = determinant_mod([r[:25] for r in M], q)
assert det == 976 and str(det) in equation("ex7:minor")
print("Order seven: degrees 28 and 92, Cq=763, 2^(-60)=967, determinant =", det, "mod", q)


def reduce_mod(t):
    return t.numerator*pow(t.denominator, -1, q) % q


def det3(A):
    x, y, z = A
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))


# Read the table from the manuscript. Recover the coordinates from the row labels.
rows = re.findall(r"^([1-6]) & ([1-6]) & (R\d+) & (R\d+) & (R\d+)\\\\", tex, re.M)
assert [int(t[0]) for t in rows] == list(range(1, 7))
assert len({v for rowdata in rows for v in rowdata[2:]}) == 18
csc = {1: (1, 0, 0), 2: (2, 1, -1), 3: (-1, -1, 1)}
for a, residue, *ids in rows:
    r = int(residue)
    assert r == 2*int(a) % 7
    T = []
    for rid, length in zip(ids, (168, 168, 280)):
        item = catalogue[rid]
        base = int(item["base"])
        assert item["length"] == length and base**(N//length) == 2**E
        lam = item["lambda_tex"]
        assert lam.startswith("2^{"+a+"/7}")
        value = lam.split("/7}", 1)[1]
        cc = re.search(r"\\csc\(([23]?)\\pi/7\)", value)
        vec = csc[int(cc[1] or "1")]
        if r"2\sqrt{7}" in value:
            sign = -1 if "-" in value else 1
            vec = tuple(b+sign*t for b, t in zip((-6, 1, 2), vec))
        T.append(vec)
        H = [F(0)]*120
        for j, coeff in item["terms"]:
            assert j % h == r
            for k in range(N//length):
                H[(j+k*length-r)//h] += F(item["h"])*F(coeff, base**k)
        # Normalize the residue by the character substitution of (dm:conj).
        u = next(u for u in range(1, N) if gcd(u, N) == 1 and (u*r-1) % h == 0)
        chi = -1 if u % 8 in (3, 5) else 1
        normalized = [F(0)]*120
        for i, v in enumerate(H):
            wrap, k = divmod((u*r-1)//h + u*i, 120)
            normalized[k] += v*chi**i*F(2)**((1-u)*i//2 + E*wrap)
        coords = list(map(reduce_mod, quotient(normalized, Q)))
        assert all(sum(t*v for t, v in zip(line, coords)) % q == 0 for line in M)
    assert det3(T) != 0
    if r == 1:
        assert det3(T) == 3
        matrix = equation("ex7:three").split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0]
        assert list(map(int, re.findall(r"-?\d+", matrix))) == [x for row3 in T for x in row3]
print("All 18 lifts, residues, exact Q-divisions, modular equations and six value determinants passed.")


def vector(label):
    v = list(map(int, re.findall(r"-?\d+", equation(label).split("&=(", 1)[1])))
    assert len(v) == 20
    return v


D7 = vector("cb:eq:dseven")
CG = vector("b:catalan")
B = vector("cb:bellvec")
assert r"\frac{5}{1024}P(2,-1024,20,C_G)" in equation("b:catalan")
a, b = F(1), F(0)
for j in range(1, 21):
    a, b = (a-b)/2, (a+b)/2
    w = 4*(j % 2 == 0)-5*(-1)**j*(j % 5 == 0)
    assert 1024*(w+1)*a == D7[j-1]
    assert 1024*(1-w)*b == CG[j-1]
    if j <= 8:
        assert 32*(a-F(j % 2 == 0, 2**(j//2))) == [16,-16,-8,-16,-4,-4,2,0][j-1]
    assert CG[j-1] == 256*F([2,2,1,0][(j-1)%4], (-4)**((j-1)//4))-4*B[j-1]
assert (a, b) == (-F(1, 1024), 0)
print("Exact coefficient checks passed for D2, D7, Catalan and the Bellard difference.")


def li2(x, y, m):
    """Real and imaginary partial sums at x+iy."""
    assert x*x+y*y <= F(9, 16)
    a, b, u, v = F(1), F(0), F(0), F(0)
    for j in range(1, m+1):
        a, b = a*x-b*y, a*y+b*x
        u += a/(j*j)
        v += b/(j*j)
    return u, v


def atan_inv(k, m):
    return sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(m))


# Independent rational intervals. Use Machin's identity and the geometric
# expansion of 1/(1+x^2) about 2 in int_0^1 -log(x)/(1+x^2) dx.
m, n, t = 280, 120, 32
s = [li2(F(0), F(1,2), m), li2(F(1,8), F(1,8), m), li2(F(1,2), -F(1,2), m)]
re_part, im_part = [5*x-y+5*z for x, y, z in zip(*s)]
tail = 11*4*F(3,4)**(m+1)/(m+1)**2
pi = 16*atan_inv(5, t)-4*atan_inv(239, t)
pi_err = F(20, 5**(2*t+1))
assert 3 < pi < 4
cat = sum(F((-1)**j*comb(k,j), (2*j+1)**2*2**(k+1)) for k in range(n) for j in range(k+1))
assert abs(re_part-3*pi*pi/16) <= tail+F(3,2)*pi_err < F(1, 10**35)
assert abs(im_part+cat) <= tail+F(1, 2**n) < F(1, 10**35)
print("Complex identity: both components passed independent rational interval checks (radius < 10^-35).")
