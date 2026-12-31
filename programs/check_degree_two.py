"""Independently reconstruct all degree-two catalogue rows, D1 through D10.

Python 3.10+ standard library only. All coefficient and interval operations
use integers or fractions. Interval agreement tests transcription and scaling.
The infinite-sum identities and the scope of the classification use the proofs
in the manuscript. This script does not test a period conjecture.
"""
import json
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def real_powers(q, two_real_part, count):
    """Re(z**j) with |z|**2=q and 2 Re(z) in Q(sqrt(3)).

    Store a+b sqrt(3) as (a,b). Both z and its conjugate solve
    Y**2 - (2 Re z)Y + q = 0.
    """
    a, b = map(Q, two_real_part)
    older = (Q(1), Q(0))
    prev = (a / 2, b / 2)
    for _ in range(count):
        yield prev
        x, y = prev
        prev, older = (a*x + 3*b*y - q*older[0], b*x + a*y - q*older[1]), prev


def paired(q, first, second, count=48):
    """Raw degree-two sequence in Section 14, before angular scaling."""
    out = []
    traces = zip(real_powers(q, first, count), real_powers(q, second, count))
    for j, ((a,b), (c,d)) in enumerate(traces, 1):
        assert b+d == 0
        out.append(a+c - (2*q**(j//2) if j % 2 == 0 else 0))
    return out


def gaussian(count=40):
    """Section 15, real part of ((1+i)/2)**j with the three phase weights."""
    x, y = Q(1), Q(0)
    for j in range(1, count+1):
        x, y = (x-y)/2, (x+y)/2
        yield Q(16,3)*x*(15 + (-1)**j*(10-25*(j % 5 == 0)))


def cubic(j, s):
    """Rational numerator after absorbing 9/14 from Section 16.

    In Section 19 the cosine at an odd j is its tabulated sign times
    1/sqrt(2), cancelling the half-integral power of 2.
    """
    if (j-2*s) % 3:
        return Q(0)
    a = (32 + 200*(j % 5 == 0)) * (1,1,0,-1,-1,-1,0,1)[j % 8]
    if j % 2 == 0:
        a += 4*(28,-24,28,-136)[(j//2-1) % 4]
    exponent, rem = divmod(2*s-j, 6)
    assert rem == (3 if j % 2 else 0)
    return Q(9,14)*a*Q(2)**exponent


def normalized(i, B, N, coefficients, multiplier="1"):
    """Check one full repeat, extract a positive scalar and coprime integers."""
    assert len(coefficients) >= 2*N
    assert all(coefficients[j] == B*coefficients[j+N] for j in range(N))
    v = coefficients[:N]
    denominator = lcm(*(x.denominator for x in v))
    integers = [int(denominator*x) for x in v]
    common = gcd(*integers)
    assert common > 0
    h = Q(common,denominator)
    entries = [[j,z//common] for j,z in enumerate(integers,1) if z]
    assert gcd(*(v for _,v in entries)) == 1
    dense = dict(entries)
    assert all(h*dense.get(j,0) == x for j,x in enumerate(v,1))
    return dict(id=f"D{i}", group=min(i,8), base=str(B), length=N,
                lambda_tex=multiplier, h=str(h), terms=entries)


def reconstruct():
    # Section 14: beta in units of pi/12, squared radius q and
    # the two values 2 Re(z), 2 Re(w) as pairs in Q(sqrt(3)).
    specs = [
        (64,6,2,Q(1,4),(Q(1,2),0),(Q(1,2),0)),
        (16,8,3,Q(1,2),(1,0),(1,0)),
        (729,12,2,Q(1,3),(1,0),(0,0)),
        (Q(4096,729),12,4,Q(3,4),(Q(3,2),0),(Q(3,2),0)),
        (Q(531441,4096),24,3,Q(2,3),(1,Q(1,3)),(1,Q(-1,3))),
        (-64,12,2,Q(1,2),(Q(1,2),Q(1,2)),(Q(1,2),Q(-1,2))),
    ]
    raw = [paired(q,z,w) for B,N,b,q,z,w in specs]
    rows = []
    for i,(B,N,b,_,_,_) in enumerate(specs,1):
        if i == 6:
            vec = [Q(144,5)*(x-y) for x,y in zip(raw[1],raw[5])]
        else:
            vec = [Q(144,b*b)*x for x in raw[i-1]]
        rows.append(normalized(i,B,N,vec))
    rows.append(normalized(7,-1024,20,list(gaussian())))
    # D8 is a D2 lift. Collect five blocks, dilate offsets by three,
    # and multiply the numerators by 3**2 for the squared denominators.
    lift = [Q(0)]*240
    for t in range(10):
        for j in range(1,9):
            lift[3*(8*t+j)-1] = 9*16*raw[1][j-1]/16**t
    rows.append(normalized(8,2**20,120,lift))
    for s in (1,2):
        vec = [cubic(j,s) for j in range(1,241)]
        rows.append(normalized(8+s,2**20,120,vec,"2^{"+str(s)+"/3}"))
    return rows


# Independent evaluation with outward rounding on a fixed integer grid.
SCALE = 10**100


def arctan_interval(q):
    lo, hi, n, power = 0, 0, 0, q
    while True:
        den = (2*n+1)*power
        if den > SCALE:
            # Alternating tail in absolute value less than one grid unit.
            return lo-1, hi+1
        term = (-1)**n*SCALE // den
        lo += term
        hi += term+1
        n += 1
        power *= q*q


def target_interval(s):
    a,b = arctan_interval(5)
    c,d = arctan_interval(239)
    lo,hi = 16*a-4*d,16*b-4*c
    assert 0 < lo < hi
    left, right = SCALE, 2*SCALE
    target = (2**s)*SCALE**3
    while right-left>1:
        mid = (left+right)//2
        if mid**3<=target:
            left = mid
        else:
            right = mid
    assert left**3 <= target < right**3
    return (lo*lo*left // SCALE**2, hi*hi*right // SCALE**2 + 1)


def sum_interval(row):
    B, N, h = Q(row["base"]),row["length"],Q(row["h"])
    mass = h*sum(abs(v) for _,v in row["terms"])
    lo, hi = 0, 0
    block, factor = 0, Q(1)
    while True:
        # Ignore the denominators in the remaining geometric tail.
        if SCALE*mass*abs(factor)*abs(B) < abs(B)-1:
            return lo-1, hi+1
        mult = SCALE*factor*h
        for j,v in row["terms"]:
            term = (mult.numerator*v)//(mult.denominator*(block*N+j)**2)
            lo += term
            hi += term+1
        block += 1
        factor /= B


def main():
    rows = json.loads((HERE/"degree_two.json").read_text(encoding="utf8"))
    assert rows == reconstruct()
    for i,row in enumerate(rows,1):
        lo,hi = sum_interval(row)
        a,b = target_interval(max(0,i-8))
        assert lo<=hi and a<=b and max(lo,a)<=min(hi,b), row["id"]
        assert (max(hi,b)-min(lo,a))*10**90 < SCALE
    print("Degree two: 10 exact normalized rows,",
          sum(r["length"] for r in rows), "positions and",
          sum(len(r["terms"]) for r in rows), "nonzero entries.")
    print("All ten series and targets have overlapping rational enclosures, "
          "each union of width below 10^-90.")


if __name__ == "__main__":
    main()
