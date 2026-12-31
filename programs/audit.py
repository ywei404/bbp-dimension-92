"""Audit the sparse BBP catalogue and its 92-dimensional multiplier span.

Run python audit.py [catalogue.json] [--minors]. Python >= 3.9, standard library.
No floating point is used in the error or rank tests. Decimal formats the report.
The numerical enclosures test the data. They do not prove exact equality.
The independence argument separating distinct radical sectors is in the paper.
"""
import argparse
import json
import re
from collections import Counter, defaultdict
from decimal import Decimal
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path


def check(ok, *why):
    if not ok:
        raise ValueError(why)


# --- Rational interval calculations. Both endpoints have denominator UNIT. ---
PLACES = 145
UNIT = 10**PLACES
TAIL = Q(1, 10**120)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


class Interval:
    def __init__(self, lo, hi):
        check(lo <= hi, "empty interval")
        self.lo, self.hi = lo, hi

    @staticmethod
    def exact(v):
        if isinstance(v, Interval):
            return v
        x = UNIT * Q(v)
        return Interval(floor(x), ceil(x))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, b):
        b = self.exact(b)
        return Interval(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        b = self.exact(b)
        v = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(v)//UNIT, -((-max(v))//UNIT))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = self.exact(b)
        check(b.lo*b.hi > 0, "division interval contains zero")
        return self * Interval(UNIT**2//b.hi, -((-UNIT**2)//b.lo))

    def __rtruediv__(self, b):
        return self.exact(b)/self

    def mag(self):
        return max(abs(self.lo),abs(self.hi))


def atan_bound(n):
    # Even number of terms, so the first omitted term is positive.
    lo = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(112))
    hi = lo + Q(1, 225*n**225)
    return Interval(floor(UNIT*lo),ceil(UNIT*hi))


PI = 16*atan_bound(5) - 4*atan_bound(239)


@lru_cache(None)
def radical(n, e):
    """Enclose n^e by integer bisection. e is an exact rational."""
    a, b = e.numerator, e.denominator
    if a == 0:
        return Interval.exact(1)
    if a < 0:
        return 1/radical(n,-e)
    target = UNIT**b*n**a
    lo, hi = 0, UNIT
    while hi**b <= target:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**b <= target:
            lo = mid
        else:
            hi = mid
    return Interval(lo,hi)


class Real:
    def sqrt(self, n):
        return radical(n, Q(1,2))

    @lru_cache(None)
    def sin(self, p, q):
        # Exact reflection into [0,pi/2]. The alternating-series error
        # is at most the first omitted term on that interval.
        k = p % (2*q)
        if k > q:
            return -self.sin(k-q,q)
        if 2*k > q:
            return self.sin(q-k,q)
        x = PI*k/q
        neg_x2 = -x*x
        term, v = x, Interval.exact(0)
        for j in range(80):
            v += term
            term = term*neg_x2/((2*j+2)*(2*j+3))
        return v+Interval(-term.mag(),term.mag())

    def cos(self, p, q):
        return self.sin(q-2*p,2*q)


def series(rec):
    """Enclose h times the sparse block including the omitted tail."""
    B, N, h, terms = Q(rec["base"]),rec["length"],Q(rec["h"]),rec["terms"]
    check(type(N) is int and N >= 1 and abs(B)>1 and h>0, rec["id"])
    check(terms and all(type(i) is int and 1<=i<=N and
                        type(v) is int and v != 0 for i,v in terms), rec["id"])
    indices = [i for i,v in terms]
    check(indices == sorted(set(indices)), rec["id"], "offset order")
    check(gcd(*(v for i,v in terms)) == 1, rec["id"], "coefficient gcd")
    mass = h*sum(abs(v) for i,v in terms)/(1-1/abs(B))
    j0 = indices[0]
    f, M, total = Q(1), 0, Interval.exact(0)
    while True:
        bound = mass*abs(f)/(M*N+j0)
        if bound < TAIL:
            break
        for j,v in terms:
            total += Interval.exact(h*f*v/(N*M+j))
        f /= B
        M += 1
    err = ceil(UNIT*bound)
    return total+Interval(-err,err)


# --- Exact arithmetic in Q[z]/Phi_m(z), with ascending coefficients. ---
def trim(x):
    t = list(x)
    while t and t[-1] == 0:
        t.pop()
    return tuple(t)


def plus(a,b):
    c = list(a)+[Q(0)]*max(0,len(b)-len(a))
    for j,v in enumerate(b):
        c[j] += v
    return trim(c)


def times(a,b):
    c = [Q(0)]*(len(a)+len(b))
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if v:
                    c[i+j] += u*v
    return trim(c)


def divide(a,b):
    check(b, "polynomial division by zero")
    r = a
    q = [Q(0)]*max(0,len(a)-len(b)+1)
    while len(r) >= len(b):
        j = len(r)-len(b)
        t = q[j] = Q(r[-1],b[-1])
        r = plus(r, (0,)*j + tuple(-t*u for u in b))
    return trim(q),r


@lru_cache(None)
def phi(n):
    p = (-1,)+(0,)*(n-1)+(1,)
    for d in range(1,n):
        if n%d == 0:
            p,r = divide(p,phi(d))
            check(not r, "cyclotomic division")
    return p


class Number:
    def __init__(self, m, terms):
        self.m = m
        self.v = divide(trim(terms),phi(m))[1]

    def cast(self,b):
        if isinstance(b,Number):
            check(b.m == self.m, "incompatible fields")
            return b
        return Number(self.m,(Q(b),))

    def __neg__(self):
        return Number(self.m,[-v for v in self.v])

    def __add__(self,b):
        return Number(self.m,plus(self.v,self.cast(b).v))

    __radd__ = __add__

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return b + (-self)

    def __mul__(self,b):
        return Number(self.m,times(self.v,self.cast(b).v))

    __rmul__ = __mul__

    def inverse(self):
        old, new, a, b = phi(self.m), self.v, (), (1,)
        while new:
            q,r = divide(old,new)
            old,new = new,r
            a,b = b,plus(a, times(tuple(-t for t in q),b))
        check(len(old)==1,"nonunit")
        out = Number(self.m, [Q(x,old[0]) for x in a])
        check((out*self).v == (1,), "inverse check")
        return out

    def __truediv__(self,b):
        return self * self.cast(b).inverse()

    def __rtruediv__(self,b):
        return self.inverse() * b


class Field:
    def __init__(self,m):
        self.m = m
        self.i = self.z(1,4)

    def z(self,p,q):
        check(self.m%q == 0,"conductor",self.m,q)
        return Number(self.m,(0,)*((p*(self.m//q)) % self.m)+(1,))

    def sin(self,p,q):
        return self.i*(self.z(-p,2*q)-self.z(p,2*q))*Q(1,2)

    def cos(self,p,q):
        return (self.z(-p,2*q)+self.z(p,2*q))*Q(1,2)

    def sqrt(self,n):
        if n == 2:
            x = 2*self.cos(1,4)
        elif n == 3:
            x = 2*self.cos(1,6)
        elif n == 5:
            x = 1+4*self.cos(2,5)
        elif n == 6:
            x = self.sqrt(2)*self.sqrt(3)
        elif n == 7:
            x = 2*(-self.sin(1,7)+self.sin(2,7)+self.sin(3,7))
        else:
            raise ValueError(n)
        check((x*x).v == (n,), "radical square", n)
        return x

# --- The same target grammar feeds both rational intervals and number fields. ---
WEIGHTS = {11:(-20,-62,-16,-80,-34),13:(38,24,62,74,34,72)}


def unpack(s):
    """Return a,b and the angular expression in lambda=2^a 3^b alpha."""
    m = re.match(r"(2|3|\(3/2\))\^\{(-?\d+)/(\d+)\}",s)
    a,b = Q(0),Q(0)
    if m:
        q = Q(int(m[2]),int(m[3]))
        if m[1]=="2":
            a = q
        elif m[1]=="3":
            b = q
        else:
            a,b = -q,q
        s = s[m.end():]
    return a,b,s


def trig(K, op, p, q):
    if op == "sin":
        return K.sin(p,q)
    if op == "cos":
        return K.cos(p,q)
    if op == "tan":
        return K.sin(p,q)/K.cos(p,q)
    if op == "csc":
        return 1/K.sin(p,q)
    raise ValueError(op)


def angular(K,s):
    if s in ("","1"):
        return 1
    m = re.fullmatch(r"\\sqrt\{(\d+)\}",s)
    if m:
        return K.sqrt(int(m[1]))
    m = re.fullmatch(r"\\(sin|cos|tan|csc)\((\d*)\\pi/(\d+)\)",s)
    if m:
        return trig(K,m[1],int(m[2] or 1),int(m[3]))
    m = re.fullmatch(r"W_\{(11|13)\}\((\d+)\)",s)
    if m:
        d,r = int(m[1]),int(m[2])
        check(1 <= r < d, "weighted sine index")
        return sum(v*K.sin(2*r*j,d) for j,v in enumerate(WEIGHTS[d],1))
    if s in (r"(3+\sqrt{5})",r"(3-\sqrt{5})"):
        return 3 + (1 if "+" in s else -1)*K.sqrt(5)
    if s == r"(4\sin(\pi/5)-3\sin(2\pi/5))":
        return 4*K.sin(1,5)-3*K.sin(2,5)
    if s == r"(3\sin(\pi/5)+4\sin(2\pi/5))":
        return 3*K.sin(1,5)+4*K.sin(2,5)
    m = re.fullmatch(r"\(2\\sqrt\{7\}([+-])\\csc\((\d*)\\pi/7\)\)",s)
    if m:
        return 2*K.sqrt(7)+(1 if m[1]=="+" else -1)/K.sin(int(m[2] or 1),7)
    raise ValueError(s)


def conductor(s):
    m = 4
    for n in re.findall(r"\\sqrt\{(\d+)\}",s):
        m = lcm(m,{2:8,3:12,5:5,6:24,7:28}[int(n)])
    for q in re.findall(r"\\pi/(\d+)",s)+re.findall(r"W_\{(\d+)\}",s):
        m = lcm(m,2*int(q))
    return m


def sector_matrix(rows):
    a0,b0 = rows[0][1:3]
    m = 4
    for rid,a,b,s in rows:
        for diff,n in ((a-a0,8),(b-b0,12)):
            check(diff.denominator in (1,2),rid,"wrong sector")
            if diff.denominator == 2:
                m = lcm(m,n)
        m = lcm(m,conductor(s))
    K = Field(m)
    def power(n,d):
        k,rem = divmod(int(2*d),2)
        return Q(n)**k * (K.sqrt(n) if rem else 1)
    matrix = []
    for rid,a,b,s in rows:
        value = Number(m,(1,))*power(2,a-a0)*power(3,b-b0)*angular(K,s)
        matrix.append([Q(x) for x in value.v] + [Q(0)]*(len(phi(m))-1-len(value.v)))
    return m,matrix


def minor(A):
    """Column pivots, then determinant in the original row order."""
    A = [row[:] for row in A]
    col, det = [], Q(1)
    rows = len(A)
    for j in range(len(A[0])):
        k = len(col)
        if k==rows:
            break
        i = next((i for i in range(k,rows) if A[i][j]),None)
        if i is None:
            continue
        if i!=k:
            A[i],A[k] = A[k],A[i]
            det = -det
        det *= A[k][j]
        for i in range(k+1,rows):
            q = A[i][j]/A[k][j]
            A[i] = [a-q*b for a,b in zip(A[i],A[k])]
        col.append(j)
    return col,det


def rank_audit(sectors, verbose):
    distribution = Counter()
    total = 0
    for key,rows in sectors.items():
        ids = [rid for rid,a,b,s in rows]
        m,A = sector_matrix(rows)
        pivots,det = minor(A)
        rank = len(pivots)
        check(rank==len(rows) and det!=0, "singular sector", ids)
        if verbose or "R4" in ids or "R1" in ids:
            print("Sector",",".join(map(str,key)),"rows",",".join(ids),
                  "conductor",m,"columns",",".join(map(str,pivots)),"det",det)
        distribution[rank] += 1
        total += rank
    check(distribution==Counter({1:38,2:3,3:10,4:3,6:1}), "group counts")
    check(len(sectors)==55 and total==92, "rank")
    print("PASS: 55 radical sectors. Counts by rank",dict(sorted(distribution.items())))
    print("Exact sum of within-sector ranks:",total)


def main(path, verbose):
    rows = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    check([r["id"] for r in rows]==["R"+str(i) for i in range(1,105)],"row IDs")
    extra = {r["id"] for r in rows if r["group"]==23}
    check(extra=={"R"+str(i) for i in range(93,105)},"companions")
    main_rows = [r for r in rows if r["id"] not in extra]
    check({r["group"] for r in main_rows}==set(range(1,23)), "construction labels")
    check(len({(Q(r["base"]),r["length"]) for r in main_rows})==22,"distinct grids")
    slots = sum(r["length"] for r in rows)
    nonzero = sum(len(r["terms"]) for r in rows)
    main_nz = sum(len(r["terms"]) for r in main_rows)
    check((slots,nonzero,main_nz)==(46140,4284,3484),"support totals")
    sectors = defaultdict(list)
    R = Real()
    worst = (0,"")
    for rec in rows:
        rid = rec["id"]
        a,b,s = unpack(rec["lambda_tex"])
        target = PI*radical(2,a)*radical(3,b)*angular(R,s)
        residual = series(rec)-target
        check(residual.lo <= 0 <= residual.hi, rid, "disjoint enclosures")
        check(residual.mag()*10**110 < UNIT, rid,"width")
        worst = max(worst,(residual.mag(),rid))
        if rid not in extra:
            sectors[(a%Q(1,2),b%Q(1,2))].append((rid,a,b,s))
    print("PASS: 104 normalized sparse vectors,",slots,"positions,",nonzero,
          "nonzeros including",main_nz,"in the main table.")
    print("PASS: 104 series-target enclosures contain zero after subtraction.")
    print("Largest absolute residual upper bound:",
          str(Decimal(worst[0]).scaleb(-PLACES)), "at",worst[1])
    rank_audit(sectors,verbose)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue",nargs="?",type=Path,
                        default=Path(__file__).with_name("catalogue.json"))
    parser.add_argument("--minors",action="store_true",help="show all exact sector minors")
    args = parser.parse_args()
    main(args.catalogue,args.minors)
