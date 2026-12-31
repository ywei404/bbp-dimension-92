"""Reconstruct §12 finite witnesses from the orbit labels in SharpBasis.

Only exact integers are used. Lean checks the resulting witnesses independently.
See ModRank, SheetNextEntries and SheetNextBalanced for the predicates.
"""
from dataclasses import dataclass
from functools import cache
from math import gcd
import re


@dataclass(frozen=True)
class Grid:
    u: int
    v: int
    h: int
    E: int
    q: int
    factors: tuple

    @property
    def D(self):
        return sum(len(p) - 1 for p in self.factors)


def grids(source, family):
    """The support lists fix the order. Only five grids use the alternate prime."""
    u, v = map(int, family)
    alt = {'21': (9367, 13889, 18241), '32': (181, 1991)}
    labels = {name: tuple(map(int, coeffs.split(','))) for name, coeffs in re.findall(
        r'private def (poly\d+_\d+) : Label := \(\d+,\[([-\d, ]+)\]\)', source)}
    for group in re.findall(r'def grids'+family+r'_\d+ : List Grid := \[(.*?)\]\s*theorem', source, re.S):
        for h, E, D, names in re.findall(r'⟨(\d+),(\d+),(\d+),\[([^\]]+)\]⟩', group):
            q = 1013 if int(h) in alt.get(family, ()) else 1009
            g = Grid(u, v, int(h), int(E), q, tuple(labels[n.strip()] for n in names.split(',')))
            if g.D != int(D):
                raise ValueError(f"Grid degree mismatch at {family}/{h}")
            yield g


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                result[i+j] += x*y
    return result


@cache
def polynomial(u, v, E, q, factors):
    """Divide X^(2E) − (u/v)^E by the monic support product over F_q."""
    a = [1]
    for f in factors:
        a = multiply(a, f)
    scale = pow(a[-1], -1, q)
    g = [(i, x*scale % q) for i, x in enumerate(a) if x % q]
    rem = [-pow(u*pow(v, -1, q), E, q)] + [0]*(2*E-1) + [1]
    b = [0]*(len(rem)-len(a)+1)
    for j in reversed(range(len(b))):
        b[j] = rem[j+len(a)-1] % q
        for i, x in g:
            rem[j+i] -= b[j]*x
    if not b or b[-1] != 1 or any(x % q for x in rem):
        raise ValueError("Inexact support quotient")
    return a, b


def slots(g):
    """Solve table[j] = rhs[j] + z * table[j+N] around one q-cycle."""
    u, v, h, E, q = g.u, g.v, g.h, g.E, g.q
    N = 2*h*E
    z = pow(v*pow(u, -1, q), E, q)
    C = pow(2*h, -1, q) * ((u**(q-1)-v**(q-1))//q) % q
    rhs = [C] + [-pow(j, -1, q) for j in range(1, q)]
    order = [i*N % q for i in reversed(range(q))]
    s = 0
    for j in order:
        s = (rhs[j]+z*s) % q
    table = [0]*q
    first = s = s*pow(1-pow(z, q, q), -1, q) % q
    for j in order:
        s = table[j] = (rhs[j]+z*s) % q
    if table[0] != first:
        raise ValueError("Slot recurrence did not close")
    return z, table


def rows(g, z, table):
    n, q, h = 2*g.E, g.q, g.h
    if h == 1:
        yield 0, [0]*(n-1) + [1]
        if g.u == 2:
            yield -1, [0 if k%2 == 0 else (4 if (k+1)%3 == 0 else 1)*pow(-2, k//2, q)%q
                       for k in range(n)]
    modulus, positive = {(2,1):(8,(1,7)), (3,2):(24,(1,5,19,23)),
                         (3,1):(12,(1,11)), (4,3):(12,(1,11))}[g.u,g.v]
    N = n*h
    inv = g.v*pow(g.u, -1, q) % q
    jump = pow(z, -1, q)
    for t in range(1, N, 2):
        if gcd(t, N) != 1:
            continue
        sign = 1 if t%modulus in positive else -1
        step = sign*pow(inv, t//2, q) % q
        # Geometric factors change at the wraparound of the grid.
        weight, offset = pow(jump, t//N, q), t%N
        whole, stride = divmod(t*h, N)
        step = step*pow(jump, whole, q) % q
        row = []
        for _ in range(n):
            value = table[offset%q] if offset else z*table[N%q]
            row.append(value*weight % q)
            weight = weight*step % q
            offset += stride
            if offset >= N:
                offset -= N
                weight = weight*jump % q
        yield t, row


def pack40(xs):
    # At most 65535 products of two 10-bit residues fit in one limb.
    return int.from_bytes(b''.join(x.to_bytes(5, 'little') for x in xs), 'little')


def select(g, b, z, table):
    """First independent projected rows and their pivots, in paper order."""
    q, n, D = g.q, 2*g.E, g.D
    if n >= 65536 or q > 1024 or D > 64:
        raise ValueError("Unexpected packing bounds")
    right = pack40(reversed(b))
    basis, indices, cols, selected = {}, [], [], []
    for t, raw in rows(g, z, table):
        dot = (pack40(raw)*right) >> (40*(len(b)-1))
        row = [((dot >> (40*i)) & ((1<<40)-1)) % q for i in range(D)]
        reduced = row
        for i in range(D):
            c = reduced[i]
            if not c:
                continue
            if i in basis:
                reduced = [(x-c*y)%q for x,y in zip(reduced, basis[i])]
                continue
            scale = pow(c, -1, q)
            basis[i] = [x*scale%q for x in reduced]
            indices.append(t)
            cols.append(i)
            selected.append(row)
            break
        if len(cols) == D:
            break
    return indices, cols, [[row[i] for i in cols] for row in selected]


def witnesses(A, q):
    """Gauss-Jordan inverse B and the integral witness K for AB = I + qK."""
    n = len(A)
    T = [a + [int(i == j) for j in range(n)] for i,a in enumerate(A)]
    for j in range(n):
        pivot = next(i for i in range(j,n) if T[i][j])
        T[pivot], T[j] = T[j], T[pivot]
        scale = pow(T[j][j], -1, q)
        T[j] = [x*scale%q for x in T[j]]
        for i in range(n):
            if i != j and (c := T[i][j]):
                T[i] = [(x-c*y)%q for x,y in zip(T[i], T[j])]
    B = [r[n:] for r in T]
    K = []
    for i,a in enumerate(A):
        quotients = []
        for j,col in enumerate(zip(*B)):
            k, rem = divmod(sum(x*y for x,y in zip(a,col))-int(i == j), q)
            if rem or not 0 <= k < 65536:
                raise ValueError(f"Invalid product at {i},{j}")
            quotients.append(k)
        K.append(quotients)
    return B, K


def pack(xs, bits):
    return sum(x << (bits*i) for i,x in enumerate(xs))


def array(xs, separator=','):
    return '['+separator.join(map(str,xs))+']'


def certificate(g):
    """Return a Lean literal and the projection data, with no stored matrices."""
    a, b = polynomial(g.u, g.v, g.E, g.q, g.factors)
    z, values = slots(g)
    ids, cols, A = select(g, b, z, values)
    B, K = witnesses(A, g.q)
    r = len(ids)
    head = f'{g.u},{g.v},{g.h},{g.E},{g.q},{g.D},{r}'
    fields = [head, array(ids), array(cols)]
    for matrix, bits in [(A,10),(B,10),(K,16)]:
        fields.append(array((pack(row,bits) for row in matrix), ',\n   '))
    return '⟨'+',\n  '.join(fields)+'⟩', (g.h, g.E, r, a, b, z, pack(values,10), g.q)
