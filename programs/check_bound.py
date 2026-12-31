"""Exact finite checks for the prime-order theorem. Python 3.9 or later.

Run python check_bound.py. This file uses only the standard library.
The analytic inequalities in the paper reduce the norm check to small
totients. The nine determinants include the possible exceptional column
at every prime. Coefficients of all polynomials are in ascending order.
"""
import ast
import re
from pathlib import Path
from itertools import permutations
from math import comb, gcd, prod


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


def chi(n):
    require(n % 2 == 1, n)
    return 1 if n % 8 in (1, 7) else -1


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def phi(n):
    return sum(gcd(k, n) == 1 for k in range(1, n+1))


def prime_factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def mu(n):
    primes = list(prime_factors(n))
    return (-1)**len(primes) if prod(primes) == n else 0


def order(q):
    return next(k for k in range(1, q) if pow(2, k, q) == 1)


def odd_norm(n, sign):
    """Odd norm N for sign 0 (unsplit) or +/-1 at n = 4m, m odd."""
    require((sign != 0) == (n % 8 == 4), n, sign)
    m = n//4 if sign else n
    numerator, denominator = 1, 1
    for d in divisors(m):
        exponent = mu(m//d)
        term = (2**d + sign*chi(m//d)*2**((d+1)//2) + 1
                if sign else 2**d-1)
        if exponent == 1:
            numerator *= term
        elif exponent == -1:
            denominator *= term
    require(numerator % denominator == 0, n, sign)
    return numerator//denominator


def small_norms():
    # phi(n)^2 >= n/2, and phi(m)^2 >= m for odd m. Both follow
    # prime by prime from phi(q^k)^2/q^k = q^(k-2) (q-1)^2.
    orders = [n for n in range(1, 33) if phi(n) <= 4]
    odd = [m for m in range(1, 37, 2) if phi(m) <= 6]
    require(orders == [1, 2, 3, 4, 5, 6, 8, 10, 12], orders)
    require(odd == [1, 3, 5, 7, 9], odd)
    labels = [(n, 0) for n in orders if n % 8 != 4]
    labels += [(4*m, sign) for m in odd for sign in (-1, 1)]
    norms = {key: odd_norm(*key) for key in sorted(labels)}
    exceptional = set()
    print("Order, sign, odd norm, primitive prime divisors")
    for key, value in norms.items():
        n, sign = key
        prim = [q for q in prime_factors(value) if order(q) == n]
        print(n, sign, value, prim)
        if not prim:
            exceptional.add(key)
    require(exceptional == {(1, 0), (4, -1), (6, 0), (12, -1), (20, -1)},
            exceptional)
    support = exceptional.copy()
    for key in exceptional:
        for q in prime_factors(norms[key]):
            parents = {r for r, v in norms.items() if r[0] == order(q) and v % q == 0}
            require(len(parents) == 1, key, q, parents)
            support.update(parents)
    keys = [(1, 0), (4, -1), (12, -1), (2, 0), (6, 0), (4, 1), (20, -1)]
    require(support == set(keys), support)
    require([norms[k] for k in keys] == [1, 1, 1, 3, 3, 5, 5], keys)
    print("Seven surviving factor labels before the sign change", keys)


def mul(f, g):
    z = [0]*(len(f)+len(g)-1)
    for i, b in enumerate(f):
        for j, c in enumerate(g):
            z[i+j] += b*c
    return z


def fold(f, a, p):
    """Remainder modulo X^p-a over the integers, before reducing mod p."""
    z = f[:]
    for j in range(len(z)-1, p-1, -1):
        z[j-p] += a*z[j]
    return z[:p]


def special(p, a):
    # It is essential to keep a modulo p^2 until division by p.
    f = [1]
    for _ in range(p):
        f = mul(f, [-a, 1])
    v = fold(f, a, p)
    require(all(c % p == 0 for c in v), p)
    u = [(c//p) % p for c in v]
    direct = [(a-a**p)//p] + [comb(p, k)//p * (-a)**(p-k) for k in range(1, p)]
    require(u == [c % p for c in direct], p, u)
    return u


def columns(p, a):
    e = chi(p)
    # W is the product of A, D*, G*, B_0, E, C*, H*.
    factors = [[1, 0, -2], [1, -2*e, 2], [1, -2*e, 2, -4*e, 4],
               [1, 0, 2], [1, 0, -2, 0, 4], [1, 2*e, 2],
               [1, -2*e, 2, 0, -4, 0, 8, -16*e, 16], special(p, a)]
    require(sum(len(f)-1 for f in factors[:7]) == 24)
    for f in factors:
        require(sum(c*a**j for j, c in enumerate(f)) % p != 0, p, f)
    # Columns are WU times the logarithmic derivative X f'/f.
    # Differentiating no factor yields WU itself, for f = X.
    data = []
    for chosen in range(9):
        t = [1]
        for i, f in enumerate(factors):
            g = [j*c for j, c in enumerate(f)] if i == chosen else f
            t = mul(t, g)
        data.append([c % p for c in fold(t, a, p)[:7]])
    for i in (3, 5):
        data[i] = [(x-y) % p for x, y in zip(data[i], data[i+1])]
    return [data[i] for i in (0, 1, 2, 3, 5, 8, 7)]


def determinant(cols):
    """Leibniz expansion, with row indices permuted across columns."""
    total = 0
    for perm in permutations(range(7)):
        inversions = sum(j > k for i, j in enumerate(perm) for k in perm[i+1:])
        total += (-1)**inversions * prod(cols[i][j] for i, j in enumerate(perm))
    return total


def main():
    small_norms()
    source = (Path(__file__).resolve().parent / 'lean' / 'PrimeMinors.lean').read_text('utf-8')
    tables = re.findall(r'def m(\d+) : List Row :=\s*(\[\[.*?\]\])', source, re.S)
    entries = {int(prime): ast.literal_eval(rows) for prime, rows in tables}
    targets = re.findall(r'theorem minor(\d+) : det 7 m(\d+) % (\d+) = (\d+) :=', source)
    primes = [p for p in range(17, 49) if list(prime_factors(p)) == [p]]
    require(primes == [17, 19, 23, 29, 31, 37, 41, 43, 47], primes)
    expected = [7, 18, 18, 7, 12, 1, 28, 35, 27]
    require(len(tables) == 9 and sorted(entries) == primes, "Lean matrices")
    require([tuple(map(int, row)) for row in targets] ==
            [(p, p, p, d) for p, d in zip(primes, expected)], "Lean statements")
    print("Prime, a modulo p^2, 7 by 7 determinant modulo p")
    for p, value in zip(primes, expected):
        a = pow(2, -((p+1)//2), p*p)
        cols = columns(p, a)
        rows = [list(row) for row in zip(*cols)]
        require(rows == entries[p], "matrix mismatch", p)
        if p == 17:
            require(rows[0] == [1, 9, 11, 13, 2, 4, 13], rows[0])
        d = determinant(cols) % p
        require(d == value and d != 0, p, a, d)
        print(p, a, d)
    print("PASS: all 441 entries and all nine residue statements match PrimeMinors.lean.")
    print("PASS: exceptional odd norms, seven factor labels and nine nonzero minors.")


if __name__ == "__main__":
    main()
