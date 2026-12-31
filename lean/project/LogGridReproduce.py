"""Recompute the five integer profiles and twelve odd-test intervals.

Run with Python 3.10 or later from any directory. The local Lean sources are
read but never modified. This independent calculation uses only integers and
fractions. The Lean kernel verifies the certificates without invoking Python.
"""
from fractions import Fraction
from functools import reduce
from math import lcm
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
ORBITS = {
    0: [-2, 0, 1],
    2: [2, 0, 1],
    4: [2, -2, 1],
    6: [2, 2, 1],
    8: [4, 0, -2, 0, 1],
    12: [4, -4, 2, -2, 1],
    16: [16, -16, 8, 0, -4, 0, 2, -2, 1],
}
# Coordinates in the seven orbit bases, indexed as in the manuscript.
ZERO_ROWS = {
    "h2a": {4: -2, 6: 2, 7: 2, 12: 2, 14: 1, 15: -1, 18: 1},
    "h2b": {5: -8, 6: 16, 7: 8, 12: 16, 13: -8, 14: 8, 15: -8, 23: 1},
    "h3a": {1: -2, 3: -3, 5: 1},
    "h3b": {1: 12, 3: 12, 7: 4, 16: -8, 17: 8, 18: -4, 19: -2, 20: 2, 22: -1, 23: 1},
    "h5a": {1: -3, 3: 1, 4: 8, 5: -4, 6: -10, 7: -5, 9: -1, 12: -4, 13: 2, 14: -2, 15: 2},
}


def require(test, message):
    if not test:
        raise ValueError(message)


def product(p, q):
    coeffs = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            coeffs[i + j] += u * v
    return coeffs


def division(p, q):
    """Euclidean division by a monic polynomial, retaining all zero slots."""
    require(q[-1] == 1, "The divisor must be monic")
    rem = p[:]
    quot = [0] * (len(p) - len(q) + 1)
    for j in reversed(range(len(quot))):
        quot[j] = rem.pop()
        for i, v in enumerate(q[:-1]):
            rem[i + j] -= quot[j] * v
    return quot, rem


def solve(columns, target):
    """Solve a system over Q and clear the common denominator."""
    n = len(columns)
    matrix = [
        list(map(Fraction, row)) + [Fraction(target.get(i, 0))]
        for i, row in enumerate(zip(*columns, strict=True))
    ]
    require(len(matrix) == n, "Expected a square interpolation matrix")
    for i in range(n):
        k = next(k for k in range(i, n) if matrix[k][i])
        matrix[i], matrix[k] = matrix[k], matrix[i]
        matrix[i] = [v / matrix[i][i] for v in matrix[i]]
        for k in range(n):
            if k != i:
                matrix[k] = [
                    v - matrix[k][i] * u
                    for v, u in zip(matrix[k], matrix[i], strict=True)
                ]
    sol = [row[-1] for row in matrix]
    scale = lcm(*(c.denominator for c in sol))
    return scale, [int(scale * c) for c in sol]


def read_row(source, name):
    match = re.search(r"\b" + name + r" : (?:CRT\.)?Row := \[([\d,\s-]+)\]", source)
    require(match is not None, f"Missing row {name}")
    return [int(v) for v in match[1].split(",")]


def enclosure(profile, h, a, flip, d):
    """Enclose a progression sum after removing the common factor rho^d."""
    lower = upper = Fraction(0)
    tail = Fraction(100001, 100000)
    for k, value in enumerate(profile):
        j = 1 + h * k
        x = ((-a if flip else a) * j) % (120 * h)
        require(x > 0 and (x - j - d) % (2 * h) == 0, "Radius reduction failed")
        sign = 1 if a == 1 else (-1) ** k
        lead = Fraction(value * sign, x * x) * Fraction(2) ** ((j + d - x) // (2 * h))
        lower += min(lead, lead * tail)
        upper += max(lead, lead * tail)
    return lower, upper


def main():
    bridge = (ROOT / "LogGridBridge.lean").read_text("utf-8")
    high = (ROOT / "LogGridHigh.lean").read_text("utf-8")
    tests = (ROOT / "LogGridIntervals.lean").read_text("utf-8")
    library = reduce(product, ORBITS.values())
    complement, rem = division([-2**60] + [0] * 119 + [1], library)
    require(not any(rem), "Orbit product does not divide the binomial")
    require(complement == read_row(bridge, "complement"), "Complement mismatch")
    columns = [
        [v for orbit in ORBITS.values() for v in division([0] * i + complement, orbit)[1]]
        for i in range(24)
    ]
    profiles = {}
    for name, row in ZERO_ROWS.items():
        scale, coeffs = solve(columns, row)
        profile = product(complement, coeffs)
        profiles[name] = profile
        section = high.split(f"def {name}_poly :", 1)[1].split("#print axioms", 1)[0]
        require(read_row(high, name + "_poly") == profile, f"{name} profile mismatch")
        require(read_row(section, "q") == coeffs, f"{name} complement quotient mismatch")
        for i, orbit in ORBITS.items():
            quot, rem = division(profile, orbit)
            require(read_row(section, "q" + str(i)) == quot, f"{name} quotient {i} mismatch")
            require(rem == [scale * row.get(i + k, 0) for k in range(len(orbit) - 1)],
                    f"{name} remainder {i} mismatch")
        print(f"{name}  120 coefficients, 7 orbit congruences, scale {scale}")
    pattern = (r"checked (\d+) (\d+) (\d+) (true|false) (h\d[ab])_poly "
               r"\((-?\d+/\d+)\) \((-?\d+/\d+)\) = true")
    seen = set()
    for h, a, d, flip, name, lo, hi in re.findall(pattern, tests):
        key = name, int(a), flip == "true"
        require(int(h) == int(name[1]) and key not in seen, f"Invalid test {key}")
        lower, upper = enclosure(profiles[name], int(h), int(a), key[2], int(d))
        require(Fraction(lo) <= lower <= upper <= Fraction(hi), f"Invalid interval {key}")
        seen.add(key)
    expected = {(name, a, flip) for name in ["h2a", "h2b", "h3a", "h5a"]
                for a in ([1, 11] if name.startswith("h2") else [1])
                for flip in [False, True]}
    require(seen == expected, f"Unexpected interval inventory {seen ^ expected}")
    print("All 12 rational enclosures verified.")


if __name__ == "__main__":
    main()
