"""Independent decimal check of all 120 series. Python 3 standard library only."""
import csv
import json
import re
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from pathlib import Path

getcontext().prec = 160
ROOT = Path(__file__).resolve().parents[2]


def decimal(x):
    q = Q(x)
    return D(q.numerator) / q.denominator


def atan_inv(q):
    a = D(1) / q
    t, s, n = a, D(0), 1
    while s + t / n != s:
        s += t / n
        t *= -a * a
        n += 2
    return s


PI = 16 * atan_inv(5) - 4 * atan_inv(239)


def trig(name, a, b):
    x = PI * ((a + b) % (2*b) - b) / b
    if name == "tan":
        return trig("sin", a, b) / trig("cos", a, b)
    if name == "csc":
        return 1 / trig("sin", a, b)
    t, n = (x, 1) if name == "sin" else (D(1), 0)
    s = D(0)
    while s + t != s:
        s += t
        t *= -x*x / ((n+1)*(n+2))
        n += 2
    return s


def atom(t):
    if t.isdigit():
        return D(t)
    t = t.replace(r"\sqrt3", r"\sqrt{3}")
    m = re.fullmatch(r"(\d*)\\sqrt\{(\d+)\}", t)
    if m:
        return int(m[1] or 1) * D(m[2]).sqrt()
    m = re.fullmatch(r"(\d*)\\(tan|sin|cos|csc)\((\d*)\\pi/(\d+)\)", t)
    if m:
        return int(m[1] or 1) * trig(m[2], int(m[3] or 1), int(m[4]))
    raise ValueError(t)


def target(t):
    scale = D(1)
    m = re.match(r"^(\(3/2\)|[23])\^\{(-?\d+/\d+)\}", t)
    if m:
        scale = decimal(m[1].strip("()")) ** decimal(m[2])
        t = t[m.end():] or "1"
    m = re.fullmatch(r"W_\{(11|13)\}\((\d+)\)", t)
    if m:
        p, r = map(int, m.groups())
        w = {11: [-20, -62, -16, -80, -34], 13: [38, 24, 62, 74, 34, 72]}[p]
        return scale * sum(c * trig("sin", 2*r*j, p) for j, c in enumerate(w, 1))
    if t.startswith("(") and t.endswith(")"):
        t = t[1:-1]
    parts = re.findall(r"([+-]?)([^+-]+)", t)
    assert "".join(s + a for s, a in parts) == t
    return scale * sum((-1 if s == "-" else 1) * atom(a) for s, a in parts)


def inputs(root):
    for name in ("catalogue", "degree_two"):
        yield from json.loads((root/"programs"/(name+".json")).read_text("utf-8"))
    tex = (root/"paper/BBP_Dimension_92.tex").read_text("utf-8")
    for sid, body in re.findall(r"(?m)^\\hypertarget\{type-(L\d+)\}.*?&(.*)$", tex):
        length, base, lam, h, vec = [x.strip().rstrip("\\").strip("$") for x in body.split("&")]
        values = [int(c) for c in vec.strip("()").split(",")]
        assert len(values) == int(length)
        yield dict(id=sid, base=base, length=len(values), lambda_tex=lam, h=h,
                   terms=[(j, c) for j, c in enumerate(values, 1) if c])


def evaluate(row):
    N, ts = row["length"], row["terms"]
    assert len(set(j for j, c in ts)) == len(ts)
    assert all(1 <= j <= N and isinstance(c, int) and c for j, c in ts)
    degree = 2 if row["id"].startswith("D") else 1
    q, h = 1 / Q(row["base"]), Q(row["h"])
    assert abs(q) < 1
    bound = abs(h) * sum(abs(c) for j, c in ts) / (1 - abs(q))
    m = 0
    while bound >= Q(1, 10**105):
        bound *= abs(q)
        m += 1
    s = D(0)
    for n in reversed(range(m)):
        s = decimal(q) * s + sum(D(c) / (N*n+j)**degree for j, c in ts)
    err = abs(s * decimal(h) - PI**degree * target(row["lambda_tex"]))
    if err >= D("1e-90"):
        raise ArithmeticError((row["id"], err))
    return row["id"], degree, N, len(ts), m, f"{decimal(bound):.6E}", f"{err:.6E}"


def main(root):
    rows = [evaluate(row) for row in inputs(root)]
    assert [r[0] for r in rows] == [f"{p}{i}" for p, n in
            [("R",104), ("D",10), ("L",6)] for i in range(1,n+1)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["ID", "Degree", "Length", "Nonzero", "Blocks",
                     "Geometric tail estimate", "Absolute decimal residual"])
    writer.writerows(rows)


if __name__ == "__main__":
    main(ROOT)
