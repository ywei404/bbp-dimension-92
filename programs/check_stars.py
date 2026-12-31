"""Exact checks for the twelve starred rows in Sections 4.3, 9.3 and 13.5.

This checks the formal calculations in the catalogue. The proof that the
first 92 values are independent uses the mathematical argument in Section 10.
The seventh-root evaluations and cancellation of the cosecant terms are also
tested by check_star840.py.
"""
from paper_input import PAPER
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
root = Path(__file__).resolve().parent
data = json.loads((root/"catalogue.json").read_text(encoding="utf8"))
tex = (root/PAPER).read_text(encoding="utf8")
tex = re.sub(r"\\hyperlink\{val-(R\d+)\}\{\1\}", r"\1", tex)
rows = {int(r["id"][1:]):r for r in data}
assert list(rows) == list(range(1,105))
assert [j for j in rows if rows[j]["group"] == 23] == list(range(93,105))

def vector(i, length=None, base=None):
    r = rows[i]
    N, B, h = r["length"], Q(r["base"]), Q(r["h"])
    if length is None:
        length, base = N, B
    k, rem = divmod(length, N)
    assert rem == 0 and B**k == base
    terms = dict(r["terms"])
    return [h*terms.get(j,0)/B**t for t in range(k) for j in range(1,N+1)]

def combine(a, b, sign=1):
    assert len(a) == len(b)
    return [x+sign*y for x,y in zip(a,b)]

# The order of the four columns fixes the signs in both rows.
sec = tex.split(r"\label{mid:companions}",1)[1].split(r"\end{tabular}",1)[0]
for N,B,a,b,c,d in [(24,-64,18,17,93,94),(40,-1024,96,98,97,95)]:
    cells = [f"$({N},{B})$"]+[f"R{j}" for j in (a,b,c,d)]
    assert " & ".join(cells)+r"\\" in sec
    x,y,u,v = (vector(i,N,B) for i in (a,b,c,d))
    assert combine(x,y)==u and combine(x,y,-1)==v

def common(i):
    return vector(i,120,-(2**30))

def diff(i,j):
    return combine(common(i),common(j),-1)

zc,zs = diff(96,18),diff(98,17)
assert [common(j)[0] for j in (96,18)] == [4,2]
assert diff(97,93) == combine(zc,zs)
assert diff(95,94) == combine(zc,zs,-1)
assert (zc[0],zc[2],zs[0],zs[2]) == (2,-5,-2,3)
assert zc[0]*zs[2] - zc[2]*zs[0] == -4
print("Two independent kernel vectors at (120,-2^30), determinant -4.")

for a,sign in enumerate([1,-1,-1,-1,-1,1],1):
    x,y,t = (vector(i,840,2**60) for i in (42+2*a,58+a,98+a))
    assert combine(x,y,sign) == [2*v for v in t]
assert [vector(99)[j-1] for j in (2,9,16)] == [7,Q(35,2),70]

# All twelve signed bases have absolute value a power of 2.
# A dilation m>1 would divide every offset. With m=1, an exact proper
# regrouping from (N/k,D) requires D^k=B and A[j+N/k]=A[j]/D.
witness = [Q(3,2),Q(3,2),-Q(5,4),Q(5,8),Q(5,4),Q(5,4)]
count = 0
for i in range(93,105):
    A = vector(i)
    N, B = len(A), int(rows[i]["base"])
    assert gcd(N,*(j for j,x in enumerate(A,1) if x)) == 1
    e = abs(B).bit_length()-1
    assert 2**e == abs(B)
    candidates = []
    for k in range(2,N+1):
        if e%k or N%k:
            continue
        L = N//k
        for D in (2**(e//k),-2**(e//k)):
            if D**k != B:
                continue
            candidates.append((L,D))
            assert any(A[j] != D*A[j+L] for j in range(N-L))
    if i<=98:
        assert candidates == [(8,-4)]
        j = [1,1,5,7,5,5][i-93]-1
        assert A[j+8]+A[j]/4 == witness[i-93]
    count += len(candidates)
print("Four within-length identities, two cross-length differences and six lifted half-sums verified.")
print("Formal irreducibility verified for all twelve stars. Tested",count,"signed regroupings after the gcd test.")