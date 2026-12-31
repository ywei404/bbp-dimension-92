"""Verify the six length-840 companion series from the seventh-root parents.

Use Python 3.9 or later. No third-party packages are needed. The parent
evaluations are derived in the paper and the six products in check_late.py.
This script reads the printed pairings, checks the exact target cancellation,
and tests all proper single lifts, including negative signed roots.
"""
from paper_input import PAPER
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

root = Path(__file__).resolve().parent
data = {r["id"]:r for r in json.loads((root/'catalogue.json').read_text(encoding='utf8'))}
tex = (root/PAPER).read_text(encoding='utf8')
# Canonical plain labels for the table parser. A mismatched hyperlink
# remains visible to the parser and fails the expected table shape.
tex = re.sub(r'\\hyperlink\{val-(R\d+)\}\{\1\}', r'\1', tex)
table = tex.split(r'\label{late:starvector}',1)[1].split(r'\label{late:star840}',1)[0]
pairs = re.findall(
    r'^([1-6]) & ([1-6]) & (R\d+) & \$([+-]1)\$ & (R\d+) & (R\d+) & \$7/2\^\{(\d+)\}\$\\\\',
    table, re.M)
assert len(pairs)==6 and [int(line[0]) for line in pairs]==list(range(1,7))
assert len({line[i] for line in pairs for i in [2,4]}) == 12
assert {r["id"] for r in data.values() if r["group"]==23} == (
    {"R93","R94","R95","R96","R97","R98"} | {line[5] for line in pairs})


def degree_one_parent(row):
    """Determine a lifted coefficient independently by division with remainder."""
    d = dict(row["terms"])
    def entry(j):
        t,i = divmod(j-1,row["length"])
        return Q(row["h"])*d.get(i+1,0)/Q(row["base"])**t
    return entry


def check_single_lifts(A):
    """Test the defining array at all factorizations N=k*m*L and D^k=B."""
    tests = 0
    for k in range(1,61):
        if 60%k or 840%k:
            continue
        b = 2**(60//k)
        for m in range(1,840//k+1):
            if 840%(m*k) or m*k==1:
                continue
            ell = 840//(m*k)
            for D in ([b,-b] if k%2==0 else [b]):
                assert D**k == 2**60
                tests += 1
                if any(j%m and A[j] for j in range(1,841)):
                    continue
                # Any parent is forced by the first group of ell entries.
                parent = [A[m*i]/m for i in range(1,ell+1)]
                assert any(A[m*(t*ell+i)]*D**t != m*x
                           for t in range(k) for i,x in enumerate(parent,1)),(m,k,D)
    return tests


for a,r,p,sign,q,out,e in pairs:
    a,r,sign,e = map(int,(a,r,sign,e))
    P,Qrow,T = data[p],data[q],data[out]
    assert r == 2*a%7 and out == 'R'+str(98+a)
    assert (P["length"],int(P["base"])) == (168,2**12)
    assert (Qrow["length"],int(Qrow["base"])) == (280,2**20)
    assert (T["length"],int(T["base"]),T["group"]) == (840,2**60,23)
    # Read the literal targets of both parents. Their cosecant coefficients
    # must add to zero after applying the sign shown in the paper.
    power = '2^{'+str(a)+'/7}'
    c = min(a,7-a)
    cj = r'\csc(' + ('' if c==1 else str(c)) + r'\pi/7)'
    assert Qrow['lambda_tex'] == power+cj
    assert P['lambda_tex'] == power+r'(2\sqrt{7}'+('-' if sign==1 else '+')+cj+')'
    assert T['lambda_tex'] == power+r'\sqrt{7}'
    assert Q(T["h"])==Q(7,2**e)
    assert gcd(*(v for _,v in T["terms"]))==1
    assert [j for j,v in T["terms"] if v] == list(range(r,841,7))
    A = {j:Q(T["h"])*dict(T["terms"]).get(j,0) for j in range(1,841)}
    x,y = degree_one_parent(P),degree_one_parent(Qrow)
    assert all(2*A[j] == x(j)+sign*y(j) for j in A)
    def weight(j):
        return Q(2)**((j-2*a+13)//14)/7
    support = range(r,841,7)
    assert {weight(j)*abs(x(j))/2 for j in support} == {0,6,8,12,16,20}
    assert {weight(j)*abs(y(j))/2 for j in support} == {1,2,3,4}
    assert gcd(*(j for j in support))==1
    js = [(120*r+t-1)%840+1 for t in (0,420,280,168)]
    assert [weight(j)*abs(A[j]) for j in js] == [21,13,15,16]
    if a==1:
        assert [A[j] for j in (2,9,16)] == [7,Q(35,2),70]
        assert [(weight(j)*x(j)/2,weight(j)*y(j)/2) for j in js[:2]] == [(-20,-1),(-16,3)]
    count = check_single_lifts(A)
    print(out, 'a =',a,'r =',r,'h = 7/2^'+str(e), 'proper lift candidates excluded:',count)
print("PASS: six exact target cancellations, 5040 entries, 720 supported offsets and all single-lift tests.")
