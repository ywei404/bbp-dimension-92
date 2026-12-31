"""Recheck the v13r3 review using expanded sources and standard Python."""
import contextlib
import csv
import io
import re
import runpy
import sys
from pathlib import Path
from math import gcd
from collections import Counter

import check_rows
import check_kernel_table
from check_kernel_table import local_rows, check_table, F
import numeric

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'lean'))
import minors
if not __debug__:
    raise SystemExit("Use Python without -O. These checks require assertions.")


def read(p):
    return p.read_text(encoding="utf-8-sig")


def ledger(p):
    return list(csv.DictReader(io.StringIO(read(p))))


def references(tex, src):
    text = re.sub(r"(?m)(?<!\\)%.*$", "", tex)
    for name, start, end in [
        ("labels",r"\\label\{([^}]+)\}",r"\\(?:eqref|ref)\{([^}]+)\}"),
        ("anchors",r"\\hypertarget\{([^}]+)\}",r"\\hyperlink\{([^}]+)\}"),
        ("citations",r"\\bibitem\{([^}]+)\}",r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}")]:
        defs = re.findall(start, text)
        uses = [s.strip() for x in re.findall(end, text) for s in x.split(",")]
        assert len(defs) == len(set(defs)) and not (set(uses)-set(defs))
        print(f"PASS  {len(defs)} unique {name} and {len(uses)} uses")
    envs = list(re.finditer(r"\\begin\{(theorem|lemma|proposition)\}.*?\\end\{\1\}", tex, re.S))
    claims = ledger(HERE / 'statements.csv')
    assert len(envs) == len(claims) == 38
    assert Counter(m[1] for m in envs) == dict(lemma=16, theorem=15, proposition=7)
    base = ledger(HERE.parent / 'coverage.csv')
    assert Counter(row['Scope'] for row in claims) == {'Matched':34, 'External premise':4}
    assert {int(row['Number']) for row in claims if row['Scope'] == 'External premise'} == {35,36,37,38}
    assert Counter(row['Current review'] for row in base) == {
        'Direct':16, 'Combined':12, 'Bridged':6, 'Conditional':4}
    assert {int(r['Number']) for r in base if r['Current review']=='Bridged'} == {10,13,14,16,30,31}
    modules = {}
    used = set()
    for i, (m, row, original) in enumerate(zip(envs, claims, base, strict=True), 1):
        assert row['Number'] == str(i) == original['Number']
        assert row['Type'] == m[1] == original['Type']
        assert int(row['TeX start']) == tex.count('\n', 0, m.start()) + 1
        assert int(row['TeX end']) == tex.count('\n', 0, m.end()) + 1
        assert row['Title'] == original['Title'] and row['Section'] == original['Section']
        assert row['Expanded Lean references'].startswith(original['Original Lean references'])
        locators = row['Expanded Lean references'].split(' | ')
        assert len(locators) == len(set(locators)), i
        assert (original['Current review']=='Conditional') == (row['Scope']=='External premise')
        for item in locators:
            file, number, decl = re.fullmatch(r'(\w+\.lean):(\d+) (\S+)',item).groups()
            if file not in modules:
                modules[file] = read(src/file).splitlines()
            assert decl in modules[file][int(number)-1], item
            used.add(item)
        if original["Supplement"]:
            body = "\n".join(read(HERE.parent / file) for file in original["Supplement"].split(" | "))
            assert row['Supplement'] == original['Supplement']
            assert row['Declarations'].startswith(original['New declarations'])
            for name in original['New declarations'].split(', '):
                short = re.escape(name.split('.')[-1].rstrip('*'))
                suffix = r'\w*' if name.endswith('*') else ''
                found = re.findall(r'(?m)^theorem ' + short + suffix + r'\b', body)
                assert len(found) == (24 if name.endswith('*') else 1), name
    print(f"PASS  38 numbered statements and {len(used)} expanded locators in {len(modules)} modules")

    extra = ledger(HERE/'other-results.csv')
    assert len(extra)==5
    for row in extra:
        for item in row['Expanded sources'].split(' | '):
            file, number, decl = re.fullmatch(r'(\w+\.lean):(\d+) (\S+)', item).groups()
            if file not in modules:
                modules[file] = read(src/file).splitlines()
            assert decl in modules[file][int(number)-1], item
            used.add(item)
    print(f"PASS  Five related topics, bringing the total to {len(used)} locators in {len(modules)} modules")


def series(tex, src):
    actual = check_rows.audit(ROOT, src)
    saved = ledger(HERE / 'series.csv')
    assert len(saved) == len(actual) == 120
    for entry, row, values in zip(saved, actual, numeric.inputs(ROOT), strict=True):
        for k, v in zip(check_rows.fields, row, strict=True):
            assert entry[k] == str(v), (entry['Row'], k, v)
        tag, degree, length, nz, blocks, tail, residual = numeric.evaluate(values)
        assert (tag, length, nz) == (row[0], row[4], row[7])
        assert degree == (2 if tag.startswith('D') else 1)
        assert str(blocks) == entry['Blocks'] and tail == entry['Geometric tail estimate']
        assert residual == entry['Absolute decimal residual'], tag
    print('PASS  120 rows, 46,633 coefficient positions, mixed blocks, 6 pairs and 34 signed triples')
    print('PASS  120 decimal residuals below 1e-90 at 160-digit working precision')


def local_check(tex, src):
    results = check_table(tex, src)
    assert len(results) == 12
    proof = (HERE.parent / 'LocalTable.lean').read_text('utf8')
    factors = dict(re.findall(r'^def (o\d+_\d+) : Orbit := ⟨\[([^]]*)\],', proof, re.M))
    vectors = dict(re.findall(r'^def (row\d+_\d+) : LocalRow := \[(.*)\]$', proof, re.M))
    values = [s for s in proof.splitlines() if s.startswith('theorem value_row')]
    assert (len(factors), len(vectors), len(values)) == (14, 12, 24)
    ix = 0
    for c, N, polys, groups, names in local_rows(tex):
        prefix = str(c).replace('/', '') + '_'
        for j, poly in enumerate(polys, 1):
            name = 'o' + prefix + str(j)
            assert [F(1)] + list(map(F, factors.pop(name).split(','))) == poly, name
        for i, group in enumerate(groups, 1):
            name = 'row' + prefix + str(i)
            actual = vectors.pop(name)
            triples = re.findall(r'\((o\d+_\d+),(-?\d+),([-\d/]+)\)', actual)
            assert ', '.join('(' + ','.join(v) + ')' for v in triples) == actual
            expected = [('o'+prefix+str(k), e, F(a)) for k, part in
                        enumerate(group, 1) for e, a in part.items()]
            assert sorted((o, int(k), F(a)) for o, k, a in triples) == sorted(expected), name
            c0, i0, N0, _, _, pi2, G, J, status = results[ix]
            assert (c0,i0,N0) == (str(c),i,N)
            ix += 1
            for parity, sign, coeff in [('even','1',[(pi2,'π^2')]),
                                        ('odd','(-1)',[(G,'G'),(J,'J')])]:
                rhs = ' + '.join(f'({a}) * {symbol}' for a, symbol in coeff if F(a)) or '0'
                target = f'theorem value_{name}_{parity} : localValue ({c}) {name} {sign} = (({rhs} : ℝ):ℂ) :='
                assert target in values, target
                values.remove(target)
    assert not factors and not vectors and not values
    print("PASS  14 orbit polynomials, 12 local vectors and 24 exact projection values")
    return results


def exclusions(src):
    with contextlib.redirect_stdout(io.StringIO()):
        calc = runpy.run_path(str(ROOT/'programs/univ_bound.py'))
    xs, ys = calc['xs'], calc['ys']
    assert (len(xs), len(ys)) == (249, 237)
    paper = set(xs + ys)
    body = read(src/'SharpBasis.lean').split('def catalogue : List Cert')[0]
    records = re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),\d+,0x', body)
    lean = {tuple(map(int, item)) for item in records}
    assert len(lean) == len(records) == 483 and len(paper) == 486
    assert lean <= paper
    assert paper-lean == {(5,1,5,3,2), (7,5,140,3,2), (676,675,12,181,6)}
    assert 15*2*6 < 181
    print("PASS  486 cases, 483 common certificates, two analytic cases, one sharper endpoint bound")


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0


def explicit_rows(U, V, h, E, q, labels):
    """Compare the manuscript coefficient identity and every selected positive row."""
    N = 2*h*E
    g = minors.Grid(U,V,h,E,q,())
    z, table = minors.slots(g)
    c = U * pow(V,-1,q) % q
    assert z == pow(c,-E,q)
    c2 = U * pow(V,-1,q*q) % (q*q)
    C = ((pow(c2,q-1,q*q)-1)//q) * pow(2*h,-1,q) % q

    def coeff(j):
        return table[j%q] if j else z*table[N%q] % q

    # Reduce (1-X^q)d = -sum X^j/j + C X^q modulo X^N-z.
    # For q < j < N the two coefficients on the left cancel by q-periodicity.
    rhs = [0]*min(N,q+1)
    for k in range(1,q+1):
        a,j = divmod(k,N)
        rhs[j] += (C if k == q else -pow(k,-1,q))*pow(z,a,q)
    for j,y in enumerate(rhs):
        a,k = divmod(j-q,N)
        assert (coeff(j)-pow(z,-a,q)*coeff(k)-y)%q == 0, (U,V,h,E,j)

    selected = {t for t in labels if t > 0}
    assert len(selected) == sum(t > 0 for t in labels)
    powers = [pow(c,e,q) for e in range(q-1)]
    delta = {(2,1):8,(3,1):12,(3,2):24,(4,3):12}[U,V]
    for u,row in minors.rows(g,z,table):
        if u not in selected:
            continue
        selected.remove(u)
        chi = jacobi(delta,u)
        assert len(row) == 2*E
        for k,y in enumerate(row):
            a,j = divmod(u*(1+h*k),N)
            exp = ((1-u)//2)*k + E*a
            assert (coeff(j)*powers[exp%(q-1)]*(chi if k%2 else 1))%q == y, (U,V,h,u,k)
        if not selected:
            break
    assert not selected
    return 2*E*sum(t > 0 for t in labels)


def certificates(src):
    sharp = read(src / 'SharpBasis.lean')
    original = {}
    for key, size in [('21',159), ('31',35), ('32',55), ('43',43)]:
        u, v = map(int, key)
        table = sharp.split('def rows'+key+' : List Row := [')[1].split(']')[0]
        data = re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩', table)
        assert len(data) == size
        for row in data:
            h, E, D, q, rank, zeros = map(int, row)
            original[u,v,h] = E,D,q,rank
    assert len(original) == 292
    assert {k for k, v in original.items() if v[2]!=1009} == {(3,2,181)}
    digits = r'(\d+),\s*'
    pattern = re.compile(r'⟨\s*' + 7*digits + r'\[([0-9,\s\-]+)\]\s*,\s*\[')
    cases = []
    entries = 0
    matched = set()
    for p in sorted(src.glob('*.lean')):
        for *params, labels in pattern.findall(read(p)):
            U,V,h,E,q,D,rnk = map(int,params)
            if (U,V) not in {(2,1),(3,1),(3,2),(4,3)}:
                continue
            assert q in {1009,1013}
            L = list(map(int,labels.split(',')))
            assert len(L)==rnk
            delta = {(2,1):8,(3,1):12,(3,2):24,(4,3):12}[U,V]
            N = 2*h*E
            assert N%delta == 0 and gcd(q,N*U*V*(U**E-V**E))==1
            assert (q==1013) == ((U**E-V**E)%1009==0)
            for u in L:
                if u > 0:
                    assert gcd(u,24*N) == 1
                    sg = 1 if u%delta in {8:[1,7],12:[1,11],24:[1,5,19,23]}[delta] else -1
                    assert sg==jacobi(delta,u)
                elif u==0:
                    assert h==1
                else:
                    assert u==-1 and (U,V,h)==(2,1,1)
            entries += explicit_rows(U,V,h,E,q,L)
            key = U,V,h
            if original.get(key)==(E,D,q,rnk):
                matched.add(key)
            cases.append((U,V,h,E,q,D,rnk,sum(u>0 for u in L)))
    assert entries == 11768604, entries
    print("PASS  11,768,604 positive-row entries and all reduced polynomial identities")
    assert len(cases)==526 and sum(x[7] for x in cases)==13527
    assert len({c[:3] for c in cases})==525
    assert {x[:3] for x in cases if x[4]==1013} == {
        (2,1,9367), (2,1,13889), (2,1,18241), (3,2,181), (3,2,1991)}
    assert matched==set(original), sorted(set(original)-matched)[:8]
    print("PASS  292 paper grids, 525 distinct Lean keys, 526 certificates, 13,527 compatible signs")


if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python -B audit.py [EXPANDED]')
    src = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ROOT/'lean/build'
    paper = read(ROOT / 'paper/BBP_Dimension_92.tex')
    references(paper, src)
    series(paper, src)
    local_check(paper, src)
    certificates(src)
    exclusions(src)
    print('PASS  Data checks complete. Review judgments and Lean runs are separate.')
