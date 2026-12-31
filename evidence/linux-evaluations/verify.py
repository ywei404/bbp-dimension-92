"""Check the Linux launcher records against archived Windows receipts."""
from pathlib import Path
import json
import hashlib
import zipfile
import re
from datetime import datetime

HERE = Path(__file__).resolve().parent
WIN = HERE.parent / 'windows-evaluations'
COMMIT = '90cfba2bba00a3b9c080a103e45328807777a972'
TREE = '494870dcb35626249479ff90a44f404038502bfd'
FINAL = 'PASS  282 clean Lean modules, 3007 axiom reports and four kernel replays.'


def digest(b):
    return hashlib.sha256(b).hexdigest()


def check(test, label):
    if not test:
        raise SystemExit('FAIL  ' + label)


def main():
    for folder in (HERE, WIN):
        for line in (folder / 'SHA256SUMS.txt').read_text(encoding='ascii').splitlines():
            expected, name = line.split('  ', 1)
            check(Path(name).name == name and digest((folder / name).read_bytes()) == expected, name)
    s = json.loads((HERE / 'summary.json').read_bytes())
    t = (HERE / 'build.log').read_text(encoding='utf-8')
    w = json.loads((WIN / 'summary.json').read_bytes())
    rows = json.loads((WIN / 'modules.json').read_bytes())
    check(s['requested_commit'] == s['commit'] == COMMIT and s['tree'] == TREE, 'revision')
    check(f'Verified {COMMIT} / tree {TREE}' in t, 'checkout')
    check(s['system'].startswith('Linux-') and 'x86_64-unknown-linux-gnu' in s['lean'], 'platform')
    check(s['threads'] == w['threads'] == 4 and s['lean'] in t, 'threads and toolchain')
    check('version 4.37.1,' in s['lean'] and s['lean'].split('commit ')[1] == w['toolchain'].split('commit ')[1], 'Lean version')
    check(s['result'] == w['status'] == 'PASS' and s['exit_code'] == 0, 'exit status')
    check(s['last_started'] == s['confirmed'] == w['modules'] == len(rows) == 282, 'module count')
    check(int((datetime.fromisoformat(s['end']) - datetime.fromisoformat(s['start'])).total_seconds()) == s['seconds'] == 9226, 'time')
    check(t.splitlines()[-3:-1] == [FINAL, f"Result: PASS  |  {s['seconds']} s"], 'final result')
    check(t.count(FINAL) == 1 and 'reproduce.py --full --threads 4' in t, 'full verification')
    check('All selected checks passed.' in t and len(re.findall(r'^Running ', t, re.M)) == 21, 'computations')
    check('PASS  Windows source and transcript hashes for 282 modules and four kernel replays.' in t, 'sources')
    starts = re.findall(r'^\[(\d+)/282\] (\w+)$', t, re.M)
    check(starts == [(str(i), r['module']) for i, r in enumerate(rows, 1)], 'module sequence')
    check(len({r['module'] for r in rows}) == len(rows), 'duplicate module')
    check(sum(r['checks'] for r in rows[:272]) == 2894 and sum(r['checks'] for r in rows[272:]) == 113, 'reports')
    check(w['axiomReports'] == 3007 and 'PASS recovered 113 theorems' in t, 'supplement')
    for r in rows[272:]:
        check(f"PASS  {r['module']} with {r['checks']} reports" in t, r['module'])
    counts = re.findall(r'^Kernel replay passed for (\d+) modules and (\d+) constant entries\.$', t, re.M)
    check(counts == [('55','2607'),('37','1257'),('15','190'),('10','530')], 'kernel reports')
    check(not re.search(r'^(?:FAILED|FAIL |error:|panic|Traceback)|\buses sorry\b', t, re.I|re.M), 'failure marker')
    with zipfile.ZipFile(WIN / 'Windows-Evaluations.zip') as z:
        check(z.testzip() is None and len(w['kernelReplays']) == 4, 'Windows archive')
        for r in rows:
            b = z.read('logs/' + r['module'] + '.log')
            check(digest(b) == r['log'] and r['threads'] == 4, r['module'])
            deps = re.findall(r"^'[^']+' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", b.decode(), re.M)
            check(len(deps) == r['checks'], 'axiom count for ' + r['module'])
            keys = {v.strip() for group in deps for v in group.split(',') if v.strip()}
            check(keys <= {'propext', 'Classical.choice', 'Quot.sound'}, 'axioms for ' + r['module'])
        for r in w['kernelReplays']:
            b = z.read('logs/' + r['runner'] + '.log')
            check(digest(b) == r['log'] and b.decode().replace('\r\n','\n').strip() in t, r['runner'])
    print('PASS  Linux exit 0, 21 checks, 282 ordered modules, 3007 reports and four replay transcripts matching Windows.')


if __name__ == '__main__':
    main()
