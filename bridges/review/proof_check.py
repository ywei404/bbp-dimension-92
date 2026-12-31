"""Reproduce the review with Lean 4.37.1 in the expanded Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOFS = HERE.parent
ORDER = ['LocalChain', 'GridEstimate', 'Frobenius', 'LocalTable', 'LogIntegrals',
         'PeriodLinks', 'OrbitWitnesses', 'CharacterLift', 'PaperBridges', 'CanonicalGridCheck']


def require(test, message):
    if not test:
        raise RuntimeError(message)


def read(p):
    return p.read_text(encoding='utf8')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--source', type=Path, default=PROOFS.parent/'lean/build')
    ap.add_argument('--objects', type=Path, help='Trusted matching 272-module cache')
    ap.add_argument('--threads', type=int, default=4, help='Lean threads per process')
    opt = ap.parse_args()
    if opt.threads < 1 or not __debug__:
        ap.error('Use positive thread counts and enable Python assertions.')
    src = opt.source.resolve()
    project = PROOFS.parent / 'lean/project'
    hashes = json.loads(read(project/'SHA256.json'))
    baseline = [v['module'] for v in json.loads(read(project/'modules.json'))]
    require(len(baseline)==272 and baseline[-1]=='I180All', 'Wrong baseline')
    for name in baseline:
        file = name+'.lean'
        require(hashlib.sha256((src/file).read_bytes()).hexdigest()==hashes[file], file)
    sys.path.insert(0, str(src))
    import verify
    inventory = verify.audit()
    require([row['module'] for row in inventory] == baseline, 'Expanded inventory differs')
    require(len(ORDER) == 10 and len(set(baseline + ORDER)) == 282, 'Module inventory')
    version = subprocess.check_output(['lean','--version'], cwd=src, text=True)
    require('version 4.37.1' in version, version)
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix='bbp-review-') as td:
        tmp = Path(td).resolve()
        objects = opt.objects.resolve() if opt.objects else tmp
        env = dict(os.environ, LEAN_NUM_THREADS=str(opt.threads))
        deps = [str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        if not opt.objects:
            for folder in [src, *map(Path, deps)]:
                require(not any((folder/(m+'.olean')).exists() for m in baseline + ORDER),
                        f'Existing project objects on the search path in {folder}')
        env['LEAN_PATH'] = os.pathsep.join(dict.fromkeys([str(tmp), str(objects), *deps]))
        shutil.copyfile(src/'lean-toolchain', tmp/'lean-toolchain')

        def run(cwd, *args):
            p = subprocess.run(['lean', f'-j{opt.threads}',*args], cwd=cwd, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding='utf8')
            require(p.returncode==0, p.stdout[-3500:])
            return p.stdout

        def build(folder, name):
            p = tmp/(name+'.olean')
            require(not p.exists(), 'Duplicate build of '+name)
            s = run(folder, '-o', str(p), name+'.lean')
            require(p.is_file(), name)
            return s

        if opt.objects:
            for name in baseline:
                require((objects/(name+'.olean')).is_file(), name)
            print('Checked 272 source hashes. Reusing supplied baseline objects.', flush=True)
        else:
            total = 0
            for i, item in enumerate(inventory, 1):
                name = item['module']
                print(f'[{i}/282] {name}', flush=True)
                raw = build(src, name).encode('utf8')
                source = read(src/(name+'.lean'))
                found = verify.reports(source, raw, name)
                reference = (src/'records'/(name+'.log')).read_bytes()
                expected = verify.reports(source, reference, name)
                require(sorted(found)==sorted(expected) and len(found)==item['checks'], name)
                total += len(found)
                if name in ('CatalogueAudit', 'DegreeAudit'):
                    (tmp/(name+'.log')).write_bytes(raw)
            require(total==2894, 'Baseline axiom report count')
            verify.tables.verify(src, tmp)
            for runner, stage, reference in [
                    ('ReplayFinal', 'final', 'final-kernel.txt'),
                    ('Replay', '22-23', 'kernel-report.txt'),
                    ('Replay180', 'interval180', 'kernel-180.txt')]:
                subset = [m['module'] for m in inventory if m['stage']==stage]
                report = run(src, '--run', str(src/'audit'/(runner+'.lean')), *subset)
                require(report.strip()==read(src/'audit'/reference).strip(), runner)
                print(report.strip(), flush=True)
        if opt.objects:
            for name in ['CatalogueAudit', 'DegreeAudit']:
                shutil.copyfile(src/(name+'.lean'), tmp/(name+'.lean'))
                current = run(tmp, name+'.lean')
                require(current.strip()==read(src/'records'/(name+'.log')).strip(), name)
                print('PASS  '+name+' export', flush=True)
        names = set()
        for index, name in enumerate(ORDER, 273):
            if not opt.objects:
                print(f'[{index}/282] {name}', flush=True)
            file = name+'.lean'
            origin = HERE if name=='CanonicalGridCheck' else PROOFS
            shutil.copyfile(origin/file, tmp/file)
            result = build(tmp, name)
            if origin == PROOFS:
                saved = read(PROOFS/'evidence'/(name+'.txt'))
                require(sorted(saved.splitlines())==sorted(result.splitlines()), name)
            targets = re.findall(r'^#print axioms (\S+)$', read(tmp/file), re.M)
            require(not names.intersection(targets), name)
            names.update(targets)
            outputs = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result, re.M)
            require(sorted(targets)==sorted(t for t,_ in outputs), name)
            for target, deps in outputs:
                require({a.strip() for a in deps.split(',') if a.strip()} <=
                        {'Classical.choice','propext','Quot.sound'}, target)
            print(f'PASS  {name} with {len(targets)} reports', flush=True)
        require(len(names)==113, 'Wrong theorem count')
        runner = 'ReplayReview.lean'
        shutil.copyfile(HERE/runner, tmp/runner)
        require(set(re.findall(chr(96)+r'(BBP\.[\w.]+)',read(tmp/runner)))==names, runner)
        report = run(tmp, '--run', runner, *ORDER)
        require('PASS recovered 113 theorems' in report, report)
        print(report.strip(), flush=True)
        if not opt.objects:
            require({p.stem for p in tmp.glob('*.olean')} == set(baseline + ORDER),
                    'Unexpected clean build inventory')
            print('PASS  282 clean Lean modules, 3007 axiom reports and four kernel replays.', flush=True)


if __name__ == '__main__':
    main()
