"""Materialize an ordinary Lean project and validate the archived evidence."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / 'project'


def check_files(root, manifest):
    for name, digest in manifest.items():
        path = (root / name).resolve()
        if not path.is_relative_to(root) or not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Missing or modified file: {name}")


def verify(root):
    manifest = json.loads((PROJECT / 'SHA256.json').read_bytes())
    check_files(root, manifest)
    if (root/'SHA256.json').read_bytes() != (PROJECT/'SHA256.json').read_bytes():
        raise ValueError("The output belongs to a different revision")
    subprocess.run([sys.executable, '-B', 'verify.py'], cwd=root, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--out', type=Path, help='New output directory (default: build next to this script)')
    group.add_argument('--check', action='store_true', help='Regenerate in a temporary directory and discard it')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'COMPACT_SHA256.json').read_bytes())
    check_files(ROOT, manifest)
    print(f'Compact inputs checked ({len(manifest)} files).', flush=True)
    dest = (args.out or ROOT/'build').resolve()
    if not args.check:
        if dest.exists():
            print('Checking existing output without changing it. Use --check for a fresh rebuild.', flush=True)
            verify(dest)
            return
        if any(dest.is_relative_to(p) for p in (PROJECT, ROOT/'SharpBasis')):
            parser.error('Choose an output directory outside the source trees.')
        dest.parent.mkdir(parents=True, exist_ok=True)
    from render import render
    with tempfile.TemporaryDirectory(prefix='bbp_', dir=None if args.check else dest.parent) as tmp:
        stage = Path(tmp).resolve()/'project'
        for name in manifest:
            path = Path(name)
            if path.parts[0] == 'project' and not name.endswith('.lean.in'):
                target = stage / path.relative_to('project')
                target.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(ROOT/path, target)
        print('Regenerating 525 grids and the additional height-1429 minor...', flush=True)
        for name, raw in render(PROJECT):
            with (stage/name).open('xb') as stream:
                stream.write(raw)
        verify(stage)
        if not args.check:
            if dest.exists():
                raise FileExistsError(dest)
            stage.rename(dest)
            print(f'Lean project ready in {dest}')


if __name__ == '__main__':
    main()
