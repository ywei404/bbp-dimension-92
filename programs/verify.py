"""Replay the exact checks (Python and Node.js). Use --pdf to include PDF glyph and link checks."""
from pathlib import Path
import argparse, subprocess, sys, time, os

ROOT = Path(__file__).resolve().parent
checks = [['check_print.py'], ['check_origin.py'], ['check_search.py'], ['check_middle.py'],
          ['certify.py'], ['check_late.py'], ['check_star840.py'], ['check_stars.py'], ['check_bound.py'], ['audit.py', '--minors'], ['check_dimension.py'], ['check_pairs.py'], ['cubic_verify.py'], ['check_lifts.py'], ['check_seven.py'], ['check_primitivity.py'], ['check_additions.py']]
checks += [['check_degree_two.py'], ['check_catalogue_two.py'], ['odd_bounds.py'], ['h1_check.py']]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--pdf', action='store_true', help='also check the companion PDF and its TeX source')
parser.add_argument('--lean', action='store_true', help='also replay the four Lean files with a prepared toolchain')
parser.add_argument('--all', action='store_true', help='include PDF and Lean verification')
opt = parser.parse_args()
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    parser.error('Please unset PYTHONOPTIMIZE and run without -O.')
if opt.pdf or opt.all:
    for ext in ['pdf','tex']:
        if not (ROOT/('BBP_Dimension_92.'+ext)).is_file():
            parser.error('Place the companion PDF and TeX next to verify.py to check the edition.')
    checks.extend([['check_pdf.py'], ['check_links.py'], ['check_catalogue_two.py','--pdf']])
if opt.lean or opt.all:
    checks.append(['lean/replay.py','--log',str(ROOT/'lean'/('lean-check-%d.log'%time.time_ns()))])
for args in checks:
    print('Running', *args, flush=True)
    subprocess.run([sys.executable, '-B', '-X', 'utf8', *args], cwd=ROOT, check=True)
print('All selected checks passed.')
