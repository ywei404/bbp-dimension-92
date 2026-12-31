"""Run the Lean 4 modules and retain the checker output. Python 3.9+."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STD = ['Arithmetic.lean', 'PrimeMinors.lean']
ANALYTIC = ['BBPAnalytic.lean','BBPEuler.lean']
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--std-only", action="store_true", help="skip mathlib")
parser.add_argument("--prepare", action="store_true", help="fetch mathlib and its cache")
parser.add_argument("--log", type=Path, default=ROOT / "lean-check.log")
args = parser.parse_args()
modules = STD if args.std_only else STD + ANALYTIC

def log(message):
    print(message, flush=True)
    with args.log.open("a", encoding="utf-8") as stream:
        stream.write(message + "\n")

def run(command):
    log("$ " + " ".join(command))
    if not shutil.which(command[0]):
        raise RuntimeError(f"{command[0]} not available on PATH")
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True,
                            encoding="utf-8", errors="replace")
    log(result.stdout.rstrip())
    if result.returncode != 0:
        raise RuntimeError("command returned " + str(result.returncode))
    if re.search(r"sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|uses 'sorry'",result.stdout):
        raise RuntimeError("unexpected proof dependency in command output")

def main():
    if args.log.exists():
        raise RuntimeError("choose a new log path with --log")
    for module in modules:
        content = (ROOT / module).read_bytes()
        text = content.decode("utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b",text):
            raise RuntimeError("unexpected proof shortcut in " + module)
        log(hashlib.sha256(content).hexdigest() + "  " + module)
    log("Source scan complete. Compiler checks follow.")
    run(["lean", "--version"])
    for module in STD:
        run(["lean", module])
    if not args.std_only:
        run(["lake", "--version"])
        if args.prepare:
            run(["lake", "update"])
            run(["lake", "exe", "cache", "get"])
        for module in ANALYTIC:
            run(["lake", "env", "lean", module])
    log("Lean accepted all selected modules.")

if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as err:
        if str(err).startswith("choose a new log"):
            sys.exit(str(err))
        log("INCOMPLETE: " + str(err))
        sys.exit(1)
