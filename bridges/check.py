"""Build and audit the supplementary BBP proofs. Python 3.10 or newer."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
PROJECT = LEAN / "project"
PARTS = ["LocalChain", "GridEstimate", "Frobenius", "LocalTable",
         "LogIntegrals", "PeriodLinks", "OrbitWitnesses", "CharacterLift", "PaperBridges"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PY = [sys.executable, "-B", "-X", "utf8"]


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def text(path):
    return path.read_text(encoding="utf-8")


def read_json(path):
    return json.loads(text(path))


def statements(name):
    source = text(HERE / (name + ".lean"))
    require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b", source), name)
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(len(set(names)) == len(names), "Duplicate report in " + name)
    public = re.findall(r"^theorem (\S+)", source, re.M)
    require(sorted(public) == sorted(s.split(".")[-1] for s in names),
            "Public theorem and report lists differ in " + name)
    return names


def audit_log(name, path):
    raw = text(path)
    require(not re.search(r"error[:(]|sorryAx|Lean\.ofReduce|warning:", raw), path)
    names = []
    for line in raw.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                             r"does not depend on any axioms)", line)
        require(match, "Unexpected output in " + str(path) + "\n" + line)
        deps = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
        require(deps <= ALLOWED, f"Unexpected dependency in {match[1]} {deps-ALLOWED}")
        names.append(match[1])
    require(sorted(names) == sorted(statements(name)), f"Report mismatch for {name}")
    return len(names)


def receipt(folder):
    data = read_json(folder / "verification.json")
    historical = data["baseline_manifest"] != digest(PROJECT / "SHA256.json")
    if historical:
        edition = read_json(PROJECT / "audit/edition.json")
        hashes = read_json(HERE.parent / "provenance/artifacts.json")["files"]
        for key in ("lean/project/SHA256.json", "lean/project/audit/edition.json"):
            require(digest(HERE.parent / key) == hashes[key], "Changed manifest " + key)
        require(data["baseline_manifest"] == edition["manifest"], "Unknown baseline")
    require(data["order"] == PARTS and data["status"] == "PASS", "Invalid build receipt")
    require("version 4.37.1" in data["lean"], "Unexpected Lean version")
    count = 0
    for name in PARTS:
        row = data["modules"][name]
        log = folder / (name + ".txt")
        file = name + ".lean"
        current = digest(HERE / file)
        if historical:
            require(hashes["bridges/" + file] == current, "Changed source " + name)
            expected = edition["bridges"].get(file, current)
        else:
            expected = current
        require(row["source"] == expected, "Source receipt mismatch " + name)
        require(row["log"] == digest(log) and row["exit"] == 0, "Bad log " + name)
        n = audit_log(name, log)
        require(n == row["checks"], "Changed check count " + name)
        count += n
    require(count == data["reports"], "Wrong total")
    print(f"PASS  {len(PARTS)-1} modules, combined import and {count} axiom reports.", flush=True)


def build(args, src, logdir):
    modules = read_json(PROJECT / "modules.json")
    hashes = read_json(PROJECT / "SHA256.json")
    require(len(modules) == 272 and modules[-1]["module"] == "I180All", "Unexpected baseline")
    for row in modules:
        fn = row["module"] + ".lean"
        require(digest(src / fn) == hashes[fn], "Wrong baseline source " + fn)
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=src).strip()
    require("version 4.37.1" in version, version)
    print(version, flush=True)
    data = dict(lean=version, threads=args.threads, baseline_manifest=digest(PROJECT / "SHA256.json"),
                baseline_sources=len(modules), baseline_objects="reused" if args.objects else "fresh",
                order=PARTS, modules={}, reports=0)
    with tempfile.TemporaryDirectory(prefix="bbp-links-") as temp:
        tmp = Path(temp).resolve()
        objects = args.objects or tmp
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = str(args.threads)
        deps = [str((Path.cwd() / part).resolve()) for part in
                env.get("LEAN_PATH", "").split(os.pathsep) if part]
        env["LEAN_PATH"] = os.pathsep.join([str(tmp), str(objects), *deps])
        (tmp / "lean-toolchain").write_bytes((src / "lean-toolchain").read_bytes())
        def compile_one(name, directory, path):
            start = time.monotonic()
            with path.open("wb") as stream:
                result = subprocess.run(
                    ["lean", f"-j{args.threads}", "-o", str(tmp / (name+".olean")), name+".lean"],
                    cwd=directory, env=env, stdout=stream, stderr=subprocess.STDOUT)
            require(result.returncode == 0, f"{name} failed. See {path}\n{text(path)[-2000:]}")
            require((tmp / (name+".olean")).is_file(), "Missing compiled module " + name)
            return round(time.monotonic() - start, 2)
        if args.objects:
            for row in modules:
                require((objects / (row["module"] + ".olean")).is_file(),
                        "Missing cached module " + row["module"])
            print("Checked 272 source digests. Reusing the supplied object cache.", flush=True)
        else:
            for i, row in enumerate(modules, 1):
                name = row["module"]
                print(f"[{i}/272] {name}", flush=True)
                compile_one(name, src, logdir / (name+".txt"))
        for i, name in enumerate(PARTS, 1):
            print(f"[{i}/{len(PARTS)}] {name}", flush=True)
            path = logdir / (name+".txt")
            source = HERE / (name+".lean")
            fingerprint = digest(source)
            (tmp / source.name).write_bytes(source.read_bytes())
            elapsed = compile_one(name, tmp, path)
            require(fingerprint == digest(tmp/source.name), "Changed during build " + name)
            n = audit_log(name, path)
            data["modules"][name] = dict(source=fingerprint, log=digest(path),
                                          checks=n, seconds=elapsed, exit=0)
            data["reports"] += n
            print(f"PASS  {name}  {n} reports  {elapsed} s", flush=True)
    data["status"] = "PASS"
    (logdir / "verification.json").write_bytes((json.dumps(data, indent=2)+"\n").encode())
    receipt(logdir)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--records", action="store_true", help="Check existing evidence without Lean")
    ap.add_argument("--logs", type=Path, help="A new log directory, or existing records with --records")
    ap.add_argument("--objects", type=Path, help="Trusted 272-module cache in an active Lean environment")
    ap.add_argument("--source", type=Path, help="Corresponding expanded sources for the cache")
    ap.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.records:
        receipt(args.logs or HERE / "evidence")
        return
    require(args.threads > 0, "The thread count must be positive")
    require(bool(args.objects) == bool(args.source), "Use --objects and --source together")
    src = (args.source or LEAN / "build").resolve()
    if args.objects:
        args.objects = args.objects.resolve()
    if not args.objects and not args.inside_lake:
        subprocess.run([*PY, "compact.py"], cwd=LEAN, check=True)
        subprocess.run(["lake", "exe", "cache", "get"], cwd=src, check=True)
        cmd = ["lake", "env", *PY, str(Path(__file__).resolve()), "--inside-lake",
               "--threads", str(args.threads)]
        if args.logs:
            cmd.extend(["--logs", str(args.logs.resolve())])
        subprocess.run(cmd, cwd=src, check=True)
        return
    if args.logs:
        folder = args.logs.resolve()
        folder.mkdir(parents=True, exist_ok=False)
    else:
        folder = Path(tempfile.mkdtemp(prefix="bbp-bridge-logs-"))
    print("Logs in", folder, flush=True)
    build(args, src, folder)


if __name__ == "__main__":
    main()
