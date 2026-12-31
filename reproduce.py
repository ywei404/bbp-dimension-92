"""Regenerate the compact BBP sources, check release evidence and optionally replay Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
PROJECT = LEAN / "project"
TEX = ROOT / "paper" / "BBP_Dimension_92.tex"
EVIDENCE = ROOT / "evidence"
PROGRAMS = ROOT / "programs"
PYTHON = [sys.executable, "-B", "-X", "utf8"]


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL  {message}")


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(folder, *command):
    print(f"\n>> {folder.name} | {subprocess.list2cmdline(command)}", flush=True)
    subprocess.run(command, cwd=folder, check=True)


def release_checks():
    for key, expected in read(ROOT / "provenance/artifacts.json")["files"].items():
        path = ROOT / key
        require(path.is_file() and digest(path) == expected, f"missing or changed file {key}")
    require(TEX.read_bytes() == (PROJECT / "manuscript" / TEX.name).read_bytes(),
            "the manuscript differs from the Lean input")
    with ZipFile(PROJECT / "BBP_Public_v13.zip") as archive:
        names = [item.filename for item in archive.infolist() if not item.is_dir()]
        require(len(set(names)) == len(names) == 51, "supplement inventory")
        for name in names:
            path = PROGRAMS / name
            original = archive.read(name)
            if name in {"README.md", "lean/BBPEuler.lean"}:
                edits = read(ROOT / "provenance" / "supplement.json")[name]
                require(hashlib.sha256(original).hexdigest() == edits["original"]
                        and digest(path) == edits["current"], f"Documentation change in {name}")
            else:
                require(path.is_file() and path.read_bytes() == original,
                        f"programs/{name} differs from the cited snapshot")
    print("PASS  Release digests, manuscript and 51 supplement files, including two documented text edits.", flush=True)
    return names


def receipts():
    modules = read(PROJECT / "modules.json")
    rows = read(EVIDENCE / "receipts.json")
    run_info = read(EVIDENCE / "run.json")
    require(len(modules) == 272 and len(rows) == 275, "receipt count")
    require([item["module"] for item in modules] == run_info["order"], "replay order")
    require(all(row["returncode"] == 0 and row["threads"] == run_info["threads"] == 4
                for row in rows), "recorded exit codes or thread counts")
    for item, row in zip(modules, rows[:272], strict=True):
        name = item["module"]
        record = read(PROJECT / "records" / (name + ".json"))
        require(row["module"] == name and item["checks"] == row["checks"]
                and row["axiomsMatch"] and row["logMatches"] and row["objectMatches"]
                and all(row[key] == record[key] for key in ("source", "log", "object")),
                f"receipt for {name}")
    audits = [("ReplayFinal", "final-kernel.txt", 55), ("Replay", "kernel-report.txt", 37),
              ("Replay180", "kernel-180.txt", 15)]
    prior = read(PROJECT / "audit/edition.json")["prior"]
    for (name, log, count), row in zip(audits, rows[272:], strict=True):
        runner = f"audit/{name}.lean"
        recorded_source = prior.get(runner, digest(PROJECT / runner))
        require(row["module"] == name and row["modules"] == count and row["matched"]
                and row["reference"] == log
                and row["log"] == prior.get("audit/" + log, digest(PROJECT / "audit" / log))
                and row["source"] == recorded_source, name)
    summary = read(EVIDENCE / "compiled.json")
    require(summary["passed"] and summary["modules"] == summary["objectsMatched"]
            == summary["logsMatched"] == 272
            and summary["checks"] == sum(item["checks"] for item in modules) == 2894,
            "clean build summary")
    print("PASS  Historical digests for 272 modules and three kernel replays.", flush=True)


def windows_records():
    """Bind each current transcript to a source digest and a clean build receipt."""
    folder = EVIDENCE / "windows-evaluations"
    baseline = read(PROJECT / "modules.json")
    current = read(PROJECT / "SHA256.json")
    rows = read(folder / "modules.json")
    summary = read(folder / "summary.json")
    extra = ["LocalChain", "GridEstimate", "Frobenius", "LocalTable", "LogIntegrals",
             "PeriodLinks", "OrbitWitnesses", "CharacterLift", "PaperBridges", "CanonicalGridCheck"]
    order = [m["module"] for m in baseline] + extra
    require(summary["status"] == "PASS" and summary["threads"] == 4, "Windows result")
    require([r["module"] for r in rows] == order and len(set(order)) == summary["modules"] == 282,
            "Windows module inventory")
    require(sum(r["checks"] for r in rows) == summary["axiomReports"] == 3007, "report total")
    runners = {"ReplayFinal": "final-kernel.txt", "Replay": "kernel-report.txt",
               "Replay180": "kernel-180.txt", "ReplayReview": None}
    require([x["runner"] for x in summary["kernelReplays"]] == list(runners), "replay inventory")
    archive = folder / "Windows-Evaluations.zip"
    for line in (folder / "SHA256SUMS.txt").read_text("utf8").splitlines():
        expected, name = line.split()
        require(Path(name).name == name and digest(folder / name) == expected, name)
    with ZipFile(archive) as z:
        files = {"README.md", "build.log", "modules.json", "summary.json"}
        expected = files | {f"logs/{n}.log" for n in order + list(runners)}
        require(len(z.namelist()) == len(expected) and set(z.namelist()) == expected,
                "Windows archive inventory")
        for name in files:
            require(z.read(name) == (folder / name).read_bytes(), "Windows archive " + name)
        for i, row in enumerate(rows):
            n = row["module"]
            raw = z.read(f"logs/{n}.log")
            require(hashlib.sha256(raw).hexdigest() == row["log"] and row["threads"] == 4, n)
            if i < len(baseline):
                require(raw == (PROJECT / "records" / (n + ".log")).read_bytes(), n + " transcript")
                require(row["checks"] == baseline[i]["checks"], n + " report count")
                source = current[n + ".lean"]
            else:
                sub = "review" if n == "CanonicalGridCheck" else ""
                source = digest(ROOT / "bridges" / sub / (n + ".lean"))
            require(row["source"] == source, n + " source digest")
        for replay in summary["kernelReplays"]:
            n = replay["runner"]
            ref = runners[n]
            raw = z.read(f"logs/{n}.log")
            require(hashlib.sha256(raw).hexdigest() == replay["log"], n + " transcript digest")
            if ref:
                source = PROJECT / "audit" / (n + ".lean")
                require(raw == (PROJECT / "audit" / ref).read_bytes(), n + " transcript")
            else:
                source = ROOT / "bridges" / "review" / (n + ".lean")
                require(b"PASS recovered 113 theorems" in raw, n)
            require(digest(source) == replay["source"], n + " replay source")
    print("PASS  Windows source and transcript hashes for 282 modules and four kernel replays.", flush=True)


def calculations(names):
    # Run the pinned supplement in a temporary workspace.
    with tempfile.TemporaryDirectory(prefix="bbp_programs_") as workspace:
        work = Path(workspace)
        with ZipFile(PROJECT / "BBP_Public_v13.zip") as archive:
            for name in names:
                file = work / name
                require(file.resolve().is_relative_to(work.resolve()), "Invalid archive path")
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(archive.read(name))
        shutil.copyfile(TEX, work / TEX.name)
        run(work, *PYTHON, "verify.py")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--records", action="store_true", help="only run the offline Python audit")
    mode.add_argument("--full", action="store_true", help="also build all proof modules in Lean")
    parser.add_argument("--threads", type=int, default=4, help="Lean threads per module (default 4)")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("unset PYTHONOPTIMIZE and run without -O")
    if sys.version_info < (3, 10):
        parser.error("Python 3.10 or newer is required")
    os.environ["PYTHONUTF8"] = "1"
    if not args.records:
        require(shutil.which("node"), "install Node.js or use --records")
    if args.full:
        require(shutil.which("lake") and shutil.which("git"), "install Elan (lake) and Git")
    names = release_checks()
    receipts()
    windows_records()
    run(LEAN, *PYTHON, "compact.py", *([] if args.full else ["--check"]))
    run(PROJECT, *PYTHON, "LogGridReproduce.py")
    if not args.records:
        calculations(names)
    if args.full:
        build = LEAN / "build"
        run(build, "lake", "exe", "cache", "get")
        run(build, "lake", "env", *PYTHON, str(ROOT / "bridges/review/proof_check.py"),
            "--source", str(build), "--threads", str(args.threads))
    else:
        print("PASS  Selected offline checks complete. Use --full to rerun Lean.")


if __name__ == "__main__":
    main()
