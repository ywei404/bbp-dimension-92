"""BBP v13r3. Each run uses a new checkout and the pinned release tree."""
import contextlib
import hashlib
import datetime as dt
import json
import os
from pathlib import Path
import platform
import queue
import re
import shutil
import subprocess as sp
import sys
import tempfile
import threading
import time
import traceback
import zipfile

MANIFEST = "a74f0f76d6b181b46e4037fd4f425f31c25c357dfea17fafa84a675f88b596c4"
TOOLCHAIN = "leanprover/lean4:v4.37.1"
FINAL = "PASS  282 clean Lean modules, 3007 axiom reports and four kernel replays."
WINDOWS = os.name == "nt"
ROOT = Path.home() / "BBP-Runs"


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(*args, cwd=None):
    sp.run(args, cwd=cwd, check=True)


def capture(*args, cwd=None):
    return sp.check_output(args, cwd=cwd, encoding="utf-8").strip()


def setup_tools():
    if WINDOWS:
        pf = Path(os.environ["ProgramFiles"])
        local = Path(os.environ["LOCALAPPDATA"]) / "Programs"
        for name, package, folders in (
            ("git", "Git.Git", [pf / "Git/cmd", local / "Git/cmd"]),
            ("node", "OpenJS.NodeJS.LTS", [pf / "nodejs"]),
        ):
            if not shutil.which(name):
                check(shutil.which("winget"), "Install Microsoft App Installer (WinGet).")
                run("winget", "install", "--source", "winget", "--exact", "--id", package)
                for folder in folders:
                    if folder.is_dir():
                        os.environ["PATH"] = str(folder) + os.pathsep + os.environ["PATH"]
    for name in ("git", "node", "curl"):
        check(shutil.which(name), f"{name} missing from PATH. Restart the terminal after setup.")
    check(sys.version_info >= (3, 10), "Python 3.10 or later required.")


def checkout(dest):
    """Materialize the pinned input tree in a fresh run without a remote URL."""
    base = Path(__file__).resolve().parent
    raw = (base / "inputs.json").read_bytes()
    check(hashlib.sha256(raw).hexdigest() == MANIFEST, "Unexpected input manifest.")
    files = json.loads(raw)
    bundle = base / "inputs.zip"
    dest.mkdir(parents=True, exist_ok=False)
    with contextlib.ExitStack() as stack:
        archive = None
        if bundle.is_file():
            archive = stack.enter_context(zipfile.ZipFile(bundle))
            names = archive.namelist()
            check(len(names) == len(files) and set(names) == set(files), "Unexpected bundle inventory.")
        for name, expected in files.items():
            relative = Path(name)
            check(not relative.anchor and ".." not in relative.parts, "Invalid input name.")
            target = dest / relative
            if archive is not None:
                content = archive.read(name)
            else:
                original = base.parent / relative
                check(original.is_file() and not original.is_symlink(), f"Missing input {name}")
                content = original.read_bytes()
            check(hashlib.sha256(content).hexdigest() == expected, f"Input mismatch for {name}")
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(content)
    check((dest / "lean/project/lean-toolchain").read_text().strip() == TOOLCHAIN,
          "Unexpected Lean version.")
    return len(files)


def install_elan():
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    os.environ["PATH"] = str(home / "bin") + os.pathsep + os.environ["PATH"]
    if not shutil.which("elan"):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            curl = ["curl", "-fLsS", "--retry", "3", "--proto", "=https", "--proto-redir", "=https"]
            if WINDOWS:
                url = "https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-pc-windows-msvc.zip"
                run(*curl, url, "-o", "elan.zip", cwd=folder)
                with zipfile.ZipFile(folder / "elan.zip") as z:
                    exe = folder / "elan-init.exe"
                    exe.write_bytes(z.read("elan-init.exe"))
                command = [str(exe)]
            else:
                url = "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
                run(*curl, url, "-o", "elan-init.sh", cwd=folder)
                command = ["sh", "elan-init.sh"]
            run(*command, "-y", "--default-toolchain", "none", "--no-modify-path", cwd=folder)
    check(shutil.which("elan") and shutil.which("lake"), "Elan or Lake missing.")


class Meter:
    def __init__(self):
        self.active = 0
        self.done = 0
        self.stage = "Source checks"
        self.passed = False
        self.start = time.monotonic()
        self.last = 0.0
        self.tty = sys.stdout.isatty()
        self.width = 0

    def feed(self, line):
        m = re.match(r"^\[(\d+)/282\]\s+(\S+)", line)
        if m:
            n = int(m[1])
            check(n == self.active + 1, "Unexpected Lean module order.")
            self.active, self.done = n, n - 1
            self.stage = f"{n}: {m[2]}"
        elif line == FINAL:
            self.passed = True
        elif self.active == 282 and (line.startswith("PASS ") or "Kernel replay passed" in line):
            self.stage = "Kernel replay"
        elif not self.active:
            if "lake exe cache get" in line:
                self.stage = "Mathlib cache"
            elif "Regenerating 525" in line:
                self.stage = "525 grids"
            elif line.startswith("Running "):
                self.stage = line[8:40]
            elif "lake env" in line:
                self.stage = "Lean preflight"

    def draw(self, force=False):
        now = time.monotonic()
        if not force and now - self.last < (1 if self.tty else 60):
            return
        self.last = now
        h, sec = divmod(int(now - self.start), 3600)
        n = self.done * 20 // 282
        bar = "#" * n + "-" * (20 - n)
        msg = f"[{bar}] {self.done:3}/282 {self.done*100//282:3}% {h:02}:{sec//60:02}:{sec%60:02} {self.stage}"
        if self.tty:
            msg = msg[:max(20, shutil.get_terminal_size().columns - 1)]
            print("\r" + msg.ljust(self.width), end="", flush=True)
            self.width = len(msg)
        else:
            print(msg, flush=True)

    def clear(self):
        if self.tty:
            print("\r" + " " * self.width + "\r", end="", flush=True)
            self.width = 0


def verify(repo, log, meter, command):
    items = queue.Queue()
    proc = sp.Popen(command, cwd=repo, stdout=sp.PIPE, stderr=sp.STDOUT,
                    text=True, encoding="utf-8", errors="replace")

    def reader():
        try:
            for line in proc.stdout:
                items.put(line)
        finally:
            items.put(None)

    thread = threading.Thread(target=reader, daemon=True)
    thread.start()
    tail = []
    try:
        while True:
            try:
                raw = items.get(timeout=1)
            except queue.Empty:
                meter.draw()
                continue
            if raw is None:
                break
            log.write(raw)
            line = raw.strip()
            if not line:
                continue
            tail = (tail + [line])[-12:]
            previous = meter.stage
            meter.feed(line)
            meter.draw(previous != meter.stage)
        code = proc.wait()
        meter.clear()
        if code or not meter.passed or meter.active != 282:
            print("\n".join(tail))
            raise RuntimeError(f"Unconfirmed Lean run (child exit {code}, last start {meter.active}/282).")
        meter.done = 282
        meter.stage = "PASS"
        meter.draw(True)
        print("\n" + FINAL)
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait()
        thread.join(timeout=2)
        proc.stdout.close()


def main():
    for key in ("PYTHONOPTIMIZE", "PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        os.environ.pop(key, None)
    os.environ.update(PYTHONUTF8="1", PYTHONUNBUFFERED="1", LEAN_NUM_THREADS="4",
                      ELAN_TOOLCHAIN=TOOLCHAIN)
    ROOT.mkdir(parents=True, exist_ok=True)
    start = dt.datetime.now().astimezone()
    folder = Path(tempfile.mkdtemp(prefix=start.strftime("%Y%m%d-%H%M%S-"), dir=ROOT))
    repo = folder / "repo"
    logfile = folder / "build.log"
    print(f"BBP v13r3  |  4 Lean threads  |  {TOOLCHAIN}\nLog: {logfile}", flush=True)
    meter = Meter()
    info = dict(start=start.isoformat(), system=platform.platform(), python=platform.python_version(),
                threads=4, input_manifest_sha256=MANIFEST, result="FAILED")
    code = 1
    with logfile.open("w", encoding="utf-8", buffering=1) as log:
        def note(msg):
            print(msg, flush=True)
            print(msg, file=log)
        try:
            note("[1/4] Checking prerequisites")
            setup_tools()
            for binary in ("git", "node"):
                note(capture(binary, "--version").splitlines()[0])
            note("[2/4] Checking the pinned verification snapshot")
            info["input_files"] = checkout(repo)
            note(f"Verified {info['input_files']} inputs against SHA-256 manifest {MANIFEST}")
            run(sys.executable, "-B", "evidence/linux-evaluations/verify.py", cwd=repo)
            note("[3/4] Installing the pinned Lean toolchain")
            install_elan()
            run("elan", "toolchain", "install", TOOLCHAIN, cwd=repo / "lean/project")
            version = capture("lean", "--version", cwd=repo / "lean/project")
            note(version)
            check("version 4.37.1" in version, "Wrong Lean toolchain.")
            info["lean"] = version
            note("[4/4] Rebuilding. Progress counts confirmed Lean modules.")
            cmd = [sys.executable, "-B", "-u", "-X", "utf8", "reproduce.py",
                   "--full", "--threads", "4"]
            note(" ".join(cmd))
            verify(repo, log, meter, cmd)
            code = 0
            info["result"] = "PASS"
        except KeyboardInterrupt:
            meter.clear()
            note("Interrupted. The run did not complete.")
            info["result"] = "INTERRUPTED"
            code = 130
        except Exception as exc:
            meter.clear()
            note(f"FAILED: {exc}")
            traceback.print_exc(file=log)
        finally:
            end = dt.datetime.now().astimezone()
            info.update(end=end.isoformat(), seconds=int((end-start).total_seconds()),
                        last_started=meter.active, confirmed=meter.done, exit_code=code)
            (folder / "summary.json").write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")
            note(f"Result: {info['result']}  |  {info['seconds']} s\nLog: {logfile}")
    return code


if __name__ == "__main__":
    sys.exit(main())
