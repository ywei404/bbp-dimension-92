# BBP v13r3 verification launcher

The launcher checks the pinned verification snapshot, runs 21 computational checks, compiles 282 Lean modules with four threads per module and runs four kernel replays. Both the standalone ZIP and the repository copy use the same files. No GitHub account is needed.

## Start a run

Extract the entire ZIP into a local folder. Keep the launch scripts and `runner.py` together. If you cloned the repository, you can run the same scripts from `launcher/`. Use your regular user account and approve individual installation prompts as needed. Keep the computer awake and connected to the internet.

| Platform | How to start | Package manager |
| --- | --- | --- |
| Linux Mint, Ubuntu or Debian | Open a terminal in the folder and run `bash start.sh` | APT |
| macOS | Double-click `macOS.command` or run `bash macOS.command` in Terminal | Homebrew |
| Windows 10 or 11 (x64) | Double-click `Windows.cmd` | WinGet |

The scripts check for Python 3.10 or later, Git, Node.js and the Lean toolchain. They attempt to install missing tools. Linux setup also recognizes DNF and pacman. Package availability depends on your distribution and processor. On macOS, setup may prompt you to install Homebrew or the Xcode Command Line Tools. On Windows, install or update Microsoft's App Installer if WinGet is missing. If an installer asks you to restart the terminal, do so and launch the script again.

### APT troubleshooting on Linux Mint and Debian-based systems

The launcher first tries to install missing packages from the local package lists without upgrading installed packages. If installation fails, it runs `apt-get update` and retries installation once. A third-party repository may fail to refresh while the distribution repositories remain usable. The launcher leaves signature checks enabled and stops if installation still fails.

If you see `NO_PUBKEY`, identify the repository in the preceding error. Follow that vendor's instructions to restore its signing key, or disable that specific source in your system's software sources manager if you no longer use it. A successful BBP installation does not repair a third-party repository.

## What the launcher checks

The standalone ZIP contains `inputs.zip`. Leave it intact beside `runner.py` and `inputs.json`. When running directly from a checkout, the launcher reads the corresponding files from the repository. It validates the manifest against the SHA-256 digest in the runner, checks every file and copies the inputs to a fresh directory. Changes to the repository name, owner or branch do not affect this snapshot.

If verification reports an input mismatch, restore the original files from the same release. To test deliberate source edits, use the manual commands in the main repository guide.

The launcher checks the archived Linux and Windows records. It then installs Lean 4.37.1 through Elan and runs the following command in the new directory.

~~~sh
python -B -u -X utf8 reproduce.py --full --threads 4
~~~

The command regenerates the sources, verifies the records, runs the calculations, retrieves the Mathlib cache and compiles the project using fresh temporary objects. Setup and downloads can use a different number of threads. The explicit mathematical hypotheses in Sections 22 and 23 remain in force.

## Read the progress bar

The bar counts confirmed modules. It may stay at zero while dependencies download or calculations run. When the next module starts, the previous one counts as complete. The display can stay at 281/282 while the last module and kernel replays finish. Module times vary, so the percentage measures the fraction of confirmed modules.

Success requires all 282 start messages in order, a zero exit code and the following final message.

```text
PASS  282 clean Lean modules, 3007 axiom reports and four kernel replays.
```

## Find the logs

Each run gets a separate folder under `BBP-Runs/` in your home directory. The terminal prints the exact path.

| File or folder | Contents |
| --- | --- |
| `build.log` | Versions, stages and output from the reproduction command. Interactive login and installer prompts appear in the terminal. |
| `summary.json` | Outcome, exit code, elapsed time, number of confirmed modules and last module started. |
| `repo/` | The independent checkout. The generated Lean project is in `repo/lean/build/`. |

To follow the latest log from a second Linux or macOS terminal, run

```sh
tail -f "$(ls -td "$HOME"/BBP-Runs/*/ | head -n 1)build.log"
```

In Windows PowerShell, run

```powershell
$run = Get-ChildItem "$HOME\BBP-Runs" -Directory | Sort-Object CreationTime -Descending | Select-Object -First 1
Get-Content (Join-Path $run.FullName 'build.log') -Tail 20 -Wait
```

## If a run stops

Keep the terminal open. On Linux, you can start the launcher inside a tmux session. Press Ctrl+C to interrupt a run. The next launch starts from scratch and preserves earlier run folders.

If installation fails before Python starts, check the terminal for the first error. If verification fails, look for the first error in `build.log` and record the module name. A forced shutdown may prevent the summary from being written. Review logs for local paths and personal information before sharing them.
