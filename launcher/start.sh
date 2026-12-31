#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
python_ok() { command -v python3 >/dev/null && python3 -c 'import sys;sys.exit(sys.version_info<(3,10))'; }
if [[ "$(uname -s)" == Darwin ]]; then
  for b in /opt/homebrew/bin/brew /usr/local/bin/brew; do
    if [[ -x "$b" ]]; then eval "$("$b" shellenv)"; break; fi
  done
  if ! command -v brew >/dev/null; then
    echo "Homebrew is required for automatic setup. Review its installer prompts."
    installer=$(curl -fsSL https://raw.githubusercontent.com/Homebrew/install/HEAD/install.sh)
    /bin/bash -c "$installer"
    if [[ -x /opt/homebrew/bin/brew ]]; then
      eval "$(/opt/homebrew/bin/brew shellenv)"
    else
      eval "$(/usr/local/bin/brew shellenv)"
    fi
  fi
  for tool in git node zstd; do
    if ! command -v "$tool" >/dev/null; then brew install "$tool"; fi
  done
  if ! python_ok; then brew install python; export PATH="$(brew --prefix)/bin:$PATH"; fi
elif [[ "$(uname -s)" == Linux ]]; then
  missing=0
  for tool in git node curl zstd tar unzip cc make; do
    command -v "$tool" >/dev/null || missing=1
  done
  python_ok || missing=1
  if (( missing )); then
    if command -v apt-get >/dev/null; then
      packages=(ca-certificates git python3 nodejs curl zstd tar unzip build-essential)
      # An unrelated third-party repository can prevent a full index refresh.
      # Try the local package lists first and keep APT authentication enabled.
      install_deps() {
        sudo apt-get install -y --no-upgrade "${packages[@]}"
      }
      if ! install_deps; then
        echo "Could not install from the local APT indexes. Refreshing package lists..." >&2
        if ! sudo apt-get update; then
          echo "Some indexes failed to refresh. Retrying with available APT indexes." >&2
        fi
        if ! install_deps; then
          echo "Dependency installation failed. Review the APT errors above before retrying." >&2
          exit 1
        fi
      fi
    elif command -v dnf >/dev/null; then
      sudo dnf install -y ca-certificates git python3 nodejs curl zstd tar unzip gcc gcc-c++ make
    elif command -v pacman >/dev/null; then
      sudo pacman -S --needed ca-certificates git python nodejs curl zstd tar unzip base-devel
    else
      echo "Install Git, Python 3.10+, Node.js, curl, zstd, tar, unzip and build tools first." >&2
      exit 1
    fi
  fi
else
  echo "Use Windows.cmd on Windows." >&2; exit 1
fi
python_ok || { echo "Please install Python 3.10 or later."; exit 1; }
unset PYTHONOPTIMIZE
if [[ "$(uname -s)" == Darwin ]]; then
  exec caffeinate -i python3 -I -B -u -X utf8 runner.py
fi
exec python3 -I -B -u -X utf8 runner.py
