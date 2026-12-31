#!/bin/bash
cd "$(dirname "$0")" || exit 1
/bin/bash ./start.sh
rc=$?
echo "Exit code: $rc"
read -r -p "Press Return to close..."
exit "$rc"
