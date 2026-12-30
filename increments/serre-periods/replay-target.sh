#!/usr/bin/env bash
set -euo pipefail
# Reuse the same isolated output as the classification replay.
here=$(cd "$(dirname "$0")" && pwd)
source "$here/replay-transfer.sh"
check_serre "$here/solution" Target
check_serre "$here/solution" OriginalCheck
