#!/usr/bin/env bash
set -euo pipefail
: "${VERIFIER_DIR:?Set VERIFIER_DIR to the PC-000257 tests/verifier directory}"
python3 -I "$VERIFIER_DIR/check.py" "$(cd "$(dirname "$0")" && pwd)/submission"
