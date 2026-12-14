#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v shasum >/dev/null; then
  shasum -a 256 -c SHA256SUMS
else
  sha256sum -c SHA256SUMS
fi
"${PYTHON:-python3}" -B simulation/illustrate.py verify
