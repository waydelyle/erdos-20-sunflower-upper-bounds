#!/bin/sh
set -eu

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

if ! command -v lean >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lean" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi

export PYTHONDONTWRITEBYTECODE=1

echo "=== Environment ==="
python3 --version
lean --version

echo ""
echo "=== Lean 4.36.0 Verification ==="
for proof in lean/Upper.lean lean/Cetin.lean lean/Seven.lean; do
  echo "Checking $proof"
  lean "$proof"
done

echo ""
echo "=== Exact Integer Enumeration (verify_upper.py) ==="
python3 verification/verify_upper.py

echo ""
echo "=== Adversarial Graph-Lemma & End-to-End Audit (adversarial_audit.py) ==="
python3 verification/adversarial_audit.py

echo ""
echo "=== SHA-256 Checksum Verification ==="
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS
elif command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  echo "ERROR: neither shasum nor sha256sum found in PATH" >&2
  exit 1
fi

echo ""
echo "ALL CHECKS PASSED."
