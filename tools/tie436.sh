#!/bin/bash
# tie436.sh V4_36_TOOLCHAIN_DIR: writes Checks/Fixtures/tie436.ndjson, the v4.36.0 constants Checks.CoreTie and Checks.KDerive read
set -eu
TC=$1
"$TC/bin/lean" --version | grep -q 'version 4.36.0,' || { echo "tie436: $TC/bin/lean is not v4.36.0" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
cp "$ROOT/Checks/Fixtures/tie436/Tie436.lean.in" "$W/Tie436.lean"
cd "$W"
"$TC/bin/lean" Tie436.lean -o Tie436.olean
LEAN_PATH=$W "$TC/bin/leanexport" Tie436 -- KF KF.mk KF.rec kfStmt \
  Eq Eq.refl Eq.rec Iff Iff.intro Iff.rec Nonempty Nonempty.intro Nonempty.rec propext Classical.choice Quot.sound \
  Quot Quot.mk Quot.lift Quot.ind Nat Nat.zero Nat.succ Nat.rec > "$ROOT/Checks/Fixtures/tie436.ndjson"
