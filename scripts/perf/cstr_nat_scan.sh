#!/bin/sh
set -eu
B=$1
[ -x "$B" ] || { echo "cstr_nat_scan: $B is not an executable" >&2; exit 2; }
sites=$(objdump -d --no-show-raw-insn "$B" |
  awk '/^[0-9a-f]+ <.*>:$/ { f = $2 } /call.*<lean_cstr_to_nat/ { print f }' |
  grep lp_soulgem_ | grep -v -e '_init_' -e 'initialize_' || true)
n=$(printf '%s' "$sites" | grep -c . || true)
echo "cstr_nat_scan: $n call sites of lean_cstr_to_nat in non-initializer soulgem functions of $B"
[ "$n" -eq 0 ] && exit 0
printf '%s\n' "$sites" | sort | uniq -c | sort -rn
exit 1
