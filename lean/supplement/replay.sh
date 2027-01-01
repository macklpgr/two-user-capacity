#!/bin/sh
set -eu
cd "$(dirname "$0")"
packages=${1:?Usage: ./replay.sh /absolute/path/to/.lake/packages}
case "$packages" in
  /*) ;;
  *) echo 'Expected an absolute packages path.' >&2; exit 1 ;;
esac
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
version=$(nice -n 15 "$lean" --version)
printf '%s\n' "$version"
case "$version" in
  'Lean (version 4.37.1,'*) ;;
  *) echo 'Expected Lean 4.37.1.' >&2; exit 1 ;;
esac
objects=$(mktemp -d "$PWD/.replay.XXXXXXXX")
cleanup() {
  for f in "$objects"/*; do
    if [ -f "$f" ]; then unlink "$f"; fi
  done
  rmdir "$objects"
}
trap cleanup EXIT
LEAN_PATH="$objects"
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
check() {
  nice -n 15 "$lean" -j1 -DwarningAsError=true "$@"
}
for mod in Model Code Rates Blocks Corner Region Search Cut Errors Converse Cyclic Fibre Approximation Transfer Examples; do
  printf 'Checking %s.lean\n' "$mod"
  check -o "$objects/$mod.olean" "$mod.lean"
done
if ! check Audit.lean > "$objects/audit.txt"; then
  cat "$objects/audit.txt"
  exit 1
fi
cat "$objects/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq "$(wc -l < "$objects/audit.txt")"
if grep -Ev ' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$| does not depend on any axioms$' "$objects/audit.txt"; then
  echo 'Unexpected dependency in axiom report.' >&2
  exit 1
fi
