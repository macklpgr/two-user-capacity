#!/bin/sh
set -eu
cd "$(dirname "$0")"
packages=${1:?Supply the absolute path to a built .lake/packages directory}
case "$packages" in
  /*) ;;
  *) echo 'Expected an absolute package path.' >&2; exit 1 ;;
esac
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
version=$("$lean" --version)
printf '%s\n' "$version"
case "$version" in
  'Lean (version 4.37.1,'*) ;;
  *) echo 'Expected Lean 4.37.1.' >&2; exit 1 ;;
esac
LEAN_PATH=
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"; fi
done
export LEAN_PATH
exec "$lean" -j2 -DwarningAsError=true Capacity.lean
