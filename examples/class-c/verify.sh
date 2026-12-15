#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
L=$1
test "$(shasum -a 256 "$here/Definitions.lean" | cut -d ' ' -f1)" = 84224f103231bc24075d1a8947676b9e2454f6b05b0928854dcc44b649b3da38
test "$(shasum -a 256 "$here/Example.lean" | cut -d ' ' -f1)" = 23c781c193ed1629af5926667a72be21d88de65851ef6f89624782fd84b525aa
"$L" --version | grep -F '4.0.0, commit ec941735c80d'
work=$(mktemp -d)
cp "$here/Definitions.lean" "$here/Example.lean" "$work/"
cd "$work"
export LEAN_PATH="$work"
"$L" -o Definitions.olean Definitions.lean
"$L" Example.lean > report
cmp report "$here/example.log"
cat report
sed 's/!(i.val == 2)/true/' Example.lean > Altered.lean
if "$L" Altered.lean > negative 2>&1; then exit 1; fi
grep -q 'error: type mismatch' negative
grep -q 'ham guess key = 1' negative
echo 'PASS changed guess rejected'
