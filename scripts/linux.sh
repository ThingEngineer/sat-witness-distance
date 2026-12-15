#!/bin/sh
set -eu
# Usage from repository root with a trusted, freshly extracted toolchain.
test "$(uname -m)" = x86_64
test "$(uname -s)" = Linux
tool=$(cd "$1" && pwd)
sha256sum -c SHA256SUMS.txt >/dev/null
(cd "$tool"; sha256sum -c - >/dev/null) < verification/linux.sha256
work=$(mktemp -d)
# Build in a new tree with a distinct Linux manifest. Leave the Darwin pin intact.
python3 -IB - "$work" <<'PY'
import hashlib,sys
from pathlib import Path
root=Path(sys.argv[1])
with (root/'SHA256SUMS.txt').open('w') as out:
 for row in Path('SHA256SUMS.txt').read_text().splitlines():
  digest,name=row.split('  ',1)
  target=root/name
  target.parent.mkdir(parents=True,exist_ok=True)
  data=Path('verification/linux.sha256' if name=='compiler.sha256' else name).read_bytes()
  if name!='compiler.sha256' and hashlib.sha256(data).hexdigest()!=digest: raise ValueError(name)
  target.write_bytes(data)
  print(hashlib.sha256(data).hexdigest(),name,sep='  ',file=out)
PY
cd "$work"
exec python3 -uIB verify.py "$tool/bin/lean"
