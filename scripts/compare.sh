#!/usr/bin/env bash
# Local dual-kernel replay using a temporary comparator configuration.
# The committed comparator.json remains unchanged.
set -eu -o pipefail
cd "$(dirname "$0")/.."
test "$#" = 0
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
: "${CON_RON:?Set CON_RON to the path of the pinned con-ron v4.37.0-rc2 binary}"
command -v bwrap
bwrap --version
lean --version
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.36.0'
echo "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de  $CON_RON" | sha256sum -c -
mkdir -p .lake/audit
tmp=$(mktemp -d .lake/audit/compare.XXXXXXXX)
cfg="$tmp/with-checker.json"
python3 -B - "$cfg" <<'PY'
from pathlib import Path
import json,os,sys
c = json.loads(Path("comparator.json").read_text())
assert set(c) == {"challenge_module","solution_module","theorem_names","permitted_axioms"}
assert (c["challenge_module"],c["solution_module"]) == ("Challenge","Solution")
assert len(c["theorem_names"]) == len(set(c["theorem_names"])) > 0
assert c["permitted_axioms"] == ["propext","Classical.choice","Quot.sound"]
c["external_kernels"] = {"con-ron": [str(Path(os.environ["CON_RON"]).resolve()), "--jobs=2", "--verified"]}
with open(sys.argv[1],"x") as f:
    json.dump(c,f)
print("Local external kernel",c["external_kernels"],"roots",c["theorem_names"],flush=True)
PY
date -u
sha256sum comparator.json Challenge.lean Solution.lean
cg=""
if test -r /proc/self/cgroup; then
  cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
fi
trap 'if test -n "$cg" && test -r "$cg/memory.peak"; then echo "Cgroup peak bytes $(cat "$cg/memory.peak")"; fi; date -u' EXIT
/usr/bin/time -v lake comparator --config "$cfg"
