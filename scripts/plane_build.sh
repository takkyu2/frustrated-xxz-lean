#!/usr/bin/env bash
# Build a fresh, assembled easy-plane project with locked Mathlib packages.
set -euo pipefail
test -f inventory.sha256
test -d .lake/packages
report=${1:?Provide the output folder of scripts/surface.py}
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
sha256sum --quiet -c inventory.sha256
lean --version
date -u
# Run the heaviest mask-sum and gate modules first with bounded concurrency.
first=(Challenge J1J2.StoneRidgeBlock6_0)
for p in J1J2/Stone*Sum.lean J1J2/Stone*Gate.lean J1J2/Atlas*Valid.lean; do
    [ -f "$p" ] || exit 2
    key=${p%.lean}
    first+=("${key//\//.}")
done
echo "First phase" "${first[@]}"
/usr/bin/time -v env LEAN_NUM_THREADS=3 lake build "${first[@]}"
date -u
# Build the remaining Gram blocks and Solution with higher concurrency.
echo "Second phase"
/usr/bin/time -v env LEAN_NUM_THREADS=${PLANE_JOBS:-6} lake build Solution
date -u
lake env lean -j1 Axioms.lean
lake env lean -j1 --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" --run \
    scripts/Interface.lean comparator.json "$report/modules.txt" "$report/models.txt"
sha256sum --quiet -c inventory.sha256
date -u
