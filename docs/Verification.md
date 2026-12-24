# Verification Record and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Theorem index](Theorems.md) ·
[Proof guide](Proof.md) · [Certificates](Certificates.md)

This document records the verification runs executed on x86-64 Linux for all
six standalone assemblies generated from this repository, together with the
measured resource requirements, SHA-256 inventories, and reproduction commands.

## 1. Pinned toolchain and verification methodology

| Component | Pinned value |
| --- | --- |
| Lean 4 | `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) |
| Independent checker (`con-ron`) | `v4.37.0-rc2`, Linux x86-64 binary SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| License file (`LICENSE`) | Verbatim SPDX Apache-2.0 (`11,358` bytes, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`) |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` |

For every assembly:

1. **Specification boundary.** `Challenge.lean` imports only `Mathlib` and
   places exactly one `sorry` placeholder at each public theorem slot.
   `Solution.lean` never imports `Challenge.lean`, and the entire proof closure
   contains zero `sorry`, zero `admit`, zero `axiom`, and zero `native_decide`.
2. **Surface and pin checks.** [`scripts/surface.py`](../scripts/surface.py)
   verifies the toolchain and manifest pins, checks `module` headers and the
   10,000-line per-file limit across all Lean sources, checks that `Challenge.lean`
   and `Solution.lean` share identical model definitions, and verifies exact
   alignment with `Axioms.lean`, `comparator.json`, and `formalization.yaml`.
3. **Separate-environment interface and axiom audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same Mathlib input,
   verifies body-for-body equality of every named model definition and exact
   type equality of every public theorem via `Lake.Check.compareAt`, and
   traverses every local logical declaration in `Solution` via
   `Lake.Check.Axioms` to confirm exclusive dependence on
   `[propext, Classical.choice, Quot.sound]`.
4. **Declaration-level dependency tracing.** [`scripts/Trace.lean`](../scripts/Trace.lean)
   records the exact transitive local module and declaration closure reachable
   from each public theorem.
5. **Dual-kernel export replay (for compact assemblies).** For the `spin`,
   `ribbon`, and `public` assemblies, both Lean's default kernel and
   `con-ron --jobs=2 --verified` independently checked the exact same exported
   `Solution` payload inside `bubblewrap` sandboxes, with SHA-256 digests
   verified before and after each checker invocation.

## 2. Archived verification measurements

Each row below records a separately assembled standalone Lake project verified
prior to standalone docstring/comment polishing (see Section 5). Theorem counts
overlap across configurations and are not additive. In Lean 4.36.0, clean
`lake build` runs (async elaboration) and `verify_batch.py` runs
(`-DElab.async=false`) differ slightly in compiler-generated auxiliary theorem
entries while verifying identical definitions and target theorem types.

| Assembly | Targets / defs | Archived `Challenge.lean` | Solution modules | Checkout bytes | Audited logical decls | Verification outcome |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `complete` | 51 / 60 | 578 lines (28,353 B) | 20,117 | 2,592,213,254 | 358,457 (140,599 thms) | Standard Lean 4.36.0 batch build + `Interface.lean` + `Trace.lean` |
| `transition --sharp` | 29 / 58 | 416 lines (20,806 B) | 18,867 | 2,192,702,583 | 319,443 (111,955 thms) | Standard Lean 4.36.0 batch build + `Interface.lean` + `Trace.lean` |
| `plane` | 30 / 50 | 343 lines (16,303 B) | 2,080 | 406,562,322 | 54,682 (40,042 thms) | Standard Lean 4.36.0 independent Lake build + `Interface.lean` |
| `public` | 21 / 48 | 274 lines (13,322 B) | 1,315 | 66,053,765 | 27,677 (21,751 thms) | Lake build + `Interface.lean` + dual-kernel `lake comparator` (`Lean` + `con-ron` 92,090 decls, 20,598 s) |
| `spin` | 23 / 58 | 327 lines (15,968 B) | 752 | 3,511,022 | 13,493 (10,252 thms; Lake: 13,704) | Clean Lake build (1,337.28 s) + batch audit + `Interface.lean` + `Trace.lean` + dual-kernel replay (`Lean` 198.41 s, `con-ron` 25.68 s / 74,867 decls) |
| `ribbon` | 15 / 54 | 239 lines (11,348 B) | 964 | 13,936,138 | 19,266 (14,255 thms; Lake: 19,490) | Clean Lake build (2,621.24 s) + batch audit + `Interface.lean` + `Trace.lean` + dual-kernel replay (`Lean` 3,810.85 s, `con-ron` 1,260.70 s / 60,319 decls) |

### Detailed resource breakdown and fingerprints

* **`complete` (51 targets; canonical repository root):**
  - Archived Lean source inventory SHA-256: `9ae16d01ee3250cf6ee3e5bbc0b0f76f4973bb2e18540f5f74d8bf41ca18f276`
  - Build scope: 20,119 modules (`Challenge`, `Solution`, `Axioms`, plus 20,116
    imported modules); total CPU time across full compilation lineage
    `385,529.83 s` (~107.09 CPU-hours), with single-process peak RSS
    `48,758,220 KiB` (~46.50 GiB, at upstream module `XXZ.SheetData.PlanePayment33`).
  - Final incremental batch reused 19,747 parent-identical verified modules
    (checked by [`scripts/lineage.py`](../scripts/lineage.py), lineage record
    SHA-256 `5a04b5b890e6d72dfe0fcb2ecd666632e7ff29bde54ceb83a3d852f20e668c8d`)
    and compiled the remaining 372 modules in `5,229.228 s` wall time (batch
    cgroup peak `54,068,125,696` bytes).
  - Union of transitive proof closures across all 51 theorems (`Trace.lean`
    SHA-256 `09a0f5adf01f0414bfecbb68b7da38512c1ab39f04972d501b99a5771b28682a`):
    19,349 modules (`2,584,479,400` source bytes), of which `J1J2.full_G` uses
    1,347 modules (`400,146,698` bytes) and `J1J2.quantitative_transition` uses
    18,071 modules (`2,185,011,184` bytes).
  - All 358,457 logical declarations (358,689 module entries, including 232
    compiler-only `._unsafe_rec` / `.ctorIdx._impl` companions verified
    unreachable from every logical declaration) passed axiom auditing.
* **`transition --sharp` (29 targets; $2^{-3831}$ jump + `finite_resolution`):**
  - Archived Lean source inventory SHA-256: `5da1a95d975cd76e3ac5079203cdd450f00aa00b4c17ee387774210c25c6bdb3`
  - Build scope: 18,869 modules; total CPU time `309,367.25 s`, peak single-job
    RSS `48,758,220 KiB` (`XXZ.SheetData.PlanePayment33`); lineage record
    SHA-256 `8ba013477b23c198370dea76759d030f08b4a27bc372ef2ec7284040bb7a7117`.
  - Union of transitive proof closures (`Trace.lean` SHA-256
    `dc6ad4e189f0e2bcb18094e97a15e4aa2ea2dae58f33d32554ec4e474e340900`): 18,127
    modules (`2,185,190,867` source bytes). All 319,443 logical declarations
    passed axiom auditing.
* **`plane` (30 targets; full $G$ and $U$ easy-plane region):**
  - Archived Lean source inventory SHA-256: `d3b9ec520a24ed19c45ffb4eb02cf3b7f0eac299b19b0f7bf110b38a8264edb6`
  - Build scope: 2,080 `Solution` modules (`406,562,322` checkout bytes);
    all 54,682 logical declarations (40,042 theorems, 13,853 definitions), all
    30 theorem slots, and all 50 named model definitions passed `Interface.lean`
    under an independent Lake build. (A benign upstream `simpa`-to-`simp`
    linter hint is emitted by `XXZ/BondCone.lean`, preserved byte-for-byte from
    `square-xxz-lean`.)
* **`ribbon` (15 targets; strengthened XY rectangle):**
  - Archived Lean source inventory SHA-256: `c8c8d636e68f977f1a676db8a321f3307d2df4cb2a03bff2caa257bec8a8efc3`
  - Clean Lake build from empty `.lake/build`: `2,621.24 s` wall time (cgroup
    peak `24,818,851,840` bytes; `Interface.lean` audited 19,490 logical
    declarations: 14,479 theorems, 4,333 definitions). Batch `-DElab.async=false`
    audit (`5,501.97 s` total CPU; single-job peak RSS `11,780,468 KiB` at
    `J1J2.PlaneXYBillB`) audited 19,266 logical declarations (19,326 module
    entries: 14,255 theorems, 4,333 definitions), with `Trace.lean` SHA-256
    `856a9a4c142aa023504d462e32a0da1e9a736526cc2c6338faca34b8e3967cab` and
    327 union modules (`11,182,089` source bytes).
  - Export sizes: `Challenge.jsonl` `60,268,294` bytes (`4.090 s`),
    `Solution.jsonl` `469,274,808` bytes (`31.657 s`, SHA-256
    `aca65e275596343936535e92d1bdeb3b384c44080f5c0bb7e9d92282a86ebade`).
  - Dual-kernel replay on identical verified exports: Lean default kernel
    accepted in `3,810.852 s`, and `con-ron --jobs=2 --verified` accepted all
    `60,319` declarations in `1,260.700 s` (replay cgroup peak
    `12,997,746,688` bytes).
* **`spin` (23 targets; spectral and scaling core):**
  - Archived Lean source inventory SHA-256: `41342251e6410e3ed3b4a87826d6de9ae7c63a89e4b74f15df06f0d787932234`
  - Clean Lake build from empty `.lake/build`: `1,337.28 s` (`22:17.28`) wall
    time (cgroup peak `11,531,894,784` bytes; `Interface.lean` audited 13,704
    logical declarations: 10,463 theorems, 2,759 definitions). Batch
    `-DElab.async=false` audit (`1,691.54 s` total CPU; single-job peak RSS
    `5,268,432 KiB` at `XXZ.CuspSum`) audited 13,493 logical declarations
    (13,511 module entries: 10,252 theorems, 2,759 definitions), with
    `Trace.lean` SHA-256
    `cb98f13c2fd33882049298a92ea83ee01f62308f58597306fcbe076550d70259` and
    546 union modules (`2,571,905` source bytes).
  - Export sizes: `Challenge.jsonl` `82,244,073` bytes (`5.042 s`),
    `Solution.jsonl` `684,067,140` bytes (`28.539 s`, SHA-256
    `0e4374e9bb8b4892278f1bfc68f1fbbbb15627e6c3a7950f20b90f859c070d02`).
  - Dual-kernel replay on identical verified exports: Lean default kernel
    accepted in `198.409 s`, and `con-ron --jobs=2 --verified` accepted all
    `74,867` declarations in `25.675 s` (replay cgroup peak `2,825,793,536`
    bytes).
* **`public` (21 targets; compact easy-plane subregion):**
  - Archived Lean source inventory SHA-256: `3ad35155adc4bcc17a2697aa24e00e967afe830a7b274b5c7a8e8212d5431004`
  - `Interface.lean` audited all 27,677 logical declarations (27,743 module
    entries: 21,751 theorems, 5,219 definitions), all 21 theorem slots, and all
    48 named model definitions.
  - Single-invocation `lake comparator` with both Lean's default kernel and
    `con-ron --jobs=2 --verified` (which accepted `92,090` declarations) exited
    with status 0 in `20,598 s` (`5:43:18`) wall time (cgroup peak
    `14,788,747,264` bytes), exceeding the 19,800 s Palomar execution budget by
    `798 s`.

## 3. Why the full formalization exceeds Palomar Registry limits

Even a reduced isotropic-only trial assembly exporting the unfrustrated
isotropic cluster certificate produces a `1,147,228,550`-byte `Solution.jsonl`
(`144,778` declarations) that hit the 32 GiB (`34,359,738,368`-byte) cgroup
memory limit and was OOM-killed under `con-ron --jobs=2`, `con-ron --jobs=1`,
and single-process Lean export replay (`11 h 07 min` CPU before OOM). Moreover,
the `complete` (`2.59 GB`) and `transition --sharp` (`2.19 GB`) checkouts
exceed the 500 MiB Palomar checkout limit. Accordingly, this repository is
maintained in Palomar-compatible format (`formalization.yaml` v0.4,
`comparator.json`, verbatim SPDX `Apache-2.0` `LICENSE`, `module` headers, and
`Challenge.lean` within 1,000 lines / 100 KiB) while claiming standard Lean
4.36.0 kernel verification (and dual-kernel `con-ron` verification strictly for
the `ribbon`, `spin`, and `public` assemblies listed above). No external
Palomar Registry submission or third-party review is claimed.

## 4. Reproducing verification on Linux

After assembling a standalone project into an empty directory `$proj` (see
[`docs/Certificates.md`](Certificates.md)):

### Large assemblies (`complete` and `transition --sharp`; requires high-memory Linux host)

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$proj"
lake exe cache get
sha256sum --quiet -c inventory.sha256
out=$(mktemp -d)
python3 -B scripts/surface.py "$out/surface" --packages --metadata --standard
lake env python3 -B scripts/verify_batch.py "$PWD" "$out/build" Challenge Solution Axioms --jobs 8
lake env python3 -B scripts/inspect_build.py "$PWD" "$out/build" "$out/surface" "$out/trace"
```

### Compact assemblies (`ribbon`, `spin`, `public`, and `plane`)

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$proj"
lake exe cache get
sha256sum --quiet -c inventory.sha256
out=$(mktemp -d)
python3 -B scripts/surface.py "$out/surface" --packages --metadata
lake build Challenge Solution
lake env lean -j1 Axioms.lean
lake env lean -j1 --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \
  --run scripts/Interface.lean comparator.json "$out/surface/modules.txt" "$out/surface/models.txt"
sha256sum --quiet -c inventory.sha256
```

For `plane` assemblies (which include [`scripts/plane_build.sh`](../scripts/plane_build.sh)
when built with `--publication`), `bash scripts/plane_build.sh "$out/surface"`
runs a pre-tuned two-phase Lake build followed by `Axioms.lean` and
`Interface.lean`.

To run the dual-kernel `Lean` + `con-ron` replay on a built `ribbon` or `spin`
project on Linux with `bubblewrap` and the pinned `con-ron` (`v4.37.0-rc2`)
binary:

```sh
CON_RON=/absolute/path/to/con-ron python3 -B /path/to/frustrated-xxz-lean/scripts/dual.py "$out/exports"
```

## 5. Standalone packaging note

Across all 1,205 Lean files in this repository, 100% of executable Lean code
tokens outside comments (all definitions, theorem types, proof terms, and
imports), all upstream `XXZ/` and `XY/` modules, all checked-in generated
`J1J2/` witnesses (`BlendCheck*`, `BlendDeck`, `BlendLinks`, `BlendSides`,
`Wing`, `WingMap`), all toolchain pins (`lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`), `comparator.json`, `Axioms.lean`, seed JSON tables, and
all 15 SHA-256 manifests in `docs/manifests/` remain identical to the verified
sources recorded in Section 2.

Release edits for this standalone repository were confined to:

1. English documentation (`README.md`, `docs/*.md`), metadata
   (`formalization.yaml`, `CITATION.cff`, verbatim SPDX `LICENSE`, `.gitignore`),
   and cleanup of non-proof orchestration scripts (replacing host-specific VM
   helpers with portable Linux equivalents and updating manifest paths to
   `docs/manifests/`).
2. Comment-only docstring polishing in `Challenge.lean` (now 588 lines, 31,295
   bytes, re-checked directly with Lean 4.36.0), `Solution.lean`,
   `scripts/standard/{AllDirections,Isotropic}.lean`, `scripts/{Interface,Trace}.lean`,
   and 84 handwritten `J1J2/` modules, verified mechanically to preserve
   identical comment-stripped Lean code across every file. Because those
   comment edits change raw file bytes, freshly assembled inventories yield
   different raw file SHA-256 digests than the pre-packaging archived digests
   listed in Section 2, while representing the exact same Lean code and proofs.
