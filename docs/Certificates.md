# Integer Certificates and Upstream Reference Restoration

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Theorem index](Theorems.md) ·
[Proof guide](Proof.md) · [Verification record](Verification.md)

Every rational inequality, positive-semidefinite Gram decomposition, strip
energy bound, and Fourier-multiplier identity used in this formalization is
verified directly inside the Lean 4.36.0 kernel. Python scripts only emit
candidate integer tables as pure Lean source files; no external numerical
solver or floating-point routine is trusted during proof verification.

## 1. Deterministic regeneration of frustrated-model witnesses

All large integer-certificate Lean files specific to the $J_1\text{–}J_2$ model are
omitted from Git tracking and regenerated deterministically from the checked-in
generators and JSON seed tables under [`scripts/`](../scripts/) by
[`scripts/regenerate.py`](../scripts/regenerate.py) (requiring Python 3 and
NumPy). Every generated group is byte-checked against its SHA-256 manifest in
[`docs/manifests/`](manifests/) (14 witness manifests below plus
`plane-reference.sha256` in Section 2, totaling 15 manifests):

| Group | Manifest | Files | Generator | Role in the proof |
| --- | --- | ---: | --- | --- |
| `panels` | [`panels.sha256`](manifests/panels.sha256) | 204 | [`crown.py`](../scripts/crown.py) | 12-site cross Gram witnesses for the $0 \le \eta \le 0.63$ subregion |
| `streams` | [`streams.sha256`](manifests/streams.sha256) | 40 | [`seam.py`](../scripts/seam.py) | Width-4 infinite-strip trial states (`XY`, `Low`, `Half`, `High`) |
| `stream-xy` | [`stream-xy.sha256`](manifests/stream-xy.sha256) | 10 | [`seam.py`](../scripts/seam.py) | XY subset of `streams` (emitted only under `--ribbon`) |
| `oval-tip` | [`oval-tip.sha256`](manifests/oval-tip.sha256) | 30 | [`diamond.py`](../scripts/diamond.py) | 13-site diamond Gram witness at the XY tip $(\eta = 0, g = 61/200)$ |
| `oval-join` | [`oval-join.sha256`](manifests/oval-join.sha256) | 30 | [`diamond.py`](../scripts/diamond.py) | 13-site diamond Gram witness joining the XY tip to the interior band |
| `wing` | [`wing.sha256`](manifests/wing.sha256) | 2 | [`wing.py`](../scripts/wing.py) | 9-site XY support witness at $g = 0$ (emitted under `--ribbon` and checked against in-tree `J1J2/`) |
| `stone-shore` | [`stone-shore.sha256`](manifests/stone-shore.sha256) | 160 | [`mosaic.py`](../scripts/mosaic.py) | Charge-resolved 13-site mosaic witnesses (`SeaCrest`, `RidgeRoot`, `SlopeRoot`, `HillTip`, `SeaBase`) |
| `stone-stream` | [`stone-stream.sha256`](manifests/stone-stream.sha256) | 128 | [`mosaic.py`](../scripts/mosaic.py) | Mosaic witnesses (`OutTip`, `OutRoot`, `GlenTip`, `GlenRoot`) |
| `stone-bank` | [`stone-bank.sha256`](manifests/stone-bank.sha256) | 96 | [`mosaic.py`](../scripts/mosaic.py) | Mosaic witnesses (`PlainTip`, `PlainRoot`, `Ridge`) |
| `sea-01` | [`sea-01.sha256`](manifests/sea-01.sha256) | 180 | [`diamond.py`](../scripts/diamond.py) | Six intermediate diamond endpoints (`Floe`, `Lake`, `Gulf` tips and roots) |
| `map-index` | [`map-index.sha256`](manifests/map-index.sha256) | 25 | [`mosaic_book.py`](../scripts/mosaic_book.py) | Translation-class dictionary for 4-site expectations |
| `bank-v2` | [`bank-v2.sha256`](manifests/bank-v2.sha256) | 72 | [`mosaic_stencil.py`](../scripts/mosaic_stencil.py) | Shared Fourier filters and skew packets for mosaic endpoints |
| `tape-v2` | [`tape-v2.sha256`](manifests/tape-v2.sha256) | 37 | [`mosaic_balance.py`](../scripts/mosaic_balance.py) | Exact moment-accounting identities for optimized positive matrices |
| `blend-v2` | [`blend-v2.sha256`](manifests/blend-v2.sha256) | 12 | [`blend.py`](../scripts/blend.py) | Ten-segment easy-plane interpolation witnesses (checked against in-tree `J1J2/`) |

Because `stream-xy` (10 files) is a `--ribbon`-only subset of `streams` (40
files) and `wing` (2 files) is regenerated only under `--ribbon`, the three
modes of [`scripts/regenerate.py`](../scripts/regenerate.py) produce **42**
(`--ribbon`), **304** (`--public`), and **1,014** (default full run: `panels`
204 + `streams` 40 + `oval-tip` 30 + `oval-join` 30 + eight `vertices.py`
groups 710, validated in `277.42 s` in the archived run) raw files:

```sh
# 42-file subset sufficient for the 15-theorem XY-interval (ribbon) assembly:
python3 -B scripts/regenerate.py /tmp/j1j2-ribbon-input --ribbon

# 304-file subset sufficient for the 21-theorem easy-plane (public) assembly:
python3 -B scripts/regenerate.py /tmp/j1j2-public-input --public

# Full 1,014-file witness set for the plane (30 targets) and complete (51 targets) assemblies:
python3 -B scripts/regenerate.py /tmp/j1j2-full-input --jobs 3
```

Neither `spin` (23 targets) nor `transition --sharp` (29 targets) requires
running `scripts/regenerate.py`.

## 2. Preparing upstream reference sources from `square-xxz-lean`

Three assemblies (`plane`, `transition --sharp`, and `complete`) additionally
draw pinned Lean modules from the companion unfrustrated formalization
[`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)
(commit `6aba3acc6e205d384d44f62d09d2c8766e296099`, Zenodo:
[`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691)) together
with its generated certificate archive:

* **Companion Git repository:** `https://github.com/takkyu2/square-xxz-lean`
* **Companion Zenodo archive:** `square_xxz_generated_d09fa2c7a.tar.zst`
  (`1,741,313,726` bytes, SHA-256
  `e551a245419c9494da4411cfd7e1b74db4c1b6ecf18b9b802740aa87f51e632a`)

After cloning `square-xxz-lean` and unpacking `square_xxz_generated_d09fa2c7a.tar.zst`
into its root (`zstd -dc square_xxz_generated_d09fa2c7a.tar.zst | tar -xf - --strip-components=2`),
prepare the exact reference tree required for a target assembly using
[`scripts/prepare_reference.py`](../scripts/prepare_reference.py):

```sh
# 6-file reference (XXZ/{Bits,ClusterBits,Count,Grid,Prices,Star}.lean)
# checked against docs/manifests/plane-reference.sha256 (for `plane`):
python3 -B scripts/prepare_reference.py plane /path/to/square-xxz-lean /tmp/ref-plane

# Full directional import closure (for `transition --sharp` and `complete`):
python3 -B scripts/prepare_reference.py direction /path/to/square-xxz-lean /tmp/ref-direction
```

The `spin`, `ribbon`, and `public` assemblies use only the in-tree `XXZ/` and
`XY/` libraries and require no external `square-xxz-lean` checkout.

## 3. Assembling standalone Lake projects

Each command below creates a fresh, self-contained Lake project in an empty
destination directory `$dest` and records every copied file in
`$dest/inventory.sha256`:

```sh
# 1. Compact spectral and scaling package (23 targets; no external witnesses needed):
python3 -B scripts/assemble.py spin "$dest" --scaling --publication

# 2. Strengthened XY-interval package (15 targets; needs --ribbon witnesses only):
python3 -B scripts/assemble.py ribbon "$dest" \
  --streams "$w/streams" --ovals "$w" --compact --publication

# 3. Easy-plane subregion package (21 targets; needs --public witnesses only):
python3 -B scripts/assemble.py public "$dest" \
  --panels "$w/panels" --streams "$w/streams" --ovals "$w" --publication

# 4. Full easy-plane G and U package (30 targets; needs full witnesses + plane reference):
python3 -B scripts/assemble.py plane "$dest" \
  --panels "$w/panels" --streams "$w/streams" --ovals "$w" \
  --vertices "$w/vertices" --compact --reference /tmp/ref-plane --publication

# 5. Sharp anisotropy-transition package (29 targets; needs direction reference only):
python3 -B scripts/assemble.py transition "$dest" \
  --reference /tmp/ref-direction --quantitative --matrix --scaling --sharp --publication

# 6. Complete canonical package (51 targets; needs full witnesses + direction reference):
python3 -B scripts/assemble.py complete "$dest" \
  --panels "$w/panels" --streams "$w/streams" --ovals "$w" \
  --vertices "$w/vertices" --compact --reference /tmp/ref-direction \
  --quantitative --matrix --scaling --publication
```

Once assembled, every generated project is completely self-contained and does
not reference this repository or `square-xxz-lean` during compilation or
verification.
