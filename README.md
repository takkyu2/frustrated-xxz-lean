# Néel Order and the First-Order Anisotropy Transition in the Square-Lattice Spin-1/2 J₁–J₂ XXZ Model

[Independent specification](Challenge.lean) · [Proof entry point](Solution.lean) ·
[Theorem index](docs/Theorems.md) · [Proof guide](docs/Proof.md) ·
[Certificates](docs/Certificates.md) · [Verification record](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

This Lean 4.36.0 / Mathlib v4.36.0 formalization establishes ground-state Néel
long-range order, the first-order anisotropy transition across the isotropic
Heisenberg line $\eta = 1$, explicit easy-plane order regions up to
$g = J_2 / J_1 = 61 / 200$, and joint finite-volume scaling limits for the
zero-temperature, zero-field spin-1/2 frustrated $J_1\text{–}J_2$ XXZ
antiferromagnet on the two-dimensional square lattice. The canonical
specification [`Challenge.lean`](Challenge.lean) and proof entry point
[`Solution.lean`](Solution.lean) expose **51 public theorems** in the `J1J2`
namespace (verified by the standard Lean 4.36.0 kernel in a 20,119-module
standalone assembly), and the same source repository also assembles specialized
verified packages—including a **29-theorem sharp-transition package** that
tightens the unconditional anisotropy derivative jump from $2^{-15145}$ to
$2^{-3831}$ and gives an explicit finite-volume resolution criterion, and a
**15-theorem XY-interval package** strengthening the transverse Bragg weight to
$23/20000$ at $\eta = 0$ and independently accepted by both Lean's default
kernel and `con-ron`.

## Model and limit conventions

We consider one spin-1/2 degree of freedom per site of $\mathbb{Z}^2$ with
physical spin operators $S_i^\alpha = \sigma_i^\alpha / 2$
($\alpha \in \lbrace x, y, z \rbrace$), nearest-neighbor antiferromagnetic
exchange $J_1 = 1$, diagonal exchange ratio $g = J_2 / J_1$, and exchange
anisotropy $\eta \ge 0$. Defining the bond operator

$$
h_{ij}(\eta) = S_i^x S_j^x + S_i^y S_j^y + \eta\thinspace S_i^z S_j^z,
$$

the physical Hamiltonian on a periodic square torus $\Lambda_m = (\mathbb{Z}/m\mathbb{Z})^2$
of side length $m = L + 3$ ($L \in \mathbb{N}$, volume $V = m^2$) counts each
nearest-neighbor bond and each of the two diagonals of every elementary
plaquette once:

$$
H_m(g, \eta) = \sum_{\langle i, j \rangle} h_{ij}(\eta)
             + g \sum_{\langle\!\langle i, j \rangle\!\rangle} h_{ij}(\eta).
$$

In the specification [`Challenge.lean`](Challenge.lean), the auxiliary parameter
convention uses $2t = 1$ ($t = 1/2$) and $K = \eta$. Applying a $\pi$ rotation
around the $z$ axis on one sublattice of an even torus flips only the
nearest-neighbor transverse sign; [`energy`](Challenge.lean#L45) records this
sublattice-gauged finite-volume energy, whereas [`physical`](Challenge.lean#L73),
[`torusEnergy`](Challenge.lean#L103), and the full spin-space operator
[`hamiltonian`](Challenge.lean#L146) use the original physical spin axes.

* **Variational infinite-volume ground states (`Ground`).** A state $\omega$
  assigns complex expectations to finite spin words; [`TI`](Challenge.lean#L61)
  requires translation invariance and requires every finite-support restriction
  to belong to the closed convex hull of normalized vector states.
  [`Ground`](Challenge.lean#L76) selects `TI` states minimizing the physical
  per-site energy, with minimum value $e(g, \eta) = \mathrm{energyDensity}(g, \eta)$.
  No purity, ergodicity, or transverse component equality is imposed on
  arbitrary `Ground` states.
* **Periodic finite-volume limits (`Periodic`).** [`TorusGround`](Challenge.lean#L105)
  identifies normalized minimizers of `torusEnergy` (equivalently, least-eigenvalue
  eigenvectors of `hamiltonian`, proved in [`ground_spectrum`](Challenge.lean#L502)).
  [`Periodic`](Challenge.lean#L107) denotes any local weak limit along a diverging
  sequence of even periodic tori ($m = L + 3$ even).
* **Bragg weights and staggered spin averages.** [`bX`](Challenge.lean#L98),
  [`bY`](Challenge.lean#L99), and [`bZ`](Challenge.lean#L100) are defined as
  infima over nonempty finite windows of normalized double averages of the
  staggered spin-1/2 correlations at wavevector $(\pi, \pi)$. On finite tori,
  [`staggeredSq`](Challenge.lean#L118) measures the normalized squared norm
  $\lVert m^{-2} \sum_i (-1)^{i_1 + i_2} S_i^\alpha \psi \rVert^2$.
* **Order of limits at $\eta = 1$.** One-sided derivatives
  [`leftRate`](Challenge.lean#L138), $\partial_\eta^- e(g, 1)$, and
  [`rightRate`](Challenge.lean#L139), $\partial_\eta^+ e(g, 1)$, and their jump
  $\mathrm{jump}(g) = \partial_\eta^- e(g, 1) - \partial_\eta^+ e(g, 1)$ are
  taken *after* the infinite-volume limit at fixed $g$. Differentiating the
  finite-torus ground-state energy density $e_m(g, \eta) = \mathrm{densityL}(L, g, \eta)$
  at $\eta = 1$ *before* taking $m \to \infty$ instead yields $e(g, 1) / 3$
  ([`smooth_boxes`](Challenge.lean#L439), [`spectral_slopes`](Challenge.lean#L517)).

## Summary of verified results

All 51 canonical declarations in [`Challenge.lean`](Challenge.lean) and all
enhanced targets assembled from [`scripts/sharp_targets.py`](scripts/sharp_targets.py)
and [`scripts/ribbon_targets.py`](scripts/ribbon_targets.py) live in the `J1J2`
namespace.

| Regime / topic | Verified conclusion | Key declarations |
| --- | --- | --- |
| Reflection positivity and Gaussian domination | Simultaneous transverse and longitudinal Gaussian domination on even tori for $0 \le g \le 1/2$, with residual stiffness coefficient $1 - 2g$; uniqueness up to phase of finite even-torus ground vectors for $0 \le g < 1/2$. | [`finite_gaussian`](Challenge.lean#L166) · [`finite_unique`](Challenge.lean#L237) |
| Spectral ground energy and thermodynamic limits | `hamiltonian` is Hermitian, its least eigenvalue is attained and coincides with `TorusGround`, its per-site density $e_m(g, \eta)$ converges along all even tori to $e(g, \eta)$ with surface error $\lvert e_m(g, \eta) - e(g, \eta) \rvert \le (1 + \lvert \eta \rvert)(4 + 8\lvert g \rvert)/m$, and Bragg weights are continuous along converging sequences of minimizing states. | [`matrix_energy`](Challenge.lean#L495) · [`ground_spectrum`](Challenge.lean#L502) · [`surface_error`](Challenge.lean#L534) · [`bragg_stability`](Challenge.lean#L181) · [`magnetization_limit`](Challenge.lean#L275) |
| Variational slope criterion (arbitrary $g \in \mathbb{R}$) | The one-sided derivatives at $\eta = 1$ are attained by minimizing states; $\mathrm{jump}(g)$ equals the maximum difference of longitudinal bond energy densities $B_z(g, \omega) = \mathrm{zRate}(g, \omega)$ among isotropic minimizers; $e(g, \cdot)$ is differentiable at $\eta = 1$ iff $B_z(g, \omega) = e(g, 1)/3$ for every isotropic minimizer. | [`envelope`](Challenge.lean#L201) · [`slope_criterion`](Challenge.lean#L525) |
| Uniform persistence and anisotropy cusp ($0 \le g \le c$, all $\eta \ge 0$) | There exists $0 < c \le 1/4$ such that simultaneously for all $0 \le g \le c$ and every `Ground` state: $b_X + b_Y \ge 1/2000$ ($0 \le \eta < 1$), $b_X + b_Y + b_Z \ge 1/2000$ ($\eta = 1$), and $b_Z \ge 1/4000$ ($\eta > 1$), with $\mathrm{jump}(g) \ge 2^{-15145}$ ($\mathrm{jump}(0) \ge 2^{-15144}$), non-differentiability at $\eta = 1$, and strict separation from the finite-volume derivative limit $e(g, 1)/3$. | [`isotropic_floor`](Challenge.lean#L381) · [`uniform_transition`](Challenge.lean#L459) · [`explicit_jump`](Challenge.lean#L470) · [`quantitative_transition`](Challenge.lean#L484) · [`aligned_gap`](Challenge.lean#L409) · [`selection`](Challenge.lean#L426) |
| Sharp jump bound and finite resolution (`transition --sharp`) | Tightens the unconditional derivative jump to $\mathrm{jump}(g) \ge 2^{-3831}$ ($\mathrm{jump}(0) \ge 2^{-3830}$) via rotated windows (106 transport steps), and proves that $2^{-3831} m d \ge 96$ ($0 < d \le 1$) guarantees both finite secant differences and ground-state longitudinal energy differences $\ge 2^{-3832}$. | [`sharp_targets.py`](scripts/sharp_targets.py) (`finite_resolution`) · [`SlantConclusion.lean`](J1J2/SlantConclusion.lean#L20) |
| Joint finite-volume scaling limits ($d \to 0,\ m d \to \infty$) | At fixed $0 \le g < 1/2$, finite secant slopes across $1 - d, 1, 1 + d$ and ground-state longitudinal energies recover $\partial_\eta^\pm e(g, 1)$. If $g \to 0$ simultaneously at any rate, finite squared staggered spin averages at $\eta = 1 - d, 1, 1 + d$ converge to $(R/2, R/2, 0)$, $(R/3, R/3, R/3)$, and $(0, 0, R)$ with $R \ge 81/10000$. | [`resolved_gap`](Challenge.lean#L540) · [`scaling_witness`](Challenge.lean#L551) · [`slope_limits`](Challenge.lean#L562) · [`three_limits`](Challenge.lean#L575) |
| Explicit easy-plane region ($0 \le \eta \le 19/25$) | On the closed region $0 \le \eta \le 19/25$, $0 \le g \le U(\eta)$ (where $U$ is continuous and concave and lies above the ten-knot piecewise-linear curve $G(\eta)$ below), every `Ground` state obeys $b_X + b_Y \ge 2/5000$, every `Periodic` limit obeys $b_X = b_Y \ge 1/5000$, and finite even-torus ground states satisfy a region-uniform size threshold and $\liminf \ge 1/5000$. | [`continuous_region`](Challenge.lean#L326) · [`knots`](Challenge.lean#L329) · [`inclusion`](Challenge.lean#L335) · [`region_order`](Challenge.lean#L341) · [`periodic_region`](Challenge.lean#L346) · [`full_G`](Challenge.lean#L352) · [`uniform_region`](Challenge.lean#L358) · [`torus_liminf`](Challenge.lean#L366) |
| Strengthened XY rectangle (`ribbon` package) | Throughout $0 \le \eta \le 1/2000$ and $0 \le g \le 61/200$, strengthens $1/5000$ to $r(\eta) = \mathrm{floorXY}(\eta) = 0.00115 - 1.7\eta \ge 3/10000$ ($b_X + b_Y \ge 2 r(\eta)$ for all `Ground` states, $b_X = b_Y \ge r(\eta)$ for all `Periodic` limits, and uniform finite-box bounds); at $\eta = 0$, $r(0) = 23/20000$, alongside a `Ground` witness with $b_X = 0$ and $b_Y \ge 23/10000$. | [`xy_tip`](Challenge.lean#L375) · [`ribbon_targets.py`](scripts/ribbon_targets.py) (`transverse_order`, `transverse_periodic`, `transverse_boxes`, `xy_interval`) · [`RibbonBoxes.lean`](J1J2/RibbonBoxes.lean#L25) |

The ten interpolation knots defining [`G`](Challenge.lean#L123) (with [`U`](Challenge.lean#L134)
satisfying $1/500 \le G(\eta) \le U(\eta) \le 61/200$ across $[0, 19/25]$) are:

| $\eta$ | $0$ | $1/4$ | $1/2$ | $3/5$ | $2/3$ | $7/10$ | $18/25$ | $37/50$ | $3/4$ | $19/25$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $G(\eta)$ | $61/200$ | $9/40$ | $7/50$ | $1/10$ | $3/50$ | $1/25$ | $1/40$ | $3/200$ | $1/160$ | $1/500$ |

### Scope and explicit non-claims

To keep all formal claims exact, note what is **not** asserted here:

1. **Existential coupling radius $c$.** The uniform frustration radius $c > 0$
   in `uniform_transition`, `explicit_jump`, `quantitative_transition`, and
   `finite_resolution` is existential rather than numerically evaluated; the
   explicit coupling bound $g \le 61/200$ holds across the XY rectangle
   $0 \le \eta \le 1/2000$ (including the XY endpoint $\eta = 0$), while
   $G(\eta)$ and $U(\eta)$ decrease to $1/500$ at $\eta = 19/25$.
2. **Complementary components at fixed positive $g$.** No vanishing of $b_Z$ on
   the easy plane or of $b_X + b_Y$ on the easy axis is claimed at fixed
   positive $g > 0$ (vanishing is proved in the joint limit $g \to 0$ in
   [`selection`](Challenge.lean#L426) and [`three_limits`](Challenge.lean#L575)).
3. **Component symmetry of arbitrary minimizers.** Equality $b_X = b_Y$ is
   proved for local limits of even periodic ground states (`Periodic`), not for
   arbitrary `Ground` states; [`zero_x`](Challenge.lean#L190) constructs a
   `Ground` state with $b_X = 0$ at every coupling.
4. **Phase boundary location.** The curves $G(\eta)$ and $U(\eta)$ are
   certified sufficient conditions for Néel order, not estimates of the exact
   quantum phase boundary as $g$ increases.

## Repository layout and assembly architecture

Because the largest assembled closures exceed Git hosting limits (the full
51-theorem closure spans **20,119 Lean modules** and **2.59 GB** uncompressed),
this repository stores the compact handwritten sources, seed tables,
certificate generators, and SHA-256 manifests (**1,303 files, 9.60 MiB**), and
assembles self-contained standalone Lake projects on demand via
[`scripts/assemble.py`](scripts/assemble.py). **Because the large generated
witnesses and upstream `square-xxz-lean` certificate modules are omitted from
Git tracking, do not run `lake build Solution` directly at this repository
root; assemble a standalone Lake project first using `scripts/assemble.py`.**

- [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean),
  [`Axioms.lean`](Axioms.lean), [`comparator.json`](comparator.json) — canonical
  51-theorem specification (588 lines, 31,295 bytes, importing only `Mathlib`),
  proof entry point, axiom audit, and Palomar-format comparator configuration.
- [`J1J2/`](J1J2/) — 428 handwritten Lean modules developing the frustrated
  $J_1\text{–}J_2$ reflection-positivity, infrared, spectral, scaling, rotated-window,
  and easy-plane certificate machinery.
- [`XXZ/`](XXZ/) and [`XY/`](XY/) — 734 and 35 Lean modules adapted from the
  companion unfrustrated formalization
  [`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)
  (sufficient by themselves for the `spin`, `ribbon`, and `public` assemblies).
- [`scripts/`](scripts/) — deterministic witness regenerator
  ([`regenerate.py`](scripts/regenerate.py)), upstream reference builder
  ([`prepare_reference.py`](scripts/prepare_reference.py)), standalone project
  assembler ([`assemble.py`](scripts/assemble.py)), interface consistency checker
  ([`catalogue.py`](scripts/catalogue.py)), surface and axiom diagnostics
  ([`surface.py`](scripts/surface.py), [`Interface.lean`](scripts/Interface.lean),
  [`Trace.lean`](scripts/Trace.lean)), batch verifier
  ([`verify_batch.py`](scripts/verify_batch.py)), dual-kernel replay harnesses
  ([`compare.sh`](scripts/compare.sh), [`dual.py`](scripts/dual.py)), and seed
  tables under `strip-seeds/`, `diamond-seeds/`, `mosaic-seeds/`, and `standard/`.
- [`docs/`](docs/) — ordered theorem index ([`Theorems.md`](docs/Theorems.md)),
  mathematical proof roadmap ([`Proof.md`](docs/Proof.md)), certificate
  regeneration and upstream archive guide ([`Certificates.md`](docs/Certificates.md)),
  archived verification records ([`Verification.md`](docs/Verification.md)), and
  15 SHA-256 witness manifests under [`docs/manifests/`](docs/manifests/).
- [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff),
  [`LICENSE`](LICENSE) — Palomar-aligned metadata (`v0.4` schema, written in
  the JSON subset of YAML so both YAML parsers and `scripts/surface.py` read it
  directly), CFF 1.2.0 citation metadata, and verbatim SPDX Apache-2.0 license.

## Verification summary

All six standalone assemblies were verified on x86-64 Linux with pinned Lean
`v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `v4.36.0`
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), checking every local logical
declaration and confirming dependence exclusively on
`[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders outside
`Challenge.lean` and zero `native_decide`:

| Assembly | Targets / defs | Solution modules | Checkout size | Kernel verification |
| --- | ---: | ---: | ---: | --- |
| `complete` (canonical root) | 51 / 60 | 20,117 | 2,592,213,254 B | Standard Lean 4.36.0 (358,457 logical decls; 385,529.83 CPU s; peak RSS 46.50 GiB) |
| `transition --sharp` ($2^{-3831}$ + `finite_resolution`) | 29 / 58 | 18,867 | 2,192,702,583 B | Standard Lean 4.36.0 (319,443 logical decls; 309,367.25 CPU s; peak RSS 46.50 GiB) |
| `plane` (full $G$ and $U$) | 30 / 50 | 2,080 | 406,562,322 B | Standard Lean 4.36.0 (54,682 logical decls; independent Lake build) |
| `public` (compact easy-plane subregion) | 21 / 48 | 1,315 | 66,053,765 B | Dual-kernel Lake Comparator (27,677 logical decls; Lean default + `con-ron` 92,090 decls, 20,598 s wall time) |
| `spin` (spectral & scaling core) | 23 / 58 | 752 | 3,511,022 B | Dual-kernel replay on identical export (13,493 batch / 13,704 Lake logical decls; Lean 198.41 s + `con-ron` 25.68 s, 74,867 decls) |
| `ribbon` (strengthened XY rectangle) | 15 / 54 | 964 | 13,936,138 B | Dual-kernel replay on identical export (19,266 batch / 19,490 Lake logical decls; Lean 3,810.85 s + `con-ron` 1,260.70 s, 60,319 decls) |

Because the full 51-theorem and 29-theorem assemblies exceed the 500 MiB
Palomar checkout limit (and even an isotropic-only export reaches 1.15 GB and
exhausts a 32 GiB RAM cgroup under both `con-ron` and single-process Lean
export replay), the full theorem set is verified via the standard Lean kernel
and is not submitted to the Palomar Registry. Full build parameters, SHA-256
digests, and reproduction commands for all six assemblies are documented in
[`docs/Verification.md`](docs/Verification.md) and
[`docs/Certificates.md`](docs/Certificates.md).

## Quick reproduction overview

1. **Verify the canonical interface locally (no Lean build needed):**
   ```sh
   python3 -B -c "from pathlib import Path; import sys; sys.path.insert(0, 'scripts'); import catalogue; catalogue.load(Path('.'))"
   ```
2. **Regenerate integer certificates** (requires Python 3 and NumPy; pass
   `--ribbon` for the 42-file XY subset, `--public` for the 304-file easy-plane
   subset, or omit both for all 1,014 raw witnesses):
   ```sh
   python3 -B scripts/regenerate.py /tmp/j1j2-witnesses --ribbon
   ```
3. **Assemble a standalone Lean project** (for example, the 15-theorem `ribbon`
   or 23-theorem `spin` packages, which require no external archive):
   ```sh
   python3 -B scripts/assemble.py ribbon /tmp/j1j2-ribbon \
     --streams /tmp/j1j2-witnesses/streams --ovals /tmp/j1j2-witnesses \
     --compact --publication
   ```
   For the larger `plane`, `transition --sharp`, and `complete` assemblies,
   first prepare the upstream reference directory from
   [`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean) and
   its Zenodo archive (`10.5281/zenodo.25539691`) using
   [`scripts/prepare_reference.py`](scripts/prepare_reference.py) as detailed in
   [`docs/Certificates.md`](docs/Certificates.md).

## Provenance and licensing

Authored and maintained by Kou Misaki (Sakana AI,
[ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)), and
released under the [Apache License 2.0](LICENSE). Under the author's research
direction and specification review, the formal proofs, certificate generators,
and verification scripts were developed with OpenAI Codex on Lean 4.36.0 and
Mathlib v4.36.0. Upstream unfrustrated XXZ modules are reused from
[`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)
(Zenodo: [`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691)),
and [`scripts/Interface.lean`](scripts/Interface.lean) adapts the interface
audit from
[`takkyu2/cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
(Zenodo: [`10.5281/zenodo.25576090`](https://doi.org/10.5281/zenodo.25576090)).
