# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Theorem index](Theorems.md) ·
[Certificates](Certificates.md) · [Verification record](Verification.md)

This guide explains the mathematical architecture of the formalization in
[`J1J2/`](../J1J2/) and how the 51 canonical theorems in
[`Challenge.lean`](../Challenge.lean) (together with the sharpened
`transition --sharp` and `ribbon` extensions) are derived from first principles.

## 1. Sublattice gauge, reflection positivity, and Gaussian domination

On an even periodic square torus $\Lambda_m = (\mathbb{Z}/m\mathbb{Z})^2$
($m = L + 3 \ge 4$ even), let $S_i^+ = S_i^x + i S_i^y$ (`ladder i true`) and
$S_i^- = S_i^x - i S_i^y$ (`ladder i false`) denote the spin-1/2 raising and
lowering operators, with $S_i^z = S_i^+ S_i^- - 1/2$ (`spinZ i`). In the
auxiliary coupling notation $(t, K, g)$ (where physical units $J_1 = 1$ correspond
to $t = 1/2$ and $K = \eta$), rotating every odd-sublattice site by $\pi$ around
the $z$ axis transforms the physical Hamiltonian $H_m(g, \eta)$ into the
sublattice-gauged energy [`energy`](../Challenge.lean#L45), flipping only the
nearest-neighbor transverse sign to $-2t$ while leaving the diagonal exchange
$+g$ unchanged:

$$
\begin{aligned}
E_{\mathrm{gauge}}(\psi)
  &= \sum_{\langle i, j \rangle} \bigl(-2t\thinspace \mathrm{Re}\langle \psi, S_i^+ S_j^- \psi \rangle + K\langle \psi, S_i^z S_j^z \psi \rangle\bigr) \\
  &\quad + g \sum_{\langle\!\langle i, j \rangle\!\rangle} \bigl(+2t\thinspace \mathrm{Re}\langle \psi, S_i^+ S_j^- \psi \rangle + K\langle \psi, S_i^z S_j^z \psi \rangle\bigr).
\end{aligned}
$$

Across any reflection plane bisecting horizontal or vertical bonds, the two
diagonal bonds crossing each elementary plaquette pair symmetrically across
the cut ([`J1J2/Boundary.lean`](../J1J2/Boundary.lean#L26),
[`J1J2/FullFee.lean`](../J1J2/FullFee.lean#L76)). For the transverse source
in Marshall coordinates, the diagonal cross-coupling carries sign $-g$, while
for the longitudinal $S^z$ channel, conjugating by the alternating sign along
the cut produces the same reduction of the axial stiffness from $1$ to $1 - 2g$.
Iterating reflection-positivity reflections over all planes yields the
simultaneous zero-temperature Gaussian domination inequality for $0 \le g \le 1/2$
([`J1J2/Dominate.lean`](../J1J2/Dominate.lean#L106), exposed as
[`finite_gaussian`](../Challenge.lean#L166)): for every normalized state $\psi$,
there exists a normalized state $\phi$ with

$$
E_{\mathrm{gauge}}(\phi) + (1 - 2g) \sum_{\langle i, j \rangle}
  \left[t (x_i - x_j)^2 + \frac{K}{2} (z_i + z_j)^2\right]
  \le E_{\mathrm{gauge}}(\psi),
$$

where $x_i = \mathrm{Re}\langle \psi, S_i^+ \psi \rangle = \langle \psi, S_i^x \psi \rangle$
and $z_i = \langle \psi, S_i^z \psi \rangle$. Crucially, no reality or sign
assumption on the wavefunction amplitudes is required.

## 2. Real-space infrared bound, Bragg weights, and finite-torus limits

Passing from finite-box Gaussian domination to infinite-volume translation-invariant
minimizers gives a uniform real-space infrared inequality valid for arbitrary
finitely supported real test functions and for both transverse and longitudinal
polarizations ([`J1J2/Infrared.lean`](../J1J2/Infrared.lean#L87)). Using the
infrared bound, window-average errors for the staggered Bragg amplitudes decay
inversely in the window side length ([`J1J2/Atoms.lean`](../J1J2/Atoms.lean#L76)),
which prevents weight from escaping to nonzero momentum along converging
sequences of minimizing states even when the couplings $(t_n, K_n, g_n)$ vary
simultaneously with $g < 1/2$ ([`J1J2/Bragg.lean`](../J1J2/Bragg.lean#L33),
exposed as [`bragg_stability`](../Challenge.lean#L181)).

On finite even tori with $t > 0$, $K \ge 0$, and $0 \le g < 1/2$, the strictly
positive residual stiffness $1 - 2g > 0$ forces every normalized ground state
to have full Schmidt rank across every axis cut
([`J1J2/Schmidt.lean`](../J1J2/Schmidt.lean#L48)), implying uniqueness up to a
global phase ([`finite_unique`](../Challenge.lean#L237)). Uniqueness enforces
$U(1)$ spin-rotation symmetry around the $z$ axis on every finite even torus,
so every local weak limit (`Periodic`) is automatically a translation-invariant
minimizer with equal transverse Bragg weights $b_X = b_Y$, and finite-torus
squared staggered spin averages converge directly to $(b_X, b_Y, b_Z)$
([`J1J2/TorusLimit.lean`](../J1J2/TorusLimit.lean#L65),
[`J1J2/TorusWindow.lean`](../J1J2/TorusWindow.lean#L142), exposed as
[`periodic_ground`](../Challenge.lean#L248) and
[`magnetization_limit`](../Challenge.lean#L275)). By contrast,
[`J1J2/ZeroX.lean`](../J1J2/ZeroX.lean#L76) constructs an extremal `Ground`
state polarized away from $x$ ($b_X = 0$) at every coupling
([`zero_x`](../Challenge.lean#L190)).

## 3. Variational slopes, unfrustrated calibration, and the anisotropy cusp

For any real $g$ and $\eta$, let
$\mathcal{G}(g, \eta) = \lbrace \omega : \mathrm{Ground}(1/2, \eta, g, \omega) \rbrace$
denote the set of translation-invariant energy-density minimizers. The physical
per-site energy is affine in $\eta$ with slope given by the longitudinal bond
energy density $B_z(g, \omega) = \mathrm{zRate}(g, \omega) = \mathrm{physical}(0, 1, g, \omega)$.
Hence $e(g, \eta)$ is concave in $\eta$, and its left and right derivatives at
every $\eta$ are attained as the maximum and minimum of $B_z(g, \omega)$ over
the weak-* compact set $\mathcal{G}(g, \eta)$
([`J1J2/Slopes.lean`](../J1J2/Slopes.lean#L111), exposed as
[`envelope`](../Challenge.lean#L201) and
[`slope_criterion`](../Challenge.lean#L525)):

$$
\partial_\eta^- e(g, 1) - \partial_\eta^+ e(g, 1)
  = \max_{\omega \in \mathcal{G}(g, 1)} B_z(g, \omega)
    - \min_{\omega \in \mathcal{G}(g, 1)} B_z(g, \omega).
$$

At the unfrustrated isotropic point $(g = 0, \eta = 1)$, $SO(3)$ spin-rotation
invariance and the exact isotropic Néel-sphere structure from the companion
library `square-xxz-lean` calibrate $B_z(0, \omega)$ affinely against $b_Z(\omega)$
across the entire isotropic minimizing face $\mathcal{G}(0, 1)$
([`J1J2/ReferencePoint.lean`](../J1J2/ReferencePoint.lean#L86)):

$$
3 B_z(0, \omega) - e(0, 1) = D \bigl(R - 3 b_Z(\omega)\bigr),
\qquad R = b_X(\omega) + b_Y(\omega) + b_Z(\omega) \ge \frac{81}{10000},
\qquad D > 0.
$$

Because aligned states achieve both $b_Z = 0$ and $b_Z = R$, the unfrustrated
derivative jump equals $D R > 0$. Weak-* compactness of the graph of
minimizing states together with Bragg-weight continuity
([`J1J2/CuspGap.lean`](../J1J2/CuspGap.lean#L71),
[`J1J2/Stability.lean`](../J1J2/Stability.lean#L37)) transfers both the
derivative jump and uniform order bounds onto a common positive interval
$0 \le g \le c$. Rescaling the easy-axis Hamiltonian by $1/\eta$ incorporates
the Ising limit $\eta \to \infty$ into a compact interval, yielding a single
frustration radius $c > 0$ valid simultaneously across the entire half-line
$\eta \ge 0$ ([`uniform_transition`](../Challenge.lean#L459)).

### Quantitative lower bounds on the derivative jump

To replace the existential $D > 0$ by an explicit rational lower bound on
$\mathrm{jump}(0) = D R$ (and hence $\mathrm{jump}(g) \ge \mathrm{jump}(0)/2$
for $0 \le g \le c$), the proof converts the nonvanishing isotropic Bragg sum
$R \ge 81/10000$ into a positive nearest-neighbor bond bonus via short-time
imaginary-time propagation in the unfrustrated isotropic ground state:

1. **Canonical 51-theorem bound ($2^{-15144}$ / $2^{-15145}$).**
   [`J1J2/CuspAverage.lean`](../J1J2/CuspAverage.lean#L62),
   [`J1J2/CuspTransport.lean`](../J1J2/CuspTransport.lean#L25), and
   [`J1J2/CuspEffective.lean`](../J1J2/CuspEffective.lean#L35) locate a site
   within taxicab ($\ell^1$) distance $370$ carrying charge-two signal exceeding
   $1/30000 \ge 2^{-15}$ and propagate it back to a nearest-neighbor bond in at
   most $369$ axial steps, losing a factor of $2^{-41}$ per step:
   $15 + 41 \times 369 = 15144$, giving $\mathrm{jump}(0) \ge 2^{-15144}$ and
   $\mathrm{jump}(g) \ge 2^{-15145}$ ([`explicit_jump`](../Challenge.lean#L470),
   [`quantitative_transition`](../Challenge.lean#L484)).
2. **Sharpened rotated-window bound ($2^{-3830}$ / $2^{-3831}$).**
   [`J1J2/SlantAverage.lean`](../J1J2/SlantAverage.lean#L66),
   [`J1J2/SlantBudget.lean`](../J1J2/SlantBudget.lean#L54), and
   [`J1J2/SlantConclusion.lean`](../J1J2/SlantConclusion.lean#L20) use a
   rotated diagonal window and sharper Taylor remainder control to locate a
   signal exceeding $2^{-14}$ within taxicab distance $107$ (whenever the
   nearest-neighbor bonus is at most $1/10000$) and transport it in at most
   $106$ steps at cost $2^{-36}$ per step: $14 + 36 \times 106 = 3830$, giving
   $\mathrm{jump}(0) \ge 2^{-3830}$ and $\mathrm{jump}(g) \ge 2^{-3831}$
   (exposed in the `transition --sharp` assembly via
   [`scripts/sharp_targets.py`](../scripts/sharp_targets.py)).

## 4. Spectral finite-volume estimates and joint scaling limits

[`J1J2/SpinHamiltonian.lean`](../J1J2/SpinHamiltonian.lean#L47) identifies the
variational functional `torusEnergy` with the Hermitian matrix expectation
$\mathrm{Re}\langle \psi, H_m(g, \eta)\psi \rangle$ on the full $2^{m^2}$-dimensional
spin space, establishing that `TorusGround` states are precisely normalized
eigenvectors for the least eigenvalue `lowest L g η` with ground-state energy
density $e_m(g, \eta) = \mathrm{densityL}(L, g, \eta) = \mathrm{lowest}(L, g, \eta) / m^2$
([`ground_spectrum`](../Challenge.lean#L502)). By spin-axis permutation
symmetry and uniqueness of the finite even-torus ground vector at $\eta = 1$
($0 \le g < 1/2$), the Hellmann–Feynman derivative of $e_m(g, \eta)$ at
$\eta = 1$ equals $e_m(g, 1)/3$ identically, converging to $e(g, 1)/3$ as
$m \to \infty$ ([`J1J2/SpinSweep.lean`](../J1J2/SpinSweep.lean#L59), exposed as
[`spectral_slopes`](../Challenge.lean#L517)).

Tiling $\mathbb{Z}^2$ by $m \times m$ periodic cells bounds the boundary seam
mismatch in both directions ([`J1J2/SurfacePrice.lean`](../J1J2/SurfacePrice.lean#L56)):

$$
\lvert e_m(g, \eta) - e(g, \eta) \rvert \le \frac{(1 + \lvert \eta \rvert)(4 + 8\lvert g \rvert)}{m}.
$$

Writing $B_z^{(m)}(g, \psi) = \mathrm{longitudinal}(g, \psi) = \mathrm{torusEnergy}(0, 1, g, \psi)/m^2$
for the per-site longitudinal bond energy on $\Lambda_m$, combining this surface
bound with concavity of $e(g, \cdot)$ and the finite-box variational principle
for normalized `TorusGround` states $\psi_{1-d}$ at $\eta = 1 - d$ and
$\psi_{1+d}$ at $\eta = 1 + d$ ($0 < d \le 1$) gives
([`J1J2/SurfaceSecants.lean`](../J1J2/SurfaceSecants.lean#L71), exposed as
[`resolved_gap`](../Challenge.lean#L540)):

$$
\mathrm{jump}(g) - \frac{8(4 + 8\lvert g \rvert)}{m d}
  \le \frac{e_m(g, 1) - e_m(g, 1 - d)}{d} - \frac{e_m(g, 1 + d) - e_m(g, 1)}{d}
  \le B_z^{(m)}(g, \psi_{1-d}) - B_z^{(m)}(g, \psi_{1+d}).
$$

Whenever $d \to 0$ and $m d \to \infty$ simultaneously, the surface error
$O(1/(md))$ vanishes and both the finite secants and ground-state longitudinal
bond energies recover the thermodynamic one-sided derivatives at fixed
$0 \le g < 1/2$ ([`slope_limits`](../Challenge.lean#L562)). In the sharp
assembly, the explicit condition $2^{-3831} m d \ge 96$ guarantees resolution
of at least $2^{-3832}$ (`finite_resolution`). Allowing $g \to 0$
simultaneously at any rate forces convergence of the finite-volume squared
staggered spin triples to $(R/2, R/2, 0)$ at $1 - d$, $(R/3, R/3, R/3)$ at $1$,
and $(0, 0, R)$ at $1 + d$
([`J1J2/SurfaceTriplet.lean`](../J1J2/SurfaceTriplet.lean#L25), exposed as
[`three_limits`](../Challenge.lean#L575)).

## 5. Explicit easy-plane region $G(\eta) \le U(\eta)$ and XY strengthening

To certify explicit quantitative values of $g$ across the easy plane
$0 \le \eta \le 19/25$ without invoking the large unfrustrated isotropic
cluster certificates near $\eta = 1$ (drawing only the six lightweight pinned
`XXZ/` files in [`docs/manifests/plane-reference.sha256`](manifests/plane-reference.sha256)),
the proof pairs three kernel-checked finite-cluster ingredients:

1. **Reflected width-4 infinite-strip trial states** ([`strip_bound`](../Challenge.lean#L299),
   generated by [`scripts/seam.py`](../scripts/seam.py)), giving exact affine
   lower bounds on $-e(g, \eta)$ across $(g, \eta)$.
2. **Charge-resolved reflected Gram and mosaic certificates** on 12-site cross
   and 13-site diamond windows (generated by [`scripts/crown.py`](../scripts/crown.py),
   [`scripts/diamond.py`](../scripts/diamond.py), and
   [`scripts/mosaic.py`](../scripts/mosaic.py)), controlling the short-distance
   correlations entering the infrared numerator and Fourier filter weights.
3. **Piecewise-affine endpoint interpolation across 20 endpoints**
   ([`J1J2/BlendOrder.lean`](../J1J2/BlendOrder.lean#L51),
   [`J1J2/BlendCurve.lean`](../J1J2/BlendCurve.lean#L34)), connecting the ten
   anisotropy knots from $\eta = 0$ ($G(0) = 61/200$) to $\eta = 19/25$
   ($G(19/25) = 1/500$) and enclosing $G(\eta)$ inside the concave five-facet
   envelope $U(\eta)$ with uniform order bound $b_X + b_Y \ge 2/5000$
   (`Ground`) and $b_X = b_Y \ge 1/5000$ (`Periodic`).

For the dedicated XY rectangle $0 \le \eta \le 1/2000$ and
$0 \le g \le 61/200$, [`J1J2/WingProof.lean`](../J1J2/WingProof.lean#L62)
combines a 9-site support estimate at $g = 0$ with a 13-site diamond estimate
at $g = 61/200$, and [`J1J2/RibbonJoin.lean`](../J1J2/RibbonJoin.lean#L57)
interpolates the reciprocals of the two variational energy multipliers (using
strict convexity of the scalar infrared cost) to lift the lower bound from
$1/5000$ to $r(\eta) = \mathrm{floorXY}(\eta) = 0.00115 - 1.7\eta \ge 3/10000$
($r(0) = 23/20000$), proved across `Ground`, `Periodic`, and uniform
finite-torus eigenvectors in
[`J1J2/RibbonOrder.lean`](../J1J2/RibbonOrder.lean#L65) and
[`J1J2/RibbonBoxes.lean`](../J1J2/RibbonBoxes.lean#L25)
(uniform finite-box threshold at [`J1J2/RibbonBoxes.lean`](../J1J2/RibbonBoxes.lean#L68)).
