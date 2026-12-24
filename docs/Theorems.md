# Public Theorem Index

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Proof guide](Proof.md) ·
[Certificates](Certificates.md) · [Verification record](Verification.md)

This index lists all **51 canonical public theorems** in the exact order of
[`comparator.json`](../comparator.json) under the `J1J2` namespace, followed by
the additional declarations exposed by the specialized `transition --sharp`,
`ribbon`, and `spin` assemblies. Throughout, $J_1 = 1$, $g = J_2 / J_1$,
$\eta \ge 0$ is the longitudinal anisotropy, $m = L + 3$ is the physical torus
side length, $e(g, \eta) = \mathrm{energyDensity}(g, \eta)$,
$e_m(g, \eta) = \mathrm{densityL}(L, g, \eta)$, and
$B_z(g, \omega) = \mathrm{zRate}(g, \omega)$.

## 1. Reflection positivity, limits, and basic order bounds (Theorems 1–17)

| # | Public theorem | Summary | Links |
| ---: | --- | --- | --- |
| 1 | [`finite_gaussian`](../Challenge.lean#L166) | Simultaneous transverse and longitudinal Gaussian domination on even tori for $0 \le g \le 1/2$ with stiffness factor $1 - 2g$. | [Solution](../Solution.lean#L175) · [Axioms](../Axioms.lean#L5) |
| 2 | [`box_limit`](../Challenge.lean#L174) | Convergence of the finite-torus minimal energy per site `boxMin g η L` to `energyDensity g η` as $L \to \infty$. | [Solution](../Solution.lean#L183) · [Axioms](../Axioms.lean#L6) |
| 3 | [`bragg_stability`](../Challenge.lean#L181) | Stability of `Ground` and continuity of $b_X + b_Y$ (for $t > 0$) and $b_Z$ (for $K > 0$) along converging minimizing sequences with $g < 1/2$. | [Solution](../Solution.lean#L190) · [Axioms](../Axioms.lean#L7) |
| 4 | [`zero_x`](../Challenge.lean#L190) | Existence of a translation-invariant minimizing state with $b_X(\omega) = 0$ at every coupling $(t, K, g)$. | [Solution](../Solution.lean#L202) · [Axioms](../Axioms.lean#L8) |
| 5 | [`strong_axis`](../Challenge.lean#L194) | Explicit easy-axis order $b_Z(\omega) \ge 1/16$ whenever $0 \le g < 1/2$ and $128(1 + g) \le (1 - 2g)\eta$. | [Solution](../Solution.lean#L206) · [Axioms](../Axioms.lean#L9) |
| 6 | [`envelope`](../Challenge.lean#L201) | Variational envelope theorem: the left and right $\eta$-derivatives of $e(g, \cdot)$ are attained as the maximum and minimum of $B_z(g, \omega)$ over `Ground` states. | [Solution](../Solution.lean#L213) · [Axioms](../Axioms.lean#L10) |
| 7 | [`endpoints`](../Challenge.lean#L210) | Uniform persistence on outer anisotropy intervals for $0 \le g \le c$: $b_X + b_Y \ge 1/1000$ for $0 \le \eta \le 89/200$ and $b_Z \ge 1/2000$ for $\eta \ge 133/100$. | [Solution](../Solution.lean#L222) · [Axioms](../Axioms.lean#L11) |
| 8 | [`cusp_transfer`](../Challenge.lean#L218) | Qualitative cusp transfer: a positive Bragg sum for one unfrustrated isotropic minimizer forces a uniform positive derivative jump on $0 \le g \le c$. | [Solution](../Solution.lean#L230) · [Axioms](../Axioms.lean#L12) |
| 9 | [`local_transfer`](../Challenge.lean#L226) | Quantitative neighborhood transfer from $b_X + b_Y + b_Z \ge 81/10000$ at $(g = 0, \eta = 1)$ to uniform order and a positive cusp jump across $\lvert \eta - 1 \rvert \le \varepsilon$, $0 \le g \le c$. | [Solution](../Solution.lean#L241) · [Axioms](../Axioms.lean#L13) |
| 10 | [`finite_unique`](../Challenge.lean#L237) | Uniqueness up to a global unit-modulus phase of `TorusGround` vectors on every even torus for $t > 0$, $K \ge 0$, $0 \le g < 1/2$. | [Solution](../Solution.lean#L255) · [Axioms](../Axioms.lean#L14) |
| 11 | [`periodic_exists`](../Challenge.lean#L243) | Existence of at least one `Periodic` local limit of even-torus ground vectors for all couplings. | [Solution](../Solution.lean#L261) · [Axioms](../Axioms.lean#L15) |
| 12 | [`periodic_ground`](../Challenge.lean#L248) | Every `Periodic` limit for $t > 0$, $K \ge 0$, $0 \le g < 1/2$ is a `Ground` minimizer and satisfies $b_X = b_Y$. | [Solution](../Solution.lean#L266) · [Axioms](../Axioms.lean#L16) |
| 13 | [`periodic_outer`](../Challenge.lean#L253) | Outer easy-plane periodic bound: $b_X = b_Y \ge 1/2000$ for $0 \le g \le c$ and $0 \le \eta \le 89/200$. | [Solution](../Solution.lean#L272) · [Axioms](../Axioms.lean#L17) |
| 14 | [`easy_plane`](../Challenge.lean#L260) | Explicit two-parameter easy-plane bound $b_X + b_Y \ge 2/5000$ for all `Ground` states on $0 \le \eta \le 0.63$, $0 \le g \le (0.259 + 0.070 \eta/0.63)(1 - \eta/0.63)$. | [Solution](../Solution.lean#L283) · [Axioms](../Axioms.lean#L18) |
| 15 | [`periodic_easy_plane`](../Challenge.lean#L267) | Componentwise periodic bound $b_X = b_Y \ge 1/5000$ on the same $0 \le \eta \le 0.63$ subregion. | [Solution](../Solution.lean#L290) · [Axioms](../Axioms.lean#L19) |
| 16 | [`magnetization_limit`](../Challenge.lean#L275) | Convergence of finite-torus staggered spin squares (`staggeredSq`) to $(b_X, b_Y, b_Z)$ along sequences with varying couplings $(K_n, G_n) \to (\eta, g)$ ($g < 1/2$). | [Solution](../Solution.lean#L301) · [Axioms](../Axioms.lean#L20) |
| 17 | [`uniform_boxes`](../Challenge.lean#L290) | Region-uniform even-torus volume threshold for $b_X = b_Y$ and staggered intensity $\ge 1/5000 - \varepsilon$ across the $0 \le \eta \le 0.63$ subregion. | [Solution](../Solution.lean#L324) · [Axioms](../Axioms.lean#L21) |

## 2. Variational strip bound, XY rectangle, and full easy-plane region $G \le U$ (Theorems 18–30)

| # | Public theorem | Summary | Links |
| ---: | --- | --- | --- |
| 18 | [`strip_bound`](../Challenge.lean#L299) | Explicit width-4 infinite-strip variational lower bound on $-5 \times 10^8 e(g, \eta)$ from four certified trial states. | [Solution](../Solution.lean#L333) · [Axioms](../Axioms.lean#L22) |
| 19 | [`xy_order`](../Challenge.lean#L309) | Easy-plane order $b_X + b_Y \ge 2/5000$ for all `Ground` states on the XY rectangle $0 \le \eta \le 1/2000$, $0 \le g \le 61/200$. | [Solution](../Solution.lean#L343) · [Axioms](../Axioms.lean#L23) |
| 20 | [`periodic_xy_order`](../Challenge.lean#L314) | Componentwise bound $b_X = b_Y \ge 1/5000$ for all `Periodic` limits on $0 \le \eta \le 1/2000$, $0 \le g \le 61/200$. | [Solution](../Solution.lean#L348) · [Axioms](../Axioms.lean#L24) |
| 21 | [`uniform_xy_boxes`](../Challenge.lean#L319) | Uniform finite even-torus threshold for staggered intensity $\ge 1/5000 - \varepsilon$ on the XY rectangle. | [Solution](../Solution.lean#L354) · [Axioms](../Axioms.lean#L25) |
| 22 | [`continuous_region`](../Challenge.lean#L326) | Continuity of $G$ and $U$ on $\mathbb{R}$ and global concavity of the piecewise-affine upper envelope $U$. | [Solution](../Solution.lean#L361) · [Axioms](../Axioms.lean#L26) |
| 23 | [`knots`](../Challenge.lean#L329) | Exact verification of all ten knot values of $G(\eta)$ from $G(0) = 61/200$ down to $G(19/25) = 1/500$. | [Solution](../Solution.lean#L377) · [Axioms](../Axioms.lean#L27) |
| 24 | [`inclusion`](../Challenge.lean#L335) | Uniform enclosure $1/500 \le G(\eta) \le U(\eta) \le 61/200$ for every $0 \le \eta \le 19/25$. | [Solution](../Solution.lean#L383) · [Axioms](../Axioms.lean#L28) |
| 25 | [`region_order`](../Challenge.lean#L341) | Transverse order $b_X + b_Y \ge 2/5000$ for every `Ground` state on $0 \le \eta \le 19/25$, $0 \le g \le U(\eta)$. | [Solution](../Solution.lean#L392) · [Axioms](../Axioms.lean#L29) |
| 26 | [`periodic_region`](../Challenge.lean#L346) | Componentwise periodic order $b_X = b_Y \ge 1/5000$ on $0 \le \eta \le 19/25$, $0 \le g \le U(\eta)$. | [Solution](../Solution.lean#L397) · [Axioms](../Axioms.lean#L30) |
| 27 | [`full_G`](../Challenge.lean#L352) | Combined `Ground` and `Periodic` transverse order bounds across the full ten-knot region $0 \le \eta \le 19/25$, $0 \le g \le G(\eta)$. | [Solution](../Solution.lean#L403) · [Axioms](../Axioms.lean#L31) |
| 28 | [`uniform_region`](../Challenge.lean#L358) | Uniform finite even-torus threshold for staggered intensity $\ge 1/5000 - \varepsilon$ across the entire closed region $0 \le g \le U(\eta)$. | [Solution](../Solution.lean#L411) · [Axioms](../Axioms.lean#L32) |
| 29 | [`torus_liminf`](../Challenge.lean#L366) | Lower bound $\liminf_n \mathrm{staggeredSq}(\mathrm{spinX}, \phi_n) \ge 1/5000$ along arbitrary diverging sequences of even tori with couplings inside $0 \le g_n \le U(\eta_n)$, without assuming coupling or state convergence. | [Solution](../Solution.lean#L419) · [Axioms](../Axioms.lean#L33) |
| 30 | [`xy_tip`](../Challenge.lean#L375) | Sharpened XY endpoint estimate at $(\eta = 0, g = 61/200)$: $b_X + b_Y \ge 23/10000$ (`Ground`) and $b_X = b_Y \ge 23/20000$ (`Periodic`). | [Solution](../Solution.lean#L428) · [Axioms](../Axioms.lean#L34) |

## 3. Isotropic Néel floor, anisotropy cusp, and global persistence (Theorems 31–41)

| # | Public theorem | Summary | Links |
| ---: | --- | --- | --- |
| 31 | [`isotropic_floor`](../Challenge.lean#L381) | Unconditional unfrustrated isotropic Bragg sum floor $b_X + b_Y + b_Z \ge 81/10000$ for every `Ground` state at $(g = 0, \eta = 1)$. | [Solution](../Solution.lean#L435) · [Axioms](../Axioms.lean#L35) |
| 32 | [`anisotropy_jump`](../Challenge.lean#L387) | Uniform positive derivative jump $\delta \le B_z(g, u) - B_z(g, v)$ realized by genuine isotropic minimizers $u, v$ on $0 \le g \le c$. | [Solution](../Solution.lean#L442) · [Axioms](../Axioms.lean#L36) |
| 33 | [`transition`](../Challenge.lean#L397) | Unconditional local anisotropy transition: uniform jump $\ge \delta$ and local order floors ($1/200$, $1/125$, $1/400$) on $\lvert \eta - 1 \rvert \le \varepsilon$, $0 \le g \le c$. | [Solution](../Solution.lean#L458) · [Axioms](../Axioms.lean#L37) |
| 34 | [`aligned_gap`](../Challenge.lean#L409) | Persistence of at least $\mathrm{jump}(0)/2 > 0$ on $0 \le g \le c$, witnessed by orthogonal aligned minimizers $u$ ($b_X = b_Z = 0$) and $v$ ($b_X = b_Y = 0$) with $b_Y(u) = b_Z(v) \ge 1/125$. | [Solution](../Solution.lean#L470) · [Axioms](../Axioms.lean#L38) |
| 35 | [`rate_limits`](../Challenge.lean#L418) | Right continuity of `leftRate`, `rightRate`, and `jump` as $g \downarrow 0$. | [Solution](../Solution.lean#L479) · [Axioms](../Axioms.lean#L39) |
| 36 | [`selection`](../Challenge.lean#L426) | Uniform joint selection limit as $(g, \eta) \to (0^+, 1)$ with no relative rate restriction: total Bragg sum $\to R \ge 81/10000$, easy-plane states select $(b_X + b_Y \to R, b_Z \to 0)$, and easy-axis states select $(b_Z \to R, b_X + b_Y \to 0)$. | [Solution](../Solution.lean#L489) · [Axioms](../Axioms.lean#L40) |
| 37 | [`smooth_boxes`](../Challenge.lean#L439) | On every even torus ($0 \le g < 1/2$), `boxMin g · L` is differentiable at $\eta = 1$ with derivative `boxMin g 1 L / 3`, converging to $e(g, 1)/3$ as $L \to \infty$. | [Solution](../Solution.lean#L506) · [Axioms](../Axioms.lean#L41) |
| 38 | [`slope_separation`](../Challenge.lean#L447) | Strict separation of both thermodynamic one-sided derivatives from $e(g, 1)/3$ by at least $\mathrm{jump}(0)/6$, and separation of secants and $B_z(g, u) - B_z(g, v)$ across $\eta = 1$ by at least $\mathrm{jump}(0)/2$. | [Solution](../Solution.lean#L516) · [Axioms](../Axioms.lean#L42) |
| 39 | [`uniform_transition`](../Challenge.lean#L459) | Single frustration interval $0 \le g \le c$ supporting a positive jump $\ge \delta$ and uniform order bounds ($1/2000$, $1/2000$, $1/4000$) across the entire half-line $\eta \ge 0$. | [Solution](../Solution.lean#L528) · [Axioms](../Axioms.lean#L43) |
| 40 | [`explicit_jump`](../Challenge.lean#L470) | Explicit numerical jump bounds $\mathrm{jump}(0) \ge 2^{-15144}$ and $\mathrm{jump}(g) \ge 2^{-15145}$ on $0 \le g \le c$, non-differentiability at $\eta = 1$, and numerical separation of slopes, secants, and $B_z$. | [Solution](../Solution.lean#L539) · [Axioms](../Axioms.lean#L44) |
| 41 | [`quantitative_transition`](../Challenge.lean#L484) | Combined flagship theorem uniting $\mathrm{jump}(g) \ge 2^{-15145}$ with the all-anisotropy ($\eta \ge 0$) uniform order bounds on a single interval $0 \le g \le c$. | [Solution](../Solution.lean#L553) · [Axioms](../Axioms.lean#L45) |

## 4. Physical spin matrix spectrum, surface error, and joint scaling limits (Theorems 42–51)

| # | Public theorem | Summary | Links |
| ---: | --- | --- | --- |
| 42 | [`matrix_energy`](../Challenge.lean#L495) | Hermiticity of the physical spin matrix `hamiltonian L g η` and exact agreement of its expectation value with `torusEnergy (1/2) η g`. | [Solution](../Solution.lean#L568) · [Axioms](../Axioms.lean#L46) |
| 43 | [`ground_spectrum`](../Challenge.lean#L502) | Attainment of the least eigenvalue `lowest L g η`, equality `densityL L g η = boxMin g η L`, positive semidefiniteness of `hamiltonian - lowest • 1`, and equivalence of `TorusGround` with ground eigenvectors. | [Solution](../Solution.lean#L576) · [Axioms](../Axioms.lean#L47) |
| 44 | [`spectral_limit`](../Challenge.lean#L510) | Convergence of the physical ground-state eigenvalue density `densityL (N n) g η` to $e(g, \eta)$ along any diverging sequence of even tori. | [Solution](../Solution.lean#L592) · [Axioms](../Axioms.lean#L48) |
| 45 | [`spectral_slopes`](../Challenge.lean#L517) | Differentiability of `densityL L g` at $\eta = 1$ with derivative `densityL L g 1 / 3` on every even torus ($0 \le g < 1/2$), converging to $e(g, 1)/3$. | [Solution](../Solution.lean#L599) · [Axioms](../Axioms.lean#L49) |
| 46 | [`slope_criterion`](../Challenge.lean#L525) | Exact characterization for arbitrary $g \in \mathbb{R}$: $\mathrm{jump}(g) = \max_{u, v} (B_z(g, u) - B_z(g, v))$, differentiability iff $B_z(g, u) = e(g, 1)/3$ for all isotropic minimizers, and both one-sided gaps $\ge \mathrm{jump}(g)/3$. | [Solution](../Solution.lean#L608) · [Axioms](../Axioms.lean#L50) |
| 47 | [`surface_error`](../Challenge.lean#L534) | Explicit finite-size surface error bound $\lvert e_m(g, \eta) - e(g, \eta) \rvert \le (1 + \lvert \eta \rvert)(4 + 8\lvert g \rvert) / m$ on every even torus. | [Solution](../Solution.lean#L618) · [Axioms](../Axioms.lean#L51) |
| 48 | [`resolved_gap`](../Challenge.lean#L540) | Explicit finite-size resolution inequalities linking $\mathrm{jump}(g) - 8(4 + 8\lvert g \rvert)/(m d)$, finite secant differences across $1 - d, 1, 1 + d$, and ground-state longitudinal energy differences. | [Solution](../Solution.lean#L624) · [Axioms](../Axioms.lean#L52) |
| 49 | [`scaling_witness`](../Challenge.lean#L551) | Nonvacuity of the scaling hypotheses: for any coupling sequence $g_n$, there exist even torus sizes $m_n \to \infty$, increments $d_n \downarrow 0$ with $m_n d_n \to \infty$, and simultaneous ground vectors at $1 - d_n, 1, 1 + d_n$. | [Solution](../Solution.lean#L635) · [Axioms](../Axioms.lean#L53) |
| 50 | [`slope_limits`](../Challenge.lean#L562) | Recovery of both thermodynamic one-sided derivatives $\partial_\eta^\pm e(g, 1)$ by finite secant slopes and ground-state longitudinal bond energies when $d_n \to 0$ and $m_n d_n \to \infty$ at fixed $0 \le g < 1/2$. | [Solution](../Solution.lean#L646) · [Axioms](../Axioms.lean#L54) |
| 51 | [`three_limits`](../Challenge.lean#L575) | Simultaneous scaling limit ($m_n \to \infty$, $d_n \to 0$, $m_n d_n \to \infty$, $g_n \to 0$ at any rate): squared staggered spin triples converge to $(R/2, R/2, 0)$ at $1 - d_n$, $(R/3, R/3, R/3)$ at $1$, and $(0, 0, R)$ at $1 + d_n$, with $R \ge 81/10000$. | [Solution](../Solution.lean#L659) · [Axioms](../Axioms.lean#L55) |

## 5. Additional theorems in specialized assemblies

The generator [`scripts/assemble.py`](../scripts/assemble.py) also produces
verified packages that include sharper bounds or compact conditional transfers
built from checked-in modules in [`J1J2/`](../J1J2/):

| Assembly | Extra / tightened declarations | Summary | Source |
| --- | --- | --- | --- |
| `transition --sharp` (29 targets) | `explicit_jump` ($2^{-3830}$ / $2^{-3831}$), `quantitative_transition` ($2^{-3831}$), `finite_resolution` | Tightens the derivative jump exponent from $15145$ to $3831$ and guarantees both finite secants and longitudinal bond energy differences $\ge 2^{-3832}$ whenever $2^{-3831} m d \ge 96$ and $0 < d \le 1$. | [`scripts/sharp_targets.py`](../scripts/sharp_targets.py) · [`J1J2/SlantConclusion.lean`](../J1J2/SlantConclusion.lean#L20) |
| `ribbon` (15 targets) | `transverse_order`, `transverse_periodic`, `transverse_boxes`, `xy_interval` | Strengthens the XY rectangle ($0 \le \eta \le 1/2000$, $0 \le g \le 61/200$) lower bound to $r(\eta) = \mathrm{floorXY}(\eta) = 0.00115 - 1.7\eta \ge 3/10000$, yielding $b_X + b_Y \ge 23/10000$ (`Ground`), $b_X = b_Y \ge 23/20000$ (`Periodic`), uniform finite-torus eigenvector bounds, and a `Ground` witness with $b_X = 0$ at every $g \in [0, 61/200]$. | [`scripts/ribbon_targets.py`](../scripts/ribbon_targets.py) · [`J1J2/RibbonBoxes.lean`](../J1J2/RibbonBoxes.lean#L25) |
| `spin` (23 targets) | `quantitative_transfer` (and `three_limits` with $R \ge 0$) | Compact 752-module spectral and scaling assembly proving the quantitative cusp jump transfer under a single explicit isotropic order hypothesis at $(g = 0, \eta = 1)$ without importing the large unfrustrated cluster certificates. | [`scripts/spin_targets.py`](../scripts/spin_targets.py#L72) |
