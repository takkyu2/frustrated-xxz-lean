module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace J1J2

/-- Square lattice coordinates and finite periodic tori of physical side length L + 3. -/
abbrev Cell := ℤ × ℤ
abbrev Coord (L : ℕ) := ZMod (L+3)
abbrev Site (L : ℕ) := Coord L × Coord L
abbrev Config (X : Type) := X → Bool
abbrev Wave (X : Type) := Config X → ℂ
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype
def step (a : Bool) : Cell := if a then (0,1) else (1,0)
def project (L : ℕ) (x : Cell) : Site L := (x.1,x.2)
def ladder {X : Type} (x : X) (c : Bool) : Op X :=
  Matrix.of fun σ τ => if σ x = c ∧ τ = Function.update σ x (!c) then 1 else 0
def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2
def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ
def hop {X : Type} [Fintype X] (x y : X) : Op X := ladder x true * ladder y false
def spinZ {X : Type} [Fintype X] (x : X) := hop x x - ((1/2:ℝ):ℂ) • (1 : Op X)

/-- Gauged two-site bond energy after a π rotation around the z axis on the odd sublattice,
which flips the nearest-neighbor transverse sign; 2t is the transverse exchange,
K is the longitudinal exchange, and physical spins are normalized as σ/2. -/
def edge {X : Type} [Fintype X] (t K : ℝ) (ψ : Wave X) (x y : X) :=
  -2*t*(ev ψ (hop x y)).re + K*(ev ψ (spinZ x * spinZ y)).re
def axes {L : ℕ} (F : Site L → Site L → ℝ) :=
  ∑ a, ∑ x, F x (x + project L (step a))
def diagonals {L : ℕ} (F : Site L → Site L → ℝ) :=
  let p := project L (step false)
  let q := project L (step true)
  ∑ x, (F x (x+p+q) + F (x+q) (x+p))
/-- Unnormalized sublattice-gauged energy of a finite state vector, counting each bond once;
in units J₁ = 1, the physical parameters correspond to t = 1/2 and K = η. -/
def energy {L : ℕ} (t K g : ℝ) (ψ : Wave (Site L)) :=
  axes (edge t K ψ) + g * diagonals (edge (-t) K ψ)
def penalty {L : ℕ} (t K g : ℝ) (ψ : Wave (Site L)) :=
  let x (i) := (ev ψ (ladder i true)).re
  let z (i) := (ev ψ (spinZ i)).re
  axes (fun i j => (1-2*g)*t*(x i - x j)^2 + (1-2*g)*K/2*(z i + z j)^2)


abbrev Word (X : Type) := List (X × Bool)
abbrev State := Word Cell → ℂ
def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun a => (f a.1,a.2)
def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) :=
  ev ψ (w.map fun a => ladder a.1 a.2).prod
/-- Translation-invariant infinite-volume states whose finite-support restrictions lie in the
closed convex hull of normalized vector states. -/
def TI (ω : State) :=
  (∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    (fun w => ω (relabel f w)) ∈ closedConvexHull ℝ
      {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}) ∧
  ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

def pair (ω : State) (x y : Cell) := (ω [(x,true),(y,false)]).re
def joint (ω : State) (x y : Cell) := (ω [(x,true),(x,false),(y,true),(y,false)]).re
def diagStep (a : Bool) := if a then step false - step true else step false + step true
def bondMean (t K : ℝ) (ω : State) (x : Cell) :=
  -2*t*pair ω 0 x + K*(joint ω 0 x - pair ω 0 0 + 1/4)
/-- Physical per-site antiferromagnetic bond energy in the original unrotated spin basis. -/
def physical (t K g : ℝ) (ω : State) :=
  (∑ a, bondMean (-t) K ω (step a)) + g * ∑ a, bondMean (-t) K ω (diagStep a)

def Ground (t K g : ℝ) (ω : State) :=
  TI ω ∧ ∀ v, TI v → physical t K g ω ≤ physical t K g v

def energyDensity (g η : ℝ) :=
  sInf {r | ∃ ω, TI ω ∧ r = physical (1/2) η g ω}
def zRate (g : ℝ) (ω : State) := physical 0 1 g ω
def boxMin (g η : ℝ) (L : ℕ) :=
  sInf {r | ∃ ψ : Wave (Site L), mass ψ = 1 ∧ r = energy (1/2) η g ψ / Fintype.card (Site L)}

def stagger (x : Cell) := (-1:ℝ) ^ (x.1+x.2)
def xcorr (ω : State) (x : Cell) :=
  stagger x * (((ω [(0,true),(x,true)] + ω [(0,true),(x,false)] +
    (ω [(0,false),(x,true)] + ω [(0,false),(x,false)])).re) / 4)
def ycorr (ω : State) :=
  xcorr (fun w => (w.map fun p => if p.2 then conj Complex.I else Complex.I).prod * ω w)
def zcorr (ω : State) (x : Cell) :=
  stagger 0 * stagger x * (joint ω 0 x - (pair ω 0 0 + pair ω x x)/2 + 1/4)
/-- Infimum over nonempty finite windows of normalized squared staggered spin averages,
which coincides with the limit along growing squares. -/
def bragg (k : Cell → ℝ) :=
  sInf {r | ∃ F : Finset Cell, F.Nonempty ∧
    r = (∑ x : F, ∑ y : F, k (y.val-x.val)) / (F.card:ℝ)^2}
def bX (ω : State) := bragg (xcorr ω)
def bY (ω : State) := bragg (ycorr ω)
def bZ (ω : State) := bragg (zcorr ω)

/-- Periodic finite-torus physical energy in the original unrotated spin basis. -/
def torusEnergy {L : ℕ} (t K g : ℝ) (ψ : Wave (Site L)) :=
  axes (edge (-t) K ψ) + g * diagonals (edge (-t) K ψ)
def TorusGround {L : ℕ} (t K g : ℝ) (ψ : Wave (Site L)) :=
  mass ψ = 1 ∧ ∀ φ : Wave (Site L), mass φ = 1 → torusEnergy t K g ψ ≤ torusEnergy t K g φ
def Periodic (t K g : ℝ) (ω : State) :=
  ∃ (N : ℕ → ℕ) (φ : ∀ n, Wave (Site (N n))), Tendsto N atTop atTop ∧
    (∀ n, Even (N n + 3) ∧ TorusGround t K g (φ n)) ∧
    Tendsto (fun n w => pureMoments (φ n) (relabel (project (N n)) w)) atTop (𝓝 ω)

def signAt {L : ℕ} (i : Site L) := stagger (i.1.val,i.2.val)
def spinX {L : ℕ} (i : Site L) :=
  ((1/2:ℝ):ℂ) • (ladder i true + ladder i false)
def spinY {L : ℕ} (i : Site L) :=
  (-Complex.I) • (((1/2:ℝ):ℂ) • (ladder i true - ladder i false))
/-- Normalized squared norm obtained by applying the spatial average of a staggered spin operator. -/
def staggeredSq {L : ℕ} (S : Site L → Op (Site L)) (ψ : Wave (Site L)) :=
  mass ((∑ i, (signAt i:ℂ) • S i) *ᵥ ψ) / (Fintype.card (Site L):ℝ)^2

/-- Piecewise-linear interpolation through the ten explicit easy-plane knots;
the two segments meeting at (2/3, 3/50) lie on the same affine line. -/
def G (η : ℝ) : ℝ :=
  if η ≤ 1/4 then 0.305 - 0.32*η
  else if η ≤ 1/2 then 0.31 - 0.34*η
  else if η ≤ 3/5 then 0.34 - 0.4*η
  else if η ≤ 7/10 then 0.46 - 0.6*η
  else if η ≤ 18/25 then 0.565 - 0.75*η
  else if η ≤ 37/50 then 0.385 - 0.5*η
  else if η ≤ 3/4 then 0.6625 - 0.875*η
  else 0.325 - 0.425*η

/-- Continuous concave piecewise-affine coupling envelope containing the curve G. -/
def U (η : ℝ) : ℝ :=
  min (0.305 - 0.32*η) (min (0.31 - 0.34*η) (min (0.34 - 0.4*η)
    (min (0.448 - 0.58*η) (763/1500 - 2/3*η))))

def leftRate (g : ℝ) := derivWithin (energyDensity g) (Set.Iic 1) 1
def rightRate (g : ℝ) := derivWithin (energyDensity g) (Set.Ici 1) 1
def jump (g : ℝ) := leftRate g - rightRate g

def interaction {L : ℕ} (η : ℝ) (i j : Site L) : Op (Site L) :=
  spinX i * spinX j + spinY i * spinY j + (η:ℂ) • (spinZ i * spinZ j)

/-- Physical spin-space Hamiltonian matrix on a periodic torus with J₁ = 1. -/
def hamiltonian (L : ℕ) (g η : ℝ) : Op (Site L) :=
  (∑ a, ∑ i : Site L, interaction η i (i + project L (step a))) +
  (g:ℂ) • ∑ a, ∑ i : Site L, interaction η i (i + project L (diagStep a))

def energies (L : ℕ) (g η : ℝ) : Set ℝ :=
  {r | ∃ ψ : Wave (Site L), mass ψ = 1 ∧ hamiltonian L g η *ᵥ ψ = (r:ℂ) • ψ}

def lowest (L : ℕ) (g η : ℝ) := sInf (energies L g η)
def densityL (L : ℕ) (g η : ℝ) := lowest L g η / Fintype.card (Site L)

/-- Per-site expectation value of the nearest-neighbor and diagonal longitudinal bond layers on a finite torus. -/
def longitudinal {L : ℕ} (g : ℝ) (ψ : Wave (Site L)) :=
  torusEnergy 0 1 g ψ / Fintype.card (Site L)

/-- Finite-torus squared staggered spin averages in the order (X, Y, Z). -/
def intensities {L : ℕ} (ψ : Wave (Site L)) :=
  (staggeredSq spinX ψ, staggeredSq spinY ψ, staggeredSq spinZ ψ)

/-- Simultaneous Gaussian domination holds on even tori for both transverse and longitudinal sources,
without any sign or reality condition on the wavefunction amplitudes. -/
theorem finite_gaussian {L : ℕ} (h : Even (L+3)) {t K g : ℝ}
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2)
    {ψ : Wave (Site L)} (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧
      energy t K g φ + penalty t K g ψ ≤ energy t K g ψ :=
  sorry

/-- The finite-torus minimum energy density converges to the infinite-volume energy density in units J₁ = 1. -/
theorem box_limit (g η : ℝ) :
    Tendsto (boxMin g η) atTop (𝓝 (energyDensity g η)) :=
  sorry

/-- Along any converging sequence of translation-invariant minimizers with g < 1/2, the limit is a
ground state and the transverse (for t > 0) and longitudinal (for K > 0) Bragg weights converge,
without assuming purity or symmetry. -/
theorem bragg_stability {v : ℕ → State} {ω : State} {u r s : ℕ → ℝ} {t K g : ℝ}
    (hv : Tendsto v atTop (𝓝 ω)) (ht : Tendsto u atTop (𝓝 t))
    (hk : Tendsto r atTop (𝓝 K)) (hg : Tendsto s atTop (𝓝 g)) (hu : g < 1/2)
    (h : ∀ n, 0 ≤ u n ∧ 0 ≤ r n ∧ 0 ≤ s n ∧ Ground (u n) (r n) (s n) (v n)) :
    Ground t K g ω ∧
    (0 < t → Tendsto (fun n => bX (v n) + bY (v n)) atTop (𝓝 (bX ω + bY ω))) ∧
    (0 < K → Tendsto (fun n => bZ (v n)) atTop (𝓝 (bZ ω))) :=
  sorry

theorem zero_x (t K g : ℝ) :
    ∃ ω, Ground t K g ω ∧ bX ω = 0 :=
  sorry

theorem strong_axis {η g : ℝ} (hη : 0 < η) (hg : 0 ≤ g) (hu : g < 1/2)
    (hlarge : (1+g)*128 ≤ (1-2*g)*η) {ω : State} (h : Ground (1/2) η g ω) :
    1/16 ≤ bZ ω :=
  sorry

/-- Both one-sided anisotropy derivatives of the infinite-volume energy density are attained
as the maximum and minimum longitudinal bond energies over translation-invariant minimizers. -/
theorem envelope (g η : ℝ) :
    ∃ u v, Ground (1/2) η g u ∧ Ground (1/2) η g v ∧
      (∀ ω, Ground (1/2) η g ω → zRate g v ≤ zRate g ω ∧ zRate g ω ≤ zRate g u) ∧
      HasDerivWithinAt (energyDensity g) (zRate g u) (Set.Iic η) η ∧
      HasDerivWithinAt (energyDensity g) (zRate g v) (Set.Ici η) η :=
  sorry

/-- Néel long-range order persists uniformly on both outer anisotropy intervals for 0 ≤ g ≤ c,
including the XY endpoint η = 0. -/
theorem endpoints :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c → ∀ η, 0 ≤ η →
      ∀ ω, Ground (1/2) η g ω →
        (η ≤ 89/200 → 1/1000 ≤ bX ω + bY ω) ∧ (133/100 ≤ η → 1/2000 ≤ bZ ω) :=
  sorry

/-- A positive total Bragg weight in any single unfrustrated isotropic minimizer forces a
uniform positive anisotropy derivative jump throughout a positive interval 0 ≤ g ≤ c. -/
theorem cusp_transfer (h : ∃ ω, Ground (1/2) 1 0 ω ∧ 0 < bX ω + bY ω + bZ ω) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 :=
  sorry

/-- A single unfrustrated isotropic order floor implies uniform neighborhood order bounds and a
positive derivative jump, with all constants chosen before the coupling and minimizing state. -/
theorem local_transfer (h : ∃ ω, Ground (1/2) 1 0 ω ∧ 81/10000 ≤ bX ω + bY ω + bZ ω) :
    ∃ c ε δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < δ ∧
      ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, |η-1| ≤ ε → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/200 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/125 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/400 ≤ bZ ω) :=
  sorry

/-- Normalized ground vectors on every even torus are unique up to a global unit-modulus phase for 0 ≤ g < 1/2. -/
theorem finite_unique {L : ℕ} {t K g : ℝ} (he : Even (L+3))
    (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    {ψ φ : Wave (Site L)} (hw : TorusGround t K g ψ) (hv : TorusGround t K g φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ :=
  sorry

theorem periodic_exists (t K g : ℝ) : ∃ ω, Periodic t K g ω :=
  sorry

/-- Every local weak limit of even-torus ground vectors is a translation-invariant minimizer
with equal transverse Bragg weights, without performing translation averaging. -/
theorem periodic_ground {t K g : ℝ} (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hu : g < 1/2) {ω : State} (hw : Periodic t K g ω) :
    Ground t K g ω ∧ bX ω = bY ω :=
  sorry

theorem periodic_outer :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c → ∀ η, 0 ≤ η → η ≤ 89/200 →
      ∀ ω, Periodic (1/2) η g ω → bX ω = bY ω ∧ 1/2000 ≤ bX ω :=
  sorry

/-- Every translation-invariant minimizer across the 0 ≤ η ≤ 0.63 easy-plane subregion obeys the
uniform lower bound bX + bY ≥ 2/5000. -/
theorem easy_plane {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 0.63)
    (hg : 0 ≤ g) (hl : g ≤ (0.259+0.070*(η/0.63))*(1-η/0.63))
    {ω : State} (hw : Ground (1/2) η g ω) : 2*(1/5000) ≤ bX ω + bY ω :=
  sorry

/-- Every local limit of even-torus ground vectors on the 0 ≤ η ≤ 0.63 subregion satisfies
bX = bY ≥ 1/5000 (extended to a larger XY interval below). -/
theorem periodic_easy_plane {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 0.63)
    (hg : 0 ≤ g) (hl : g ≤ (0.259+0.070*(η/0.63))*(1-η/0.63))
    {ω : State} (hw : Periodic (1/2) η g ω) : bX ω = bY ω ∧ 1/5000 ≤ bX ω :=
  sorry

/-- Along a sequence of even-torus ground vectors with converging couplings, every local weak limit
is a ground state with bX = bY and finite squared staggered spin averages converge without loss
(including in the longitudinal component when η > 0). -/
theorem magnetization_limit {η g : ℝ} {K G : ℕ → ℝ}
    {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {ω : State}
    (hN : Tendsto N atTop atTop) (hk : Tendsto K atTop (𝓝 η))
    (hg : Tendsto G atTop (𝓝 g)) (hu : g < 1/2)
    (h : ∀ n, Even (N n+3) ∧ 0 ≤ K n ∧ 0 ≤ G n ∧ G n < 1/2 ∧
      TorusGround (1/2) (K n) (G n) (φ n))
    (hw : Tendsto (fun n w => pureMoments (φ n) (relabel (project (N n)) w)) atTop (𝓝 ω)) :
    Ground (1/2) η g ω ∧ bX ω = bY ω ∧
    Tendsto (fun n => staggeredSq spinX (φ n)) atTop (𝓝 (bX ω)) ∧
    Tendsto (fun n => staggeredSq spinY (φ n)) atTop (𝓝 (bY ω)) ∧
    (0 < η → Tendsto (fun n => staggeredSq spinZ (φ n)) atTop (𝓝 (bZ ω))) :=
  sorry

/-- A single torus-size threshold applies uniformly across the 0 ≤ η ≤ 0.63 easy-plane subregion
and all normalized ground vectors on sufficiently large even tori. -/
theorem uniform_boxes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ η g : ℝ, 0 ≤ η → η ≤ 0.63 → 0 ≤ g →
    g ≤ (0.259+0.070*(η/0.63))*(1-η/0.63) → ∀ ψ : Wave (Site L),
    TorusGround (1/2) η g ψ →
    staggeredSq spinX ψ = staggeredSq spinY ψ ∧ 1/5000-ε ≤ staggeredSq spinX ψ :=
  sorry

/-- Four reflected width-four infinite-strip trial states yield an explicit affine lower bound
on the negated physical energy density. -/
theorem strip_bound {η g : ℝ} (hk : 0 ≤ η) (hg : 0 ≤ g) :
    max (max (268315455+η*57217430-g*(208403675+η*9245668))
      (266857543+η*60664206-g*(204361765+η*10177862)))
      (max (264633035+η*64478974-g*(199039420+η*12905912))
        (262880000+η*67143464-g*(195675058+η*15950177))) ≤
      -energyDensity g η * 500000000 :=
  sorry

/-- Every translation-invariant minimizer on the XY rectangle 0 ≤ η ≤ 1/2000, 0 ≤ g ≤ 61/200
satisfies bX + bY ≥ 2/5000, covering the XY line η = 0 with positive anisotropy width. -/
theorem xy_order {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 1/2000)
    (hg : 0 ≤ g) (hl : g ≤ 61/200)
    {ω : State} (hw : Ground (1/2) η g ω) : 2*(1/5000) ≤ bX ω + bY ω :=
  sorry

theorem periodic_xy_order {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 1/2000)
    (hg : 0 ≤ g) (hl : g ≤ 61/200)
    {ω : State} (hw : Periodic (1/2) η g ω) : bX ω = bY ω ∧ 1/5000 ≤ bX ω :=
  sorry

theorem uniform_xy_boxes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ η g : ℝ, 0 ≤ η → η ≤ 1/2000 → 0 ≤ g →
    g ≤ 61/200 → ∀ ψ : Wave (Site L), TorusGround (1/2) η g ψ →
    staggeredSq spinX ψ = staggeredSq spinY ψ ∧ 1/5000-ε ≤ staggeredSq spinX ψ :=
  sorry

/-- Both coupling curves G and U are globally continuous across all slope changes, and U is globally concave. -/
theorem continuous_region : Continuous G ∧ Continuous U ∧ ConcaveOn ℝ Set.univ U :=
  sorry

theorem knots :
    G 0 = 61/200 ∧ G (1/4) = 9/40 ∧ G (1/2) = 7/50 ∧ G (3/5) = 1/10 ∧
    G (2/3) = 3/50 ∧ G (7/10) = 1/25 ∧ G (18/25) = 1/40 ∧ G (37/50) = 3/200 ∧
    G (3/4) = 1/160 ∧ G (19/25) = 1/500 :=
  sorry

theorem inclusion {η : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25) :
    1/500 ≤ G η ∧ G η ≤ U η ∧ U η ≤ 61/200 :=
  sorry

/-- Every translation-invariant minimizer across the full closed region 0 ≤ η ≤ 19/25, 0 ≤ g ≤ U(η)
(including the band above η = 7/10) satisfies bX + bY ≥ 2/5000. -/
theorem region_order {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ U η)
    {ω : State} (hw : Ground (1/2) η g ω) : 2*(1/5000) ≤ bX ω + bY ω :=
  sorry

theorem periodic_region {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ U η)
    {ω : State} (hw : Periodic (1/2) η g ω) : bX ω = bY ω ∧ 1/5000 ≤ bX ω :=
  sorry

/-- Both Ground and Periodic transverse order bounds hold throughout the ten-knot piecewise-linear region g ≤ G(η). -/
theorem full_G {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ G η) :
    (∀ ω, Ground (1/2) η g ω → 2*(1/5000) ≤ bX ω + bY ω) ∧
    (∀ ω, Periodic (1/2) η g ω → bX ω = bY ω ∧ 1/5000 ≤ bX ω) :=
  sorry

theorem uniform_region {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ η g : ℝ, 0 ≤ η → η ≤ 19/25 → 0 ≤ g →
    g ≤ U η → ∀ ψ : Wave (Site L), TorusGround (1/2) η g ψ →
    staggeredSq spinX ψ = staggeredSq spinY ψ ∧ 1/5000-ε ≤ staggeredSq spinX ψ :=
  sorry

/-- Finite-torus squared staggered spin averages have liminf at least 1/5000 along arbitrary diverging
even-torus sequences inside 0 ≤ g ≤ U(η), without assuming convergence of the couplings or states. -/
theorem torus_liminf {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {K V : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 ≤ K n ∧ K n ≤ 19/25 ∧ 0 ≤ V n ∧
      V n ≤ U (K n) ∧ TorusGround (1/2) (K n) (V n) (φ n)) :
    1/5000 ≤ liminf (fun n => staggeredSq spinX (φ n)) atTop :=
  sorry

/-- At the outer XY endpoint (η = 0, g = 61/200), transverse Bragg weights satisfy the strengthened
bounds bX + bY ≥ 23/10000 for Ground states and bX = bY ≥ 23/20000 for Periodic limits. -/
theorem xy_tip :
    (∀ ω, Ground (1/2) 0 (61/200) ω → 23/10000 ≤ bX ω + bY ω) ∧
    (∀ ω, Periodic (1/2) 0 (61/200) ω → bX ω = bY ω ∧ 23/20000 ≤ bX ω) :=
  sorry

/-- Every translation-invariant ground state at the unfrustrated isotropic point satisfies bX + bY + bZ ≥ 81/10000. -/
theorem isotropic_floor {ω : State} (h : Ground (1/2) 1 0 ω) :
    81/10000 ≤ bX ω + bY ω + bZ ω :=
  sorry

/-- Distinct left and right anisotropy derivatives at η = 1 are realized by genuine isotropic minimizers
with a uniform positive slope difference throughout 0 ≤ g ≤ c. -/
theorem anisotropy_jump :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
        HasDerivWithinAt (energyDensity g) (zRate g u) (Set.Iic 1) 1 ∧
        HasDerivWithinAt (energyDensity g) (zRate g v) (Set.Ici 1) 1 ∧
        δ ≤ zRate g u - zRate g v :=
  sorry

/-- A local first-order anisotropy transition and uniform order bounds hold near η = 1 with constants
chosen before the couplings and state, where nearest-neighbor and diagonal bonds share anisotropy η. -/
theorem transition :
    ∃ c ε δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < δ ∧
      ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, |η-1| ≤ ε → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/200 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/125 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/400 ≤ bZ ω) :=
  sorry

/-- At least half of the unfrustrated derivative jump persists on 0 ≤ g ≤ c, witnessed by two
isotropic minimizers with orthogonal aligned staggered order. -/
theorem aligned_gap :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 2 ≤ jump g ∧
      ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
        bX u = 0 ∧ bZ u = 0 ∧ bX v = 0 ∧ bY v = 0 ∧
        bY u = bZ v ∧ 1/125 ≤ bZ v ∧ jump 0 / 2 ≤ zRate g u - zRate g v :=
  sorry

/-- Both one-sided anisotropy derivatives at η = 1 and their difference are right-continuous as g approaches zero from above. -/
theorem rate_limits :
    Tendsto leftRate (𝓝[≥] 0) (𝓝 (leftRate 0)) ∧
    Tendsto rightRate (𝓝[≥] 0) (𝓝 (rightRate 0)) ∧
    Tendsto jump (𝓝[≥] 0) (𝓝 (jump 0)) :=
  sorry

/-- As (g, η) approaches (0⁺, 1) with no relative rate restriction, all minimizers obey uniform joint
selection limits, including vanishing of the complementary Bragg components. -/
theorem selection :
    ∃ R : ℝ, 81/10000 ≤ R ∧ (∀ ω, Ground (1/2) 1 0 ω → bX ω+bY ω+bZ ω = R) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      |leftRate g - leftRate 0| < ε ∧ |rightRate g - rightRate 0| < ε ∧
      |jump g - jump 0| < ε ∧
      ∀ η, |η-1| ≤ c → ∀ ω, Ground (1/2) η g ω →
        |bX ω+bY ω+bZ ω-R| < ε ∧
        (η < 1 → |bX ω+bY ω-R| < ε ∧ bZ ω < ε ∧ |zRate g ω-leftRate 0| < ε) ∧
        (1 < η → |bZ ω-R| < ε ∧ bX ω+bY ω < ε ∧ |zRate g ω-rightRate 0| < ε) :=
  sorry

/-- Differentiating the finite-torus minimum energy density at η = 1 before taking the volume limit
yields a unique two-sided derivative on every even torus (side length ≥ 4), converging to e(g, 1)/3. -/
theorem smooth_boxes {g : ℝ} (hg : 0 ≤ g) (hu : g < 1/2) :
    (∀ L, Even (L+3) → HasDerivAt (fun η => boxMin g η L) (boxMin g 1 L / 3) 1) ∧
    Tendsto (fun n : ℕ => deriv (fun η => boxMin g η (2*n+1)) 1)
      atTop (𝓝 (energyDensity g 1 / 3)) :=
  sorry

/-- Neither thermodynamic one-sided derivative coincides with the finite-volume derivative limit e(g, 1)/3,
and the separation persists for all finite secants and minimizing states across η = 1. -/
theorem slope_separation :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 6 ≤ leftRate g - energyDensity g 1 / 3 ∧
      jump 0 / 6 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        jump 0 / 2 ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          jump 0 / 2 ≤ zRate g u - zRate g v :=
  sorry

/-- A single frustration interval 0 ≤ g ≤ c and uniform positive derivative jump simultaneously cover
all nonnegative anisotropies η ≥ 0. -/
theorem uniform_transition :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/4000 ≤ bZ ω) :=
  sorry

/-- The anisotropy derivative jump at η = 1 obeys explicit numerical lower bounds uniformly on an
existential frustration interval 0 ≤ g ≤ c, ruling out differentiability at η = 1. -/
theorem explicit_jump :
    (1/2:ℝ)^15144 ≤ jump 0 ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ jump g ∧ ¬ DifferentiableAt ℝ (energyDensity g) 1 ∧
      (1/2:ℝ)^15145 / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
      (1/2:ℝ)^15145 / 3 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        (1/2:ℝ)^15145 ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          (1/2:ℝ)^15145 ≤ zRate g u - zRate g v :=
  sorry

/-- A single uniform frustration radius c simultaneously supports the explicit numerical slope jump
and Néel order bounds across all three anisotropy regimes. -/
theorem quantitative_transition :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/4000 ≤ bZ ω) :=
  sorry

open scoped ComplexOrder

theorem matrix_energy (L : ℕ) (g η : ℝ) :
    (hamiltonian L g η).IsHermitian ∧ ∀ ψ : Wave (Site L),
      (ev ψ (hamiltonian L g η)).re = torusEnergy (1/2) η g ψ :=
  sorry

/-- The least eigenvalue of the physical spin Hamiltonian is attained, and its normalized eigenvectors
coincide with the variational ground states on every even torus. -/
theorem ground_spectrum {L : ℕ} (he : Even (L+3)) (g η : ℝ) :
    IsLeast (energies L g η) (lowest L g η) ∧ densityL L g η = boxMin g η L ∧
    (hamiltonian L g η - (lowest L g η:ℂ) • (1 : Op (Site L))).PosSemidef ∧
    ∀ ψ : Wave (Site L), mass ψ = 1 →
      (TorusGround (1/2) η g ψ ↔
       hamiltonian L g η *ᵥ ψ = (lowest L g η:ℂ) • ψ) :=
  sorry

theorem spectral_limit (g η : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (he : ∀ n, Even (N n+3)) :
    Tendsto (fun n => densityL (N n) g η) atTop (𝓝 (energyDensity g η)) :=
  sorry

/-- Finite-torus ground-state eigenvalue densities are differentiable at η = 1 with derivative e_m(g, 1)/3,
converging to e(g, 1)/3 as the torus side length diverges. -/
theorem spectral_slopes {g : ℝ} (hg : 0 ≤ g) (hu : g < 1/2) :
    (∀ L, Even (L+3) → HasDerivAt (densityL L g) (densityL L g 1 / 3) 1) ∧
    Tendsto (fun n : ℕ => deriv (densityL (2*n+1) g) 1) atTop
      (𝓝 (energyDensity g 1 / 3)) :=
  sorry

/-- For arbitrary real g with no smallness hypothesis, the anisotropy jump equals the maximum difference
of longitudinal bond energies among isotropic minimizers, and differentiability holds iff all agree with e(g, 1)/3. -/
theorem slope_criterion (g : ℝ) :
    IsGreatest {d : ℝ | ∃ u v : State, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
      d = zRate g u - zRate g v} (jump g) ∧
    (DifferentiableAt ℝ (energyDensity g) 1 ↔
      ∀ u, Ground (1/2) 1 g u → zRate g u = energyDensity g 1 / 3) ∧
    jump g / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
    jump g / 3 ≤ energyDensity g 1 / 3 - rightRate g :=
  sorry

theorem surface_error {L : ℕ} (h : Even (L+3)) (g η : ℝ) :
    |densityL L g η - energyDensity g η| ≤ (1+|η|)*(4+8*|g|)/((L:ℝ)+3) :=
  sorry

/-- Finite-torus secant differences and ground-state longitudinal bond energy differences bound the
thermodynamic jump from above up to an explicit surface error, without assuming a lower bound on the jump. -/
theorem resolved_gap {L : ℕ} {g d : ℝ} {ψ φ : Wave (Site L)}
    (he : Even (L+3)) (hd : 0 < d) (hu : d ≤ 1)
    (hp : TorusGround (1/2) (1-d) g ψ) (hq : TorusGround (1/2) (1+d) g φ) :
    jump g - 8*(4+8*|g|)/(((L:ℝ)+3)*d) ≤
      slope (densityL L g) (1-d) 1 - slope (densityL L g) 1 (1+d) ∧
    slope (densityL L g) (1-d) 1 - slope (densityL L g) 1 (1+d) ≤
      longitudinal g ψ - longitudinal g φ :=
  sorry

/-- For any sequence of diagonal couplings, there exist diverging even torus sizes, vanishing anisotropy
increments with m d → ∞, and simultaneous finite-torus ground vectors at 1 - d, 1, and 1 + d. -/
theorem scaling_witness (V : ℕ → ℝ) :
    ∃ (N : ℕ → ℕ) (D : ℕ → ℝ) (φ ξ ζ : ∀ n, Wave (Site (N n))),
      Tendsto N atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop ∧
      ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
        TorusGround (1/2) (1-D n) (V n) (φ n) ∧ TorusGround (1/2) 1 (V n) (ξ n) ∧
        TorusGround (1/2) (1+D n) (V n) (ζ n) :=
  sorry

/-- In the joint limit d → 0 and m d → ∞ at fixed 0 ≤ g < 1/2, both finite-torus secants and ground-state
longitudinal bond energies converge to the thermodynamic one-sided derivatives. -/
theorem slope_limits {g : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ} {φ ξ : ∀ n, Wave (Site (N n))}
    (hg : 0 ≤ g) (hu : g < 1/2) (hn : Tendsto N atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
      TorusGround (1/2) (1-D n) g (φ n) ∧ TorusGround (1/2) (1+D n) g (ξ n)) :
    Tendsto (fun n => slope (densityL (N n) g) (1-D n) 1) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => slope (densityL (N n) g) 1 (1+D n)) atTop (𝓝 (rightRate g)) ∧
    Tendsto (fun n => longitudinal g (φ n)) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => longitudinal g (ξ n)) atTop (𝓝 (rightRate g)) :=
  sorry

/-- In the joint scaling limit as g → 0 at any rate independent of torus size and anisotropy increment,
the finite squared staggered spin triples converge to (R/2, R/2, 0), (R/3, R/3, R/3), and (0, 0, R). -/
theorem three_limits :
    ∃ R : ℝ, 81/10000 ≤ R ∧ (∀ ω, Ground (1/2) 1 0 ω → bX ω + bY ω + bZ ω = R) ∧
    ∀ (N : ℕ → ℕ) (D V : ℕ → ℝ) (φ ξ ζ : ∀ n, Wave (Site (N n))),
      Tendsto N atTop atTop → Tendsto D atTop (𝓝 0) → Tendsto V atTop (𝓝 0) →
      Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop →
      (∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧ 0 ≤ V n ∧ V n < 1/2 ∧
        TorusGround (1/2) (1-D n) (V n) (φ n) ∧ TorusGround (1/2) 1 (V n) (ξ n) ∧
        TorusGround (1/2) (1+D n) (V n) (ζ n)) →
      Tendsto (fun n => intensities (φ n)) atTop (𝓝 (R/2,R/2,0)) ∧
      Tendsto (fun n => intensities (ξ n)) atTop (𝓝 (R/3,R/3,R/3)) ∧
      Tendsto (fun n => intensities (ζ n)) atTop (𝓝 (0,0,R)) :=
  sorry

end J1J2
