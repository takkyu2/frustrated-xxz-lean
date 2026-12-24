"""Target declarations for the closed easy-plane region G ≤ U and uniform finite-size consequences."""

CURVES = """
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
"""

PLANE = [
("""/-- Both coupling curves G and U are globally continuous across all slope changes, and U is globally concave. -/
theorem continuous_region : Continuous G ∧ Continuous U ∧ ConcaveOn ℝ Set.univ U :=""",
"""by
  have lin (a b : ℝ) : ConcaveOn ℝ Set.univ (fun t : ℝ => a-b*t) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ c d _ _ he
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination a * he)
  refine ⟨?_,?_,(lin _ _).inf ((lin _ _).inf ((lin _ _).inf ((lin _ _).inf (lin _ _))))⟩
  · unfold G
    repeat' first
      | apply Continuous.if_le
      | fun_prop
      | (intro x hx; subst x; norm_num)
  · unfold U
    fun_prop"""),
("""theorem knots :
    G 0 = 61/200 ∧ G (1/4) = 9/40 ∧ G (1/2) = 7/50 ∧ G (3/5) = 1/10 ∧
    G (2/3) = 3/50 ∧ G (7/10) = 1/25 ∧ G (18/25) = 1/40 ∧ G (37/50) = 3/200 ∧
    G (3/4) = 1/160 ∧ G (19/25) = 1/500 :=""","by norm_num [G]"),
("""theorem inclusion {η : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25) :
    1/500 ≤ G η ∧ G η ≤ U η ∧ U η ≤ 61/200 :=""",
"""by
  refine ⟨?_,FrustratedXXZ.Blend.within hk,FrustratedXXZ.Blend.range hη le_rfl⟩
  unfold G
  split_ifs <;> linarith"""),
("""/-- Every translation-invariant minimizer across the full closed region 0 ≤ η ≤ 19/25, 0 ≤ g ≤ U(η)
(including the band above η = 7/10) satisfies bX + bY ≥ 2/5000. -/
theorem region_order {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ U η)
    {ω : State} (hw : Ground (1/2) η g ω) : 2*(1/5000) ≤ bX ω + bY ω :=""",
"FrustratedXXZ.Blend.order hη hk hg hl hw"),
("""theorem periodic_region {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ U η)
    {ω : State} (hw : Periodic (1/2) η g ω) : bX ω = bY ω ∧ 1/5000 ≤ bX ω :=""",
"FrustratedXXZ.Blend.periodic hη hk hg hl hw"),
("""/-- Both Ground and Periodic transverse order bounds hold throughout the ten-knot piecewise-linear region g ≤ G(η). -/
theorem full_G {η g : ℝ} (hη : 0 ≤ η) (hk : η ≤ 19/25)
    (hg : 0 ≤ g) (hl : g ≤ G η) :
    (∀ ω, Ground (1/2) η g ω → 2*(1/5000) ≤ bX ω + bY ω) ∧
    (∀ ω, Periodic (1/2) η g ω → bX ω = bY ω ∧ 1/5000 ≤ bX ω) :=""",
"""by
  have hu := hl.trans (inclusion hη hk).2.1
  exact ⟨fun _ => region_order hη hk hg hu,fun _ => periodic_region hη hk hg hu⟩"""),
("""theorem uniform_region {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ η g : ℝ, 0 ≤ η → η ≤ 19/25 → 0 ≤ g →
    g ≤ U η → ∀ ψ : Wave (Site L), TorusGround (1/2) η g ψ →
    staggeredSq spinX ψ = staggeredSq spinY ψ ∧ 1/5000-ε ≤ staggeredSq spinX ψ :=""",
"FrustratedXXZ.Blend.uniform he"),
("""/-- Finite-torus squared staggered spin averages have liminf at least 1/5000 along arbitrary diverging
even-torus sequences inside 0 ≤ g ≤ U(η), without assuming convergence of the couplings or states. -/
theorem torus_liminf {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {K V : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 ≤ K n ∧ K n ≤ 19/25 ∧ 0 ≤ V n ∧
      V n ≤ U (K n) ∧ TorusGround (1/2) (K n) (V n) (φ n)) :
    1/5000 ≤ liminf (fun n => staggeredSq spinX (φ n)) atTop :=""",
"FrustratedXXZ.Blend.sequence hN h"),
("""/-- At the outer XY endpoint (η = 0, g = 61/200), transverse Bragg weights satisfy the strengthened
bounds bX + bY ≥ 23/10000 for Ground states and bX = bY ≥ 23/20000 for Periodic limits. -/
theorem xy_tip :
    (∀ ω, Ground (1/2) 0 (61/200) ω → 23/10000 ≤ bX ω + bY ω) ∧
    (∀ ω, Periodic (1/2) 0 (61/200) ω → bX ω = bY ω ∧ 23/20000 ≤ bX ω) :=""",
"""⟨fun _ => FrustratedXXZ.Diamond.Blue.tip_ground,
   fun _ => FrustratedXXZ.Diamond.Blue.tip_periodic⟩""")
]

def region(source,solution):
    head=source[:source.index("\nend J1J2")].rstrip()+"\n\n"
    head=head.replace("/-- Simultaneous Gaussian",CURVES.strip()+"\n\n/-- Simultaneous Gaussian")
    if solution:
        head=head.replace("public import Mathlib\n",
            "public import Mathlib\npublic import J1J2.BlendOrder\npublic import J1J2.DiamondPeriodic\n")
    for statement,proof in PLANE:
        head+=statement+"\n  "+(proof if solution else "sorry")+"\n\n"
    return head+"end J1J2\n"
