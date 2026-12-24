"""Target declarations for the strengthened XY-rectangle assembly with spin-matrix and finite-torus statements."""
import re
from spin_targets import MATRIX, SPIN

CORE = ("finite_gaussian", "box_limit", "bragg_stability", "zero_x", "finite_unique",
        "periodic_exists", "periodic_ground", "magnetization_limit")

RESULTS = [
("""/-- Every translation-invariant minimizer across the XY rectangle satisfies the strengthened bound
bX + bY ≥ 2 * floorXY η, assuming neither purity nor spin-rotation invariance. -/
theorem transverse_order {η g : ℝ} (hη : 0 ≤ η) (hu : η ≤ 1/2000)
    (hg : 0 ≤ g) (hv : g ≤ 61/200)
    {ω : State} (hw : Ground (1/2) η g ω) : 2*floorXY η ≤ bX ω + bY ω :=""",
"FrustratedXXZ.Diamond.Ribbon.order hη hu hg hv hw"),
("""/-- Local limits of even periodic ground vectors have equal weights. -/
theorem transverse_periodic {η g : ℝ} (hη : 0 ≤ η) (hu : η ≤ 1/2000)
    (hg : 0 ≤ g) (hv : g ≤ 61/200)
    {ω : State} (hw : Periodic (1/2) η g ω) : bX ω = bY ω ∧ floorXY η ≤ bX ω :=""",
"FrustratedXXZ.Diamond.Ribbon.periodic hη hu hg hv hw"),
("""/-- All normalized ground eigenvectors of the physical Hamiltonian across the XY rectangle satisfy
the strengthened staggered intensity bound with a volume threshold chosen before either coupling. -/
theorem transverse_boxes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ η g : ℝ, 0 ≤ η → η ≤ 1/2000 → 0 ≤ g → g ≤ 61/200 →
    ∀ ψ : Wave (Site L), mass ψ = 1 → hamiltonian L g η *ᵥ ψ = (lowest L g η:ℂ) • ψ →
      staggeredSq spinX ψ = staggeredSq spinY ψ ∧ floorXY η - ε ≤ staggeredSq spinX ψ :=""",
"""by
  filter_upwards [FrustratedXXZ.Diamond.Ribbon.uniform hε] with L h he η g hk hu hg hv ψ hm hh
  exact h he η g hk hu hg hv ψ (((ground_spectrum he g η).2.2.2 ψ hm).mpr hh)"""),
("""/-- Strengthened transverse Néel order holds throughout the closed XY interval 0 ≤ g ≤ 61/200,
and a minimizer with bX = 0 shows that the sum bX + bY cannot be replaced by one component. -/
theorem xy_interval {g : ℝ} (hg : 0 ≤ g) (hv : g ≤ 61/200) :
    (∀ ω, Ground (1/2) 0 g ω → 23/10000 ≤ bX ω + bY ω) ∧
    (∃ ω, Ground (1/2) 0 g ω ∧ bX ω = 0 ∧ 23/10000 ≤ bY ω) ∧
    (∃ ω, Periodic (1/2) 0 g ω) ∧
    (∀ ω, Periodic (1/2) 0 g ω → bX ω = bY ω ∧ 23/20000 ≤ bX ω) :=""",
"""by
  have h : ∀ ω, Ground (1/2) 0 g ω → 23/10000 ≤ bX ω + bY ω := by
    intro ω hw
    have ht := transverse_order (by norm_num) (by norm_num) hg hv hw
    unfold floorXY at ht
    linarith only [ht]
  refine ⟨h,?_,periodic_exists _ _ _,?_⟩
  · obtain ⟨ω,hw,hx⟩ := zero_x (1/2) 0 g
    exact ⟨ω,hw,hx,by linarith only [h ω hw,hx]⟩
  intro ω hw
  obtain ⟨he,ht⟩ := transverse_periodic (by norm_num) (by norm_num) hg hv hw
  unfold floorXY at ht
  exact ⟨he,by linarith only [ht]⟩""")
]


def include(source, solution):
    head = source[:source.index("/-- Simultaneous Gaussian")]
    if solution:
        head = re.sub(r"^public import J1J2\..*\n","",head,flags=re.M)
        head = head.replace("public import Mathlib\n",
            "public import Mathlib\npublic import J1J2.RibbonBoxes\npublic import J1J2.SpinLevel\n")
    head += MATRIX.strip()+"\n\n"
    head += "def floorXY (η : ℝ) := 0.00115 - 1.7*η\n\n"
    for name in CORE:
        match = re.search(r"^theorem "+name+r"\b.*?(?=\n/--|\ntheorem |\nend J1J2)",source,re.M|re.S)
        if not match:
            raise ValueError(name)
        head += match.group(0).strip()+"\n\n"
    head += "open scoped ComplexOrder\n\n"
    for stmt, proof in SPIN[:3]+RESULTS:
        head += stmt+"\n  "+(proof if solution else "sorry")+"\n\n"
    return head+"end J1J2\n"
