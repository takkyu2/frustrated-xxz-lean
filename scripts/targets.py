"""Target declarations for the thermodynamic anisotropy-transition assemblies."""
import re

# Each specification is complete before selecting any implementation.
RATES = """
def leftRate (g : ℝ) := derivWithin (energyDensity g) (Set.Iic 1) 1
def rightRate (g : ℝ) := derivWithin (energyDensity g) (Set.Ici 1) 1
def jump (g : ℝ) := leftRate g - rightRate g
"""
SWEEP = [
("""/-- Differentiating the finite-torus minimum energy density at η = 1 before taking the volume limit
yields a unique two-sided derivative on every even torus (side length ≥ 4), converging to e(g, 1)/3. -/
theorem smooth_boxes {g : ℝ} (hg : 0 ≤ g) (hu : g < 1/2) :
    (∀ L, Even (L+3) → HasDerivAt (fun η => boxMin g η L) (boxMin g 1 L / 3) 1) ∧
    Tendsto (fun n : ℕ => deriv (fun η => boxMin g η (2*n+1)) 1)
      atTop (𝓝 (energyDensity g 1 / 3)) :=""",
"""by
  exact ⟨fun L he => FrustratedXXZ.FiniteSweep.finite_derivative he hg hu,
    FrustratedXXZ.FiniteSweep.finite_limit hg hu⟩"""),
("""/-- Neither thermodynamic one-sided derivative coincides with the finite-volume derivative limit e(g, 1)/3,
and the separation persists for all finite secants and minimizing states across η = 1. -/
theorem slope_separation :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 6 ≤ leftRate g - energyDensity g 1 / 3 ∧
      jump 0 / 6 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        jump 0 / 2 ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          jump 0 / 2 ≤ zRate g u - zRate g v :=""",
"FrustratedXXZ.sweep_gap FrustratedXXZ.radius_floor")
]
SELECTION = [
("""/-- At least half of the unfrustrated derivative jump persists on 0 ≤ g ≤ c, witnessed by two
isotropic minimizers with orthogonal aligned staggered order. -/
theorem aligned_gap :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 2 ≤ jump g ∧
      ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
        bX u = 0 ∧ bZ u = 0 ∧ bX v = 0 ∧ bY v = 0 ∧
        bY u = bZ v ∧ 1/125 ≤ bZ v ∧ jump 0 / 2 ≤ zRate g u - zRate g v :=""",
"FrustratedXXZ.calibration_gap FrustratedXXZ.radius_floor"),
("""/-- Both one-sided anisotropy derivatives at η = 1 and their difference are right-continuous as g approaches zero from above. -/
theorem rate_limits :
    Tendsto leftRate (𝓝[≥] 0) (𝓝 (leftRate 0)) ∧
    Tendsto rightRate (𝓝[≥] 0) (𝓝 (rightRate 0)) ∧
    Tendsto jump (𝓝[≥] 0) (𝓝 (jump 0)) :=""",
"""by
  exact FrustratedXXZ.rates_continuous
    (lt_of_lt_of_le (by norm_num) FrustratedXXZ.radius_floor)"""),
("""/-- As (g, η) approaches (0⁺, 1) with no relative rate restriction, all minimizers obey uniform joint
selection limits, including vanishing of the complementary Bragg components. -/
theorem selection :
    ∃ R : ℝ, 81/10000 ≤ R ∧ (∀ ω, Ground (1/2) 1 0 ω → bX ω+bY ω+bZ ω = R) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      |leftRate g - leftRate 0| < ε ∧ |rightRate g - rightRate 0| < ε ∧
      |jump g - jump 0| < ε ∧
      ∀ η, |η-1| ≤ c → ∀ ω, Ground (1/2) η g ω →
        |bX ω+bY ω+bZ ω-R| < ε ∧
        (η < 1 → |bX ω+bY ω-R| < ε ∧ bZ ω < ε ∧ |zRate g ω-leftRate 0| < ε) ∧
        (1 < η → |bZ ω-R| < ε ∧ bX ω+bY ω < ε ∧ |zRate g ω-rightRate 0| < ε) :=""",
"""by
  obtain ⟨D,hD⟩ := FrustratedXXZ.calibration
    (lt_of_lt_of_le (by norm_num) FrustratedXXZ.radius_floor)
  exact ⟨FrustratedXXZ.radiusSq, FrustratedXXZ.radius_floor,
    fun _ hw => FrustratedXXZ.isotropic_sum hw, fun _ he => hD.near he⟩""")
]
LOCAL = [
("""/-- Every translation-invariant ground state at the unfrustrated isotropic point satisfies bX + bY + bZ ≥ 81/10000. -/
theorem isotropic_floor {ω : State} (h : Ground (1/2) 1 0 ω) :
    81/10000 ≤ bX ω + bY ω + bZ ω :=""",
"""by
  exact FrustratedXXZ.radius_floor.trans_eq (FrustratedXXZ.isotropic_sum h).symm"""),
("""/-- Distinct left and right anisotropy derivatives at η = 1 are realized by genuine isotropic minimizers
with a uniform positive slope difference throughout 0 ≤ g ≤ c. -/
theorem anisotropy_jump :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
        HasDerivWithinAt (energyDensity g) (zRate g u) (Set.Iic 1) 1 ∧
        HasDerivWithinAt (energyDensity g) (zRate g v) (Set.Ici 1) 1 ∧
        δ ≤ zRate g u - zRate g v :=""",
"""by
  obtain ⟨c,δ,hc,hcu,hd,hj⟩ := FrustratedXXZ.positive_gap
  refine ⟨c,δ,hc,hcu,hd,fun g hg hu => ?_⟩
  obtain ⟨u,v,hu',hv',_,hl,hr⟩ := envelope g 1
  refine ⟨u,v,hu',hv',hl,hr,?_⟩
  rw [← hl.derivWithin (uniqueDiffWithinAt_Iic _),← hr.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact hj g hg hu"""),
("""/-- A local first-order anisotropy transition and uniform order bounds hold near η = 1 with constants
chosen before the couplings and state, where nearest-neighbor and diagonal bonds share anisotropy η. -/
theorem transition :
    ∃ c ε δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < δ ∧
      ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, |η-1| ≤ ε → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/200 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/125 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/400 ≤ bZ ω) :=""",
"FrustratedXXZ.transition")
]
GLOBAL = [
("""/-- A single frustration interval 0 ≤ g ≤ c and uniform positive derivative jump simultaneously cover
all nonnegative anisotropies η ≥ 0. -/
theorem uniform_transition :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/4000 ≤ bZ ω) :=""",
"FrustratedXXZ.uniform_transition")
]

NUMERIC = [
("""/-- The anisotropy derivative jump at η = 1 obeys explicit numerical lower bounds uniformly on an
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
          (1/2:ℝ)^15145 ≤ zRate g u - zRate g v :=""",
"FrustratedXXZ.explicit_jump FrustratedXXZ.radius_floor")
]
TOGETHER = [
("""/-- A single uniform frustration radius c simultaneously supports the explicit numerical slope jump
and Néel order bounds across all three anisotropy regimes. -/
theorem quantitative_transition :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ derivWithin (energyDensity g) (Set.Iic 1) 1 -
          derivWithin (energyDensity g) (Set.Ici 1) 1 ∧
      ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/4000 ≤ bZ ω) :=""",
"""by
  obtain ⟨c,_,hc,hu,_,ho⟩ := uniform_transition
  obtain ⟨_,r,hr,_,hd⟩ := explicit_jump
  exact ⟨min c r,lt_min hc hr,(min_le_left _ _).trans hu,fun g hg hl =>
    ⟨(hd g hg (hl.trans (min_le_right _ _))).1,(ho g hg (hl.trans (min_le_left _ _))).2⟩⟩""")
]

def assemble(kind,spec,sol,quantitative=False):
    def side(source,solution):
        source=source.replace('/-- Simultaneous Gaussian',RATES.strip()+'\n\n/-- Simultaneous Gaussian')
        if kind in ("local","transition"):
            # Local and transition assemblies omit the explicit easy-plane and strong-axis numerical inputs.
            head=source[:source.index("/-- Simultaneous Gaussian")]
            if solution:
                head=re.sub(r"^public import J1J2\..*\n","",head,flags=re.M)
                head=head.replace("public import Mathlib\n",
                    "public import Mathlib\npublic import J1J2.Isotropic\npublic import J1J2.Sweep\npublic import J1J2.TorusXY\n")
                if kind=="transition":
                    head=head.replace("public import J1J2.Isotropic","public import J1J2.AllDirections")
            for n in ("box_limit","bragg_stability","envelope","finite_unique",
                      "periodic_exists","periodic_ground","magnetization_limit"):
                m=re.search(r"^theorem "+n+r"\b.*?(?=\n/--|\ntheorem |\nend J1J2)",source,re.M|re.S)
                if not m: raise ValueError(n)
                head+=m.group(0).strip()+"\n\n"
        elif kind=="global":
            head=source[:source.index("\nend J1J2")].rstrip()+"\n\n"
            if solution:
                head=head.replace("public import Mathlib\n",
                    "public import Mathlib\npublic import J1J2.AllDirections\npublic import J1J2.Sweep\n")
        else:
            raise ValueError(kind)
        full = kind in ("transition","global")
        pairs = LOCAL+SELECTION+SWEEP+(GLOBAL if full else [])
        if quantitative:
            pairs += NUMERIC + (TOGETHER if full else [])
            if solution:
                head=head.replace("public import Mathlib\n",
                    "public import Mathlib\npublic import J1J2.CuspConclusion\n")
        for statement,proof in pairs:
            head+=statement+"\n  "+(proof if solution else "sorry")+"\n\n"
        return head+"end J1J2\n"
    return side(spec,False),side(sol,True)
