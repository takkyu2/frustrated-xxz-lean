"""Target declarations for the spin-operator spectrum and the two orders of limits at η = 1."""
import re
from targets import RATES

MATRIX = """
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
"""

SPIN = [
("""theorem matrix_energy (L : ℕ) (g η : ℝ) :
    (hamiltonian L g η).IsHermitian ∧ ∀ ψ : Wave (Site L),
      (ev ψ (hamiltonian L g η)).re = torusEnergy (1/2) η g ψ :=""",
"""⟨FrustratedXXZ.SpinHamiltonian.hermitian L g η,
   FrustratedXXZ.SpinHamiltonian.energy g η⟩"""),
("""/-- The least eigenvalue of the physical spin Hamiltonian is attained, and its normalized eigenvectors
coincide with the variational ground states on every even torus. -/
theorem ground_spectrum {L : ℕ} (he : Even (L+3)) (g η : ℝ) :
    IsLeast (energies L g η) (lowest L g η) ∧ densityL L g η = boxMin g η L ∧
    (hamiltonian L g η - (lowest L g η:ℂ) • (1 : Op (Site L))).PosSemidef ∧
    ∀ ψ : Wave (Site L), mass ψ = 1 →
      (TorusGround (1/2) η g ψ ↔
       hamiltonian L g η *ᵥ ψ = (lowest L g η:ℂ) • ψ) :=""",
"""by
  have h := FrustratedXXZ.SpinHamiltonian.least he g η
  have heq : lowest L g η = FrustratedXXZ.SpinHamiltonian.level L g η := h.csInf_eq
  refine ⟨?_,FrustratedXXZ.SpinHamiltonian.density he g η,?_⟩
  · rw [heq]
    exact h
  rw [heq]
  exact ⟨FrustratedXXZ.SpinHamiltonian.psd he g η,
    fun _ hm => FrustratedXXZ.SpinHamiltonian.iff_eigen he hm⟩"""),
("""theorem spectral_limit (g η : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (he : ∀ n, Even (N n+3)) :
    Tendsto (fun n => densityL (N n) g η) atTop (𝓝 (energyDensity g η)) :=""",
"FrustratedXXZ.SpinHamiltonian.thermodynamic g η hN he"),
("""/-- Finite-torus ground-state eigenvalue densities are differentiable at η = 1 with derivative e_m(g, 1)/3,
converging to e(g, 1)/3 as the torus side length diverges. -/
theorem spectral_slopes {g : ℝ} (hg : 0 ≤ g) (hu : g < 1/2) :
    (∀ L, Even (L+3) → HasDerivAt (densityL L g) (densityL L g 1 / 3) 1) ∧
    Tendsto (fun n : ℕ => deriv (densityL (2*n+1) g) 1) atTop
      (𝓝 (energyDensity g 1 / 3)) :=""",
"""⟨fun _ he => FrustratedXXZ.SpinHamiltonian.density_slope he hg hu,
   FrustratedXXZ.SpinHamiltonian.limiting_slope hg hu⟩"""),
("""/-- For arbitrary real g with no smallness hypothesis, the anisotropy jump equals the maximum difference
of longitudinal bond energies among isotropic minimizers, and differentiability holds iff all agree with e(g, 1)/3. -/
theorem slope_criterion (g : ℝ) :
    IsGreatest {d : ℝ | ∃ u v : State, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
      d = zRate g u - zRate g v} (jump g) ∧
    (DifferentiableAt ℝ (energyDensity g) 1 ↔
      ∀ u, Ground (1/2) 1 g u → zRate g u = energyDensity g 1 / 3) ∧
    jump g / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
    jump g / 3 ≤ energyDensity g 1 / 3 - rightRate g :=""",
"""⟨FrustratedXXZ.SpinHamiltonian.width g,
   FrustratedXXZ.SpinHamiltonian.characterize g, FrustratedXXZ.thirds g⟩""")
]

TRANSFER = [
("""/-- A single unfrustrated isotropic order floor transfers to explicit lower bounds on the anisotropy
derivative jump and rules out differentiability at η = 1 throughout 0 ≤ g ≤ c. -/
theorem quantitative_transfer
    (h : ∃ ω, Ground (1/2) 1 0 ω ∧ 81/10000 ≤ bX ω + bY ω + bZ ω) :
    (1/2:ℝ)^15144 ≤ jump 0 ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ jump g ∧ ¬ DifferentiableAt ℝ (energyDensity g) 1 :=""",
"""by
  obtain ⟨ω,hω,hw⟩ := h
  obtain ⟨h0,c,hc,hu,hh⟩ := FrustratedXXZ.explicit_jump
    (hw.trans_eq (FrustratedXXZ.isotropic_sum hω))
  exact ⟨h0,c,hc,hu,fun g hg hle => ⟨(hh g hg hle).1,(hh g hg hle).2.1⟩⟩""")
]

CORE = ["finite_gaussian","box_limit","bragg_stability","zero_x","strong_axis",
        "envelope","cusp_transfer","local_transfer","finite_unique","periodic_exists",
        "periodic_ground","magnetization_limit"]


def include(source, solution, core):
    marker = "/-- Simultaneous Gaussian"
    if core:
        head = source[:source.index(marker)]
        if solution:
            head = re.sub(r"^public import J1J2\..*\n","",head,flags=re.M)
            head = head.replace("public import Mathlib\n",
                "public import Mathlib\npublic import J1J2.Stability\npublic import J1J2.Periodic\n"
                "public import J1J2.TorusXY\npublic import J1J2.CuspConclusion\n")
        head += RATES.strip() + "\n\n" + MATRIX.strip() + "\n\n"
        for name in CORE:
            match = re.search(r"^theorem "+name+r"\b.*?(?=\n/--|\ntheorem |\nend J1J2)",source,re.M|re.S)
            if not match:
                raise ValueError(name)
            head += match.group(0).strip() + "\n\n"
    else:
        head = source[:source.index("\nend J1J2")].rstrip()+"\n\n"
        if marker not in head:
            marker = "theorem box_limit"
        if head.count(marker) != 1:
            raise ValueError("Cannot locate the physical model")
        head = head.replace(marker, MATRIX.strip()+"\n\n"+marker)
    if solution:
        head = head.replace("public import Mathlib\n",
                            "public import Mathlib\npublic import J1J2.SpinSweep\n")
    head += "open scoped ComplexOrder\n\n"
    for statement,proof in SPIN+(TRANSFER if core else []):
        head += statement+"\n  "+(proof if solution else "sorry")+"\n\n"
    return head+"end J1J2\n"
