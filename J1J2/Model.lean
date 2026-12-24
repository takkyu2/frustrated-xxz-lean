module

public import J1J2.Dominate
public import XXZ.Doubling

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {L : ℕ} {t K g : ℝ} {X : Type} [Fintype X]

/-- The two inequivalent positive-x diagonal displacement vectors (1, 1) and (1, -1). -/
def diagStep (a : Bool) : Cell :=
  if a then step false - step true else step false + step true

/-- Two-site bond energy expectation in a translation-invariant state in the sublattice-gauged basis. -/
def bondMean (t K : ℝ) (ω : State) (x : Cell) :=
  -2*t*pair ω 0 x + K*(joint ω 0 x - pair ω 0 0 + 1/4)

def density (t K g : ℝ) (ω : State) :=
  (∑ a, bondMean t K ω (step a)) + g * ∑ a, bondMean (-t) K ω (diagStep a)

def Minimizer (t K g : ℝ) (ω : State) :=
  TI ω ∧ ∀ v, TI v → density t K g ω ≤ density t K g v

def bulkEnergy (t K g : ℝ) := sInf {r | ∃ ω, TI ω ∧ r = density t K g ω}

def BoxGround (t K g : ℝ) (ψ : Wave (Site L)) :=
  mass ψ = 1 ∧ ∀ φ : Wave (Site L), mass φ = 1 → finiteEnergy t K g ψ ≤ finiteEnergy t K g φ

def boxMin (t K g : ℝ) (L : ℕ) :=
  sInf {r | ∃ ψ : Wave (Site L), mass ψ = 1 ∧ r = finiteEnergy t K g ψ / volume L}

def edgeH (t K : ℝ) (x y : X) : Op X :=
  piece t K (2*K) x y + ((K/4:ℝ):ℂ) • (1 : Op X)

def layerH (L : ℕ) (v : Bool → Cell) (t K : ℝ) : Op (Site L) :=
  ∑ a, ∑ x, edgeH t K x (x + project L (v a))

def boxH (L : ℕ) (t K g : ℝ) :=
  layerH L step t K + (g:ℂ) • layerH L diagStep (-t) K

theorem edgeH_eq (t K : ℝ) (x y : X) :
    edgeH t K x y =
      (-(t:ℂ)) • (hop x y + hop y x) + (K:ℂ) • (spinZ x * spinZ y) := by
  simp only [edgeH,piece,spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  push_cast
  module

theorem edgeH_ev (t K : ℝ) (x y : X) (ψ : Wave X) :
    (ev ψ (edgeH t K x y)).re = Mirror.bare t K ψ x y := by
  have ha := ev_adjoint ψ (hop x y)
  rw [hop_adj] at ha
  rw [edgeH_eq,ev_add,ev_smul,ev_smul,ev_add,ha,Complex.add_re,
    ← Complex.ofReal_neg,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.conj_re,Mirror.bare]
  ring

theorem project_sub (L : ℕ) (x y : Cell) :
    project L (x-y) = project L x - project L y := by
  simp [project]

theorem sum_diagonals (F : Site L → Site L → ℝ) :
    (∑ a, ∑ x, F x (x + project L (diagStep a))) = diagonals F false := by
  let p := shift L false
  let q := shift L true
  have hh : ∑ x, F x (x + (p - q)) = ∑ x, F (x+q) (x+p) := by
    rw [← Equiv.sum_comp (Equiv.addRight q) (fun y => F y (y + (p-q)))]
    apply Finset.sum_congr rfl
    intro x _
    change F (x+q) (x+q+(p-q)) = _
    rw [show x + q + (p-q) = x + p by abel]
  rw [Fintype.sum_bool,add_comm,diagonals,Finset.sum_add_distrib]
  simp only [diagStep,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,project_add,
    project_sub]
  refine congrArg₂ (· + ·) ?_ hh
  exact Finset.sum_congr rfl fun x _ => by rw [add_assoc]

theorem boxH_ev (t K g : ℝ) (ψ : Wave (Site L)) :
    (ev ψ (boxH L t K g)).re = finiteEnergy t K g ψ := by
  simp only [boxH,layerH,ev_add,ev_smul,ev_sum,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_sum,edgeH_ev,sum_diagonals,finiteEnergy,Mirror.total]

theorem ground_exists (t K g : ℝ) (L : ℕ) : ∃ ψ : Wave (Site L), BoxGround t K g ψ := by
  obtain ⟨ψ,hψ,hmin⟩ := (unit_compact (Site L)).exists_isMinOn (unit_nonempty _)
    (Complex.continuous_re.comp (continuous_ev (boxH L t K g))).continuousOn
  refine ⟨ψ,hψ,fun φ hφ => ?_⟩
  rw [← boxH_ev,← boxH_ev]
  exact hmin hφ

theorem BoxGround.value {ψ : Wave (Site L)} (h : BoxGround t K g ψ) :
    boxMin t K g L = finiteEnergy t K g ψ / volume L := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ψ,h.1,rfl⟩,?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact div_le_div_of_nonneg_right (h.2 φ hφ) (volume_pos L).le

theorem box_lower {ψ : Wave (Site L)} (hm : mass ψ = 1) (t K g : ℝ) :
    boxMin t K g L * volume L ≤ finiteEnergy t K g ψ := by
  obtain ⟨φ,hφ⟩ := ground_exists t K g L
  rw [hφ.value,div_mul_cancel₀ _ (volume_pos L).ne']
  exact hφ.2 _ hm

theorem density_continuous (t K g : ℝ) : Continuous (density t K g) := by
  unfold density bondMean pair joint
  fun_prop

theorem minimizer_exists (t K g : ℝ) : ∃ ω, Minimizer t K g ω := by
  obtain ⟨ω,hω⟩ := XY.ti_exists t K
  obtain ⟨η,hη,hmin⟩ := Square.ti_compact.exists_isMinOn ⟨ω,hω.1⟩
    (density_continuous t K g).continuousOn
  exact ⟨η,hη,fun _ he => hmin he⟩

theorem Minimizer.value {ω : State} (h : Minimizer t K g ω) :
    density t K g ω = bulkEnergy t K g := by
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨ω,h.1,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact h.2 _ hv⟩

end FrustratedXXZ
