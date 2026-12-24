module

public import XXZ.SpinMask

/-!
# The chemical potential as a spatially varying probe of a maximizing state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port

open Disk Upper Expansion

variable {t K μ a b c v : ℝ} {w w' : Observer} {ω η : State} {f : Mask}
  {V : State → ℝ} {z : ℂ} {L : ℕ}

def Potential (f : Mask) := wordSum f [(0,true),(0,false)]

def Small (f : Mask) (v : ℝ) := ∀ L x, |f L x| ≤ v

theorem potential_eq (f : Mask) (L : ℕ) :
    Potential f L = ∑ i : Site L, ((f L i):ℂ) • hop i i := by
  simp [Potential,wordSum,atSite,shiftMap,hop]

theorem potential_self (f : Mask) : star (Potential f) = Potential f := by
  funext L
  rw [Pi.star_apply,potential_eq,star_sum]
  exact sum_congr rfl fun i _ => by
    rw [star_smul,Complex.star_def,Complex.conj_ofReal]
    rw [Matrix.star_eq_conjTranspose,hop,conjTranspose_mul,ladder_adj,ladder_adj]
    rfl

theorem Small.loc (h : Small f v) (hv : 0 ≤ v) : LocalSum (Potential f) :=
  ⟨_,_,word_budget _ (by simp) hv h⟩

theorem Small.gen (h : Small f v) (hv : 0 ≤ v) (hz : z ∈ disc) (L : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    Generates (changeBasis (u • (v • spins L + z • Potential f L))) := by
  rw [spins,potential_eq,smul_sum,smul_sum,← sum_add_distrib,smul_sum,basis_sum]
  apply Generates.sum
  intro i _
  rw [smul_add,smul_smul,← Complex.coe_smul u,smul_smul,smul_smul]
  apply field_gen _ (mul_nonneg hu hv)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) hz).trans (h L i)) hu

def source (a b c v : ℝ) (f : Mask) : Signal :=
  fun z => target a b c v + z • Potential f

def aimed (a b c v : ℝ) (f : Mask) :=
  fun x : ℝ => target a b c v + x • Potential f

theorem target_self (a b c v : ℝ) : star (target a b c v) = target a b c v := by
  rw [target,star_add,base_self,star_smul,star_trivial,spins_self]

theorem Small.carrier (h : Small f v) (hv : 0 ≤ v) (hs : Stays t K a b) (μ c : ℝ) :
    Carrier (base t K μ) (source a b c v f) (aimed a b c v f) disc := by
  have hl := h.loc hv
  have ht : LocalSum (target a b c v) := (base_local a b c).add (spins_local.real _)
  refine ⟨base_local _ _ _,base_self _ _ _,?_,?_,?_,?_,?_⟩
  · have hh : Mode (fun _ => target a b c v) (fun _ => 0) := by
      simpa using Mode.single ht (fun t => hasDerivAt_const t (1:ℂ))
    exact ⟨_,hh.add (Mode.single hl hasDerivAt_id')⟩
  · exact (Varies.const ht).add ((Varies.const hl).scale continuous_id)
  · intro z
    rw [sym,source,aimed,star_add,target_self,star_smul,potential_self,Complex.star_def,
      add_add_add_comm,← add_smul,Complex.add_conj]
    simp only [← Complex.coe_smul]
    push_cast
    module
  · intro x
    rw [source,star_add,target_self,star_smul,potential_self,Complex.star_def,Complex.conj_ofReal]
  filter_upwards [hs] with s h' L z hz r hr
  rw [source,target,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,add_assoc,
    smul_add (s^2),← add_assoc,
    show base t K μ L + s^2 • base a b c L = _ from congrFun (base_add t K μ a b c (s^2)) L,
    smul_add,basis_add,smul_smul]
  have hh := Disk.field_gen h'.1 h'.2 (μ+s^2*c) 0 hr L
  simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,neg_smul,Complex.coe_smul] at hh
  exact Generates.add (by simpa only [base,Pi.neg_apply,smul_neg] using hh)
    (h.gen hv hz L (mul_nonneg hr (sq_nonneg s)))

end Port

end XY.Square.Pulse
