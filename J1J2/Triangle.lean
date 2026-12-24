module

public import J1J2.Twirl
public import XXZ.ClusterBound
public import XXZ.Star

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

open XY.Square.Diag Neel
variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

/-- The joint distribution on three sites obeys the two cut inequalities
even when the global quantum state breaks lattice point-group symmetries. -/
theorem joint_triangle {X : Type} [Fintype X] {m : Table X}
    (hm : m ∈ ensembles X) (i j k : X) :
    joint m i j + joint m j k ≤ pair m j j + joint m i k ∧
    pair m i i + pair m j j + pair m k k ≤ 1 + joint m i j + joint m j k + joint m i k := by
  have h := ensemble_family hm
  have hx (u : X) := mean_num h u
  have hy (u v : X) := mean_joint h u v
  rw [← hx,← hx,← hx,← hy,← hy,← hy,← mean_const hm 1]
  simp only [← mean_add]
  constructor <;> apply mean_le h <;> intro σ _ <;>
    cases σ i <;> cases σ j <;> cases σ k <;> norm_num [mean_const hm]

theorem z_triangle (h : TI ω) (x y : Cell) :
    zPair ω x + zPair ω y - 1/4 ≤ zPair ω (x+y) ∧
    -zPair ω x - zPair ω y - 1/4 ≤ zPair ω (x+y) := by
  let F : Finset Cell := {0,x,x+y}
  let i : F := ⟨0,by simp [F]⟩
  let j : F := ⟨x,by simp [F]⟩
  let k : F := ⟨x+y,by simp [F]⟩
  have ht := joint_triangle (h.1 F (inPatch F)) i j k
  change joint ω 0 x + joint ω x (x+y) ≤ pair ω x x + joint ω 0 (x+y) ∧
    pair ω 0 0 + pair ω x x + pair ω (x+y) (x+y) ≤
      1 + joint ω 0 x + joint ω x (x+y) + joint ω 0 (x+y) at ht
  simp only [diag_pair h,joint_shift h] at ht
  unfold zPair
  constructor <;> linarith only [ht]

theorem swap_z (h : TI ω) (x : Cell) : zPair (swapX ω) x = transverseKernel ω x := by
  have he := swapX_zz h x
  rw [longitudinalBond,diag_corr (swapX_ti h) x] at he
  unfold corr at he
  unfold zPair rho
  linarith only [he]

theorem x_triangle (h : TI ω) (x y : Cell) :
    transverseKernel ω x + transverseKernel ω y - 1/4 ≤ transverseKernel ω (x+y) := by
  simpa only [swap_z h] using (z_triangle (swapX_ti h) x y).1

theorem z_even (h : TI ω) (x : Cell) : zPair ω (-x) = zPair ω x := by
  have he := joint_shift h x (-x)
  rw [add_neg_cancel,Square.joint_symm h.1] at he
  unfold zPair
  rw [← he]

theorem z_cap (h : TI ω) (x : Cell) : |zPair ω x| ≤ 1/4 := by
  have he := checker_bound h 0 x
  rw [checker_formula h,abs_mul,abs_mul,stagger_abs,stagger_abs,one_mul,one_mul] at he
  exact he

theorem x_cap (h : TI ω) (x : Cell) : |transverseKernel ω x| ≤ 1/4 :=
  (congrArg abs (swap_z h x)).symm.le.trans (z_cap (swapX_ti h) x)

end FrustratedXXZ
