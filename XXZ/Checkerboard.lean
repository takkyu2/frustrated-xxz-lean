module

public import XXZ.StaggerModel
public import XXZ.Condensation
public import XXZ.Fields

/-!
# Checkerboard order and its exact variational and spatial normalizations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {ω η : State} {X : Type} [Fintype X]

theorem square_eq (L : ℕ) : square L = Finset.univ.map (liftSite L) := rfl

@[simp] theorem stagger_zero : stagger 0 = 1 := by simp [stagger]
@[simp] theorem stagger_step (a : Bool) : stagger (step a) = -1 := by cases a <;> simp [stagger,step]

theorem stagger_add (x y : Cell) : stagger (x+y) = stagger x * stagger y := by
  simp only [stagger,Prod.fst_add,Prod.snd_add]
  rw [← zpow_add₀ (show (-1:ℝ) ≠ 0 by norm_num)]
  congr 1
  ring

theorem stagger_unit (x : Cell) : stagger x * stagger x = 1 := by
  unfold stagger
  rw [← mul_zpow]
  simp

theorem stagger_abs (x : Cell) : |stagger x| = 1 := by
  rcases mul_self_eq_one_iff.mp (stagger_unit x) with he|he <;> simp [he]

theorem stagger_sub (x y : Cell) : stagger (x-y) = stagger y * stagger x := by
  have he := stagger_add y (x-y)
  rw [add_sub_cancel] at he
  conv_rhs => rw [he,← mul_assoc,stagger_unit,one_mul]

theorem number_square (x : X) : hop x x * hop x x = hop x x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro i
  funext σ
  simp only [occupation_action,number_action,and_self]

theorem joint_diag (h : TI ω) (x : Cell) : joint ω x x = rho ω := by
  let F : Finset Cell := {x}
  let i : ↥F := ⟨x,by simp [F]⟩
  have hm := h.1.valid.rep (inPatch F)
  have he := hm.word [(i,true),(i,false),(i,true),(i,false)]
  rw [joint_word,number_square,← hop_word,hm.word] at he
  exact (congrArg Complex.re he.symm).trans (diag_pair h x)

theorem joint_all (h : TI ω) (x y : Cell) :
    0 ≤ joint ω x y ∧ joint ω x y ≤ rho ω ∧ 2 * rho ω - 1 ≤ joint ω x y := by
  have hr (η) (hη : TI η) : 0 ≤ joint η x y ∧ joint η x y ≤ rho η := by
    by_cases he : x = y
    · rw [he,joint_diag hη]
      exact ⟨(rho_range hη.1).1,le_rfl⟩
    exact ⟨(joint_bounds hη he).1,(joint_bounds hη he).2.1⟩
  have hh := (hr _ h.holes).1
  rw [TI_joint_holes h] at hh
  exact ⟨(hr _ h).1,(hr _ h).2,by linarith⟩

theorem checker_formula (h : TI ω) (x y : Cell) :
    checkerCorr ω x y = stagger x * stagger y * (joint ω x y - rho ω + 1/4) := by
  have he (z : Cell) : (corr ω z z).re = rho ω := diag_pair h z
  rw [checkerCorr,he,he,add_self_div_two]

theorem checker_bound (h : TI ω) (x y : Cell) : |checkerCorr ω x y| ≤ 1/4 := by
  rw [checker_formula h,abs_mul,abs_mul,stagger_abs,stagger_abs,one_mul,one_mul]
  obtain ⟨h₀,h₁,h₂⟩ := joint_all h x y
  rw [abs_le]
  constructor <;> linarith

def spinZ (i : X) : Op X := hop i i - ((1/2:ℝ):ℂ) • (1 : Op X)

theorem spin_adjoint (i : X) : (spinZ i)ᴴ = spinZ i := by
  simp [spinZ,hop,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,ladder_adj]

theorem spinZ_pair (h : TI ω) (f : X ↪ Cell) (i j : X) :
    (moment (pull f ω) (spinZ i * spinZ j)).re = joint ω (f i) (f j) - rho ω + 1/4 := by
  have hm := h.1.valid.rep f
  have h1 : moment (pull f ω) 1 = 1 := by
    rw [← wordOp_nil,hm.word]
    exact h.1.valid.unit
  have h2 (i : X) : (moment (pull f ω) (hop i i)).re = rho ω := by
    rw [← hop_word,hm.word]
    exact diag_pair h (f i)
  have h3 : (moment (pull f ω) (hop i i * hop j j)).re = joint ω (f i) (f j) := by
    rw [← joint_word,hm.word]
    rfl
  simp only [spinZ,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    moment_sub,moment_smul,h1,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,h2,h3]
  ring

def checker (ω : State) (x : Cell) := checkerCorr ω 0 x

theorem checker_diff (h : TI ω) (x y : Cell) :
    checker ω (y - x) = checkerCorr ω x y := by
  have hj := joint_shift h x (y-x)
  rw [add_sub_cancel] at hj
  rw [checker,checker_formula h,checker_formula h,stagger_zero,one_mul,stagger_sub,← hj]

theorem checker_kernel (h : TI ω) : Gram.IsKernel (checker ω) := by
  intro F
  let f := inPatch F
  have hm := h.1.valid.rep f
  refine ⟨_,fun i => (stagger (f i) : ℂ) • spinZ i,hm,?_⟩
  intro i j
  change _ = checker ω (f j - f i)
  rw [checker_diff h,checker_formula h,Matrix.conjTranspose_smul,spin_adjoint,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,moment_smul,moment_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,spinZ_pair h]
  ring

theorem square_checker (h : TI ω) (F : Finset Cell) :
    Gram.square (checker ω) F = checkerWindow ω F := by
  simp only [Gram.square,Gram.cross,checker_diff h,checkerWindow]

theorem checker_weight (h : TI ω) : Gram.weight (checker ω) = bz ω := by
  simp only [Gram.weight,bz,square_checker h]

theorem bz_limit (h : TI ω) :
    Tendsto (fun L => checkerWindow ω (square L)) atTop (𝓝 (bz ω)) := by
  have he := (checker_kernel h).limit (fun x => (checker_bound h _ x).trans (by norm_num))
  simpa only [Gram.sample_window,square_checker h,checker_weight h,square_eq] using he

theorem bz_window (h : TI ω) (F : Finset Cell) (hF : F.Nonempty) :
    bz ω ≤ checkerWindow ω F := by
  rw [← checker_weight h,← square_checker h]
  exact (checker_kernel h).weight_le F hF

theorem bz_range (h : TI ω) : 0 ≤ bz ω ∧ bz ω ≤ 1/4 := by
  constructor
  · rw [← checker_weight h]
    exact Gram.weight_bound fun F _ => (checker_kernel h).nonneg F
  refine (bz_window h _ (Finset.singleton_nonempty 0)).trans ?_
  simp [checkerWindow,checker_formula h,joint_diag h]

end XY.Square
