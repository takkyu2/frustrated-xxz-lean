module

public import J1J2.TorusDrive
public import J1J2.Periodic

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset


namespace TorusWindow

open Pulse.Axis
open scoped ComplexOrder
variable {L : ℕ} {t K g : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {X : Type} [Fintype X] {φ : Wave X} {P Q : Op X}

def Representation (q : Bool) (ψ : Wave (Site L)) (k : Cell → ℝ) :=
  ∀ x y : Cell, (ev ψ (Momentum.axis q (project L x) * Momentum.axis q (project L y))).re =
    k (y-x)

theorem represent (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (h : BoxGround t K g ψ) (q : Bool) :
    Representation q ψ (kernel q (inBox L ψ)) := by
  have hs (i : Site L) (w : Word Cell) :
      pureMoments ψ (relabel (shiftMap L i) w) = inBox L ψ w := by
    have h0 := move_moment (Equiv.addLeft i) ψ (relabel (project L) w)
    have hx : pureMoments (move (Equiv.addLeft i) ψ) = pureMoments ψ :=
      phase_identical ((h.translate i).unique h hl ht hk hg hu)
    rw [relabel_comp,hx] at h0
    exact h0
  intro x y
  let i := project L x
  let j := project L y
  have ha : shiftMap L i 0 = i := by simp [shiftMap]
  have hb : shiftMap L i (y-x) = j := by simp [shiftMap,project_sub,i,j]
  cases q
  · have hw (a b : Bool) :
        ev ψ (ladder i a * ladder j b) = inBox L ψ [(0,a),(y-x,b)] := by
      rw [← hs i,pureMoments]
      simp only [relabel_cons,relabel_nil,ha,hb,wordOp_cons,wordOp_nil,mul_one]
    change (ev ψ (spinX i * spinX j)).re = transverseKernel (inBox L ψ) (y-x)
    simp only [spinX,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      ev_smul,ev_add,hw,transverseKernel,Complex.add_re,Complex.re_ofReal_mul]
    ring
  · have h0 : (ev ψ (hop i i)).re = (corr (inBox L ψ) 0 0).re := by
      rw [← pair_pure,corr,← hs i]
      simp only [pair,relabel_cons,relabel_nil,ha]
    have h1 : (ev ψ (hop j j)).re = (corr (inBox L ψ) (y-x) (y-x)).re := by
      rw [← pair_pure,corr,← hs i]
      simp only [pair,relabel_cons,relabel_nil,hb]
    have h2 : (ev ψ (hop i i * hop j j)).re = joint (inBox L ψ) 0 (y-x) := by
      rw [joint,← hs i,← joint_word]
      simp only [relabel_cons,relabel_nil,ha,hb]
      rfl
    have hz : color L i * color L j = stagger (y-x) := by
      rw [← hb,shiftMap,color_project hl,← mul_assoc,color_unit,one_mul]
    change (ev ψ (((color L i:ℝ):ℂ) • spinZ i * ((color L j:ℝ):ℂ) • spinZ j)).re =
      checker (inBox L ψ) (y-x)
    simp only [checker,checkerCorr,stagger_zero,one_mul,← hz,spinZ,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,ev_sub,ev_smul,ev_one,h.1,Complex.sub_re,
      Complex.re_ofReal_mul,Complex.ofReal_re,h0,h1,h2]
    ring

variable {k : Cell → ℝ} {F : Finset Cell}

theorem Representation.even (h : Representation q ψ k) (x : Cell) : k (-x) = k x := by
  have hh := ev_adjoint ψ (Momentum.axis q (project L 0) * Momentum.axis q (project L x))
  rw [conjTranspose_mul,Momentum.adj,Momentum.adj] at hh
  have he := congrArg Complex.re hh
  simpa only [h _ _,Complex.conj_re,zero_sub,sub_zero] using he

theorem Representation.period (h : Representation q ψ k) (x : Cell) :
    k x = k (liftSite L (project L x)) := by
  have he (y : Cell) := h 0 y
  simp only [sub_zero] at he
  rw [← he,← he (liftSite L (project L x)),section_eq]

theorem Representation.cross (h : Representation q ψ k) (i j : X → Cell) :
    (ev ψ (blockSpin q (project L ∘ i) * blockSpin q (project L ∘ j))).re =
      Gram.cross k i j := by
  simp only [blockSpin,Function.comp_apply,sum_mul,mul_sum,ev_sum,Complex.re_sum,h _ _,Gram.cross]
  rw [sum_comm]

theorem Representation.peak (h : Representation q ψ k) (F : Finset Cell) (z : Cell) :
    Instrument.shifted k F z ≤ Gram.square k F := by
  have he := Gram.compare_op (rep_pure ψ) (blockSpin q (project L ∘ inPatch F))
    (blockSpin q (project L ∘ Gram.translated z F)) 1 1
  have hh : Gram.cross k (Gram.translated z F) (Gram.translated z F) = Gram.cross k (inPatch F) (inPatch F) := by
    simp [Gram.cross,Gram.translated]
  rw [moment_pure,moment_pure,moment_pure,adjoint,adjoint,h.cross,h.cross,h.cross,hh] at he
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change _ ≤ Gram.cross k (inPatch F) (inPatch F)
  linarith only [he]

theorem control (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hp : 0 < Instrument.weight q t K)
    (h : BoxGround t K g ψ) :
    Control L (kernel q (inBox L ψ)) (charge q t K g) := by
  have hr := represent hl ht hk hg hu h q
  refine ⟨charge_nonneg ht.le hk hg hu hp,hr.even,hr.period,hr.peak,?_⟩
  intro S hf hi a u
  have hinj (z : Cell) : Function.Injective (project L ∘ Gram.translated z S) := by
    intro i j he
    change project L (z + i.val) = project L (z + j.val) at he
    rw [project_add,project_add] at he
    exact hi (add_left_cancel he)
  have hv : Function.Injective (project L ∘ inPatch S) := hi
  let v : S ↪ Site L := ⟨_,hv⟩
  let w (z : Cell) : S ↪ Site L := ⟨_,hinj z⟩
  have he := response hl ht.le hk hg hu hp h a v (w u)
  have hb : (fun x => w u x + project L (step a)) = (w (u+step a) : S → Site L) := by
    funext i
    change project L (u + i.val) + project L (step a) = project L (u+step a+i.val)
    rw [← project_add,add_right_comm]
  rw [test,hb,Matrix.mul_sub,ev_sub,Complex.sub_re,Fintype.card_coe] at he
  dsimp only [v,w,Function.Embedding.coeFn_mk] at he
  rw [hr.cross,hr.cross] at he
  have hF : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hf
  unfold Instrument.shifted
  rw [← sub_div]
  field_simp
  linarith only [he]


theorem kernel_gauge (hl : Even (L+3)) (ψ : Wave (Site L)) (q : Bool) :
    kernel q (inBox L (phased (checkerPhase L) ψ)) = kernel q (twist (inBox L ψ)) := by
  have he (x : Cell) : color L (project L x) = stagger x := by
    simpa [color,show liftSite L 0 = 0 by simp [liftSite]] using color_project hl 0 x
  have hw (x y : Cell) (a b : Bool) :
      inBox L (phased (checkerPhase L) ψ) [(x,a),(y,b)] =
        twist (inBox L ψ) [(x,a),(y,b)] := by
    rw [twist_pair]
    simp [inBox,← phase_moments _ checker_norm,rotate,wordPhase,checkerPhase,he,mul_assoc]
  funext x
  cases q
  · simp only [kernel,Bool.false_eq_true,ite_false,transverseKernel,hw]
  · have hj (x y : Cell) :
        joint (inBox L (phased (checkerPhase L) ψ)) x y = joint (inBox L ψ) x y := by
      have hh (i : Site L) : conj (checkerPhase L i) * checkerPhase L i = 1 :=
        (mul_comm _ _).trans (unit_mul_conj (checker_norm i))
      simp [joint,inBox,← phase_moments _ checker_norm,rotate,wordPhase,hh]
    simp only [kernel,ite_true,checker,checkerCorr,hj,twist_joint,corr,hw]


end TorusWindow
end FrustratedXXZ
