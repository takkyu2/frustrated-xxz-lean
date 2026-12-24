module

public import XXZ.States

/-!
# A real Gram kernel, its Følner limit and the exact infimum over nonempty windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open Set

namespace Gram

/-- Real parts suffice for identifying the squared norm of a spatial average. -/
def IsKernel (f : Cell → ℝ) : Prop :=
  ∀ F : Finset Cell, ∃ (m : Table F) (A : F → Op F), Rep m ∧
    ∀ i j, (moment m ((A i)ᴴ * A j)).re = f (j.val - i.val)

def cross {X Y : Type} [Fintype X] [Fintype Y] (f : Cell → ℝ) (u : X → Cell) (v : Y → Cell) :=
  ∑ i, ∑ j, f (v j - u i)

def square (f : Cell → ℝ) (F : Finset Cell) :=
  cross f (fun i : F => i.val) (fun i : F => i.val) / (F.card:ℝ)^2

def weight (f : Cell → ℝ) :=
  sInf {a | ∃ F : Finset Cell, F.Nonempty ∧ a = square f F}

variable {f : Cell → ℝ} {X Y : Type} [Fintype X] [Fintype Y]

theorem expand {F : Finset Cell} {m : Table F} {A : F → Op F}
    (he : ∀ i j, (moment m ((A i)ᴴ * A j)).re = f (j.val - i.val)) (u : X ↪ F) (v : Y ↪ F) :
    (moment m ((∑ i, A (u i))ᴴ * (∑ j, A (v j)))).re =
      cross f (u.trans (inPatch F)) (v.trans (inPatch F)) := by
  simp only [Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,moment_sum,Complex.re_sum,he]
  rw [Finset.sum_comm]
  rfl

theorem compare_op {T : Type} [Fintype T] {m : Table T} (h : Rep m)
    (A B : Op T) (a b : ℝ) :
    2*a*b*(moment m (Aᴴ * B)).re ≤
      a^2 * (moment m (Aᴴ * A)).re + b^2 * (moment m (Bᴴ * B)).re := by
  have hh : (moment m (Bᴴ * A)).re = (moment m (Aᴴ * B)).re := by
    have ha := h.adj (Aᴴ * B)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at ha
    rw [ha,Complex.conj_re]
  have hp := h.square ((a:ℂ) • A - (b:ℂ) • B)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,moment_sub,moment_smul,Complex.star_def,Complex.conj_ofReal,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hh] at hp
  linarith

theorem IsKernel.compare (h : IsKernel f) (u : X ↪ Cell) (v : Y ↪ Cell) (a b : ℝ) :
    2*a*b*cross f u v ≤ a^2*cross f u u + b^2*cross f v v := by
  obtain ⟨F,i,j,hi,hj⟩ := pick_union u v
  obtain ⟨m,A,hm,he⟩ := h F
  have hc := compare_op hm (∑ k, A (i k)) (∑ k, A (j k)) a b
  rw [expand he,expand he,expand he,hi,hj] at hc
  exact hc

theorem IsKernel.nonneg (h : IsKernel f) (F : Finset Cell) : 0 ≤ square f F := by
  apply div_nonneg _ (sq_nonneg _)
  have hc := h.compare (inPatch F) (inPatch F) 0 1
  simpa [inPatch] using hc

theorem IsKernel.weight_le (h : IsKernel f) (F : Finset Cell) (hF : F.Nonempty) :
    weight f ≤ square f F := by
  unfold weight
  refine csInf_le ?_ ⟨F,hF,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨G,_,rfl⟩
  exact h.nonneg G

theorem weight_bound {c : ℝ} (hb : ∀ F : Finset Cell, F.Nonempty → c ≤ square f F) :
    c ≤ weight f := by
  apply le_csInf
  · exact ⟨_,{0},Finset.singleton_nonempty _,rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  exact hb _ hF

theorem sample_eq (f : Cell → ℝ) (L : ℕ) :
    sample L f = cross f (liftSite L) (liftSite L) / (volume L)^2 := by
  simp only [cross,sample,block_formula,← Finset.sum_div,div_div,pow_two]

theorem square_mapped (f : Cell → ℝ) (u : X ↪ Cell) :
    square f (Finset.univ.map u) = cross f u u / (Fintype.card X:ℝ)^2 := by
  unfold square cross
  let e : X ≃ ↥(Finset.univ.map u) := Equiv.ofBijective
    (fun i => ⟨u i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => u.injective (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨i,rfl⟩⟩
  rw [Finset.card_map,Finset.card_univ,← e.sum_comp]
  simp only [← e.sum_comp]
  rfl

theorem sample_window (f : Cell → ℝ) (L : ℕ) :
    sample L f = square f (Finset.univ.map (liftSite L)) := by
  rw [square_mapped,sample_eq]
  rfl

theorem sample_slide (h : ∀ x, |f x| ≤ 1) (y : Cell) :
    Tendsto (fun L => sample L (fun x => f (x+y)) - sample L f) atTop (𝓝 0) := by
  let D := fun (y : Cell) L => sample L (fun x => f (x+y)) - sample L f
  have he (a : Bool) (z : Cell) :
      Tendsto (fun L => D (z+step a) L - D z L) atTop (𝓝 0) := by
    let g := fun x : Cell => (f (x+z) : ℂ)
    have hb : ∀ x, ‖g x‖ ≤ 1 := fun x => by simpa [g] using h (x+z)
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (sample_shift_step g hb a)
    simpa only [Function.comp_def,Complex.sub_re,sample_re,g,Complex.ofReal_re,D,
      sub_sub_sub_cancel_right,Complex.zero_re,add_right_comm _ (step a),← add_assoc] using ht
  have heq := constant_of_steps (fun z => Tendsto (D z) atTop (𝓝 0)) (fun a z => by
    apply propext
    constructor
    · intro hz
      simpa only [sub_sub_cancel,sub_zero] using hz.sub (he a z)
    · intro hz
      simpa only [sub_add_cancel,zero_add] using (he a z).add hz) y
  change Tendsto (D y) atTop (𝓝 0)
  rw [heq]
  simp [D]

def translated (z : Cell) (F : Finset Cell) : F ↪ Cell :=
  (inPatch F).trans (Equiv.addLeft z).toEmbedding

theorem IsKernel.pair_bound (h : IsKernel f) (F : Finset Cell) (hF : F.Nonempty)
    (L : ℕ) (z : Cell) :
    2 * cross f (liftSite L) (translated z F) / (volume L * F.card) ≤ sample L f + square f F := by
  have hh : cross f (translated z F) (translated z F) =
      cross f (fun i : F => i.val) (fun i : F => i.val) := by simp [cross,translated,inPatch]
  have hc := h.compare (liftSite L) (translated z F) (F.card : ℝ) (volume L)
  rw [hh] at hc
  rw [sample_eq, square]
  have hv := volume_pos L
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  field_simp
  linarith only [hc]

theorem sample_cross (f : Cell → ℝ) (L : ℕ) (F : Finset Cell) :
    ∑ j, cross f (liftSite L) (translated (liftSite L j) F) =
      (volume L)^2 * ∑ z : F, sample L (fun x => f (x+z.val)) := by
  have hv : volume L ≠ 0 := (volume_pos L).ne'
  simp only [sample_eq, Finset.mul_sum, mul_div_cancel₀ _ (pow_ne_zero 2 hv)]
  unfold cross
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [translated,inPatch,sub_add_eq_add_sub]

theorem IsKernel.bound (h : IsKernel f) (F : Finset Cell) (hF : F.Nonempty) (L : ℕ) :
    2 * ∑ z : F, (sample L (fun x => f (x+z.val)) - sample L f) + F.card * sample L f ≤
      F.card * square f F := by
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun j _ => h.pair_bound F hF L (liftSite L j)
  rw [← Finset.sum_div,← Finset.mul_sum,sample_cross,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hc
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  have hv := volume_pos L
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  change 2 * _ / (volume L * (F.card:ℝ)) ≤ volume L * _ at hc
  field_simp at hc
  linarith only [hc]

theorem IsKernel.limit (h : IsKernel f) (hf : ∀ x, |f x| ≤ 1) :
    Tendsto (fun L => sample L f) atTop (𝓝 (weight f)) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun L => ?_,?_⟩
  · rw [sample_window]
    exact ha.trans_le (h.weight_le _ Finset.univ_nonempty.map)
  intro b hb
  have hn : {a | ∃ F : Finset Cell, F.Nonempty ∧ a = square f F}.Nonempty :=
    ⟨_,{0},Finset.singleton_nonempty _,rfl⟩
  obtain ⟨w,⟨F,hF,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn hb
  have hd : Tendsto (fun L => ∑ z : F, (sample L (fun x => f (x+z.val)) - sample L f))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := (Finset.univ : Finset F)) (fun z _ => sample_slide hf z.val)
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hk : (F.card:ℝ) * (square f F - b) < 2*0 := by
    rw [mul_zero]
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt)
  filter_upwards [(hd.const_mul 2).eventually (lt_mem_nhds hk)] with L hL
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hL,h.bound F hF L]

end Gram
end XY.Square
