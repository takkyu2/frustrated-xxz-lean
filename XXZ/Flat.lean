module

public import XXZ.Gradient

/-!
# Square summability of first differences and asymptotic invariance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {k : Cell → ℝ} {D : ℝ}

theorem Bound.squares (h : Bound k D) (a : Bool) (F : Finset Cell) :
    ∑ x : F, (k x.val - k (x.val + step a))^2 ≤ D := by
  let i : Unit ↪ Cell := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  let w (x : F) := k x.val - k (x.val + step a)
  have hh := h a i (inPatch F) (fun _ => 1) w
  have hz (x) : i x = 0 := rfl
  have hp (x : F) : inPatch F x = x.val := rfl
  simp only [edgeSum,hz,hp,w,one_mul,sub_zero,Fintype.sum_unique,one_pow,mul_one,← sq] at hh
  let s := ∑ x : F, (w x)^2
  change s^2 ≤ D*s at hh
  change s ≤ D
  by_contra! hc
  have hn : 0 ≤ D := by
    have hz := h a i i (fun _ => 1) (fun _ => 1)
    simp only [Fintype.sum_unique,one_pow,mul_one] at hz
    exact (sq_nonneg _).trans hz
  nlinarith

theorem Bound.decay (h : Bound k D) (a : Bool) :
    Tendsto (fun x => k (x + step a) - k x) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [eventually_cofinite]
  by_contra hnf
  obtain ⟨n,hn⟩ := exists_nat_gt (D/ε^2)
  obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq hnf n
  have hh : ∑ _ : F, ε^2 ≤ ∑ x : F, (k x.val - k (x.val + step a))^2 := by
    apply Finset.sum_le_sum
    intro x _
    have hx := not_lt.mp (hF x.property)
    rw [Real.dist_eq,sub_zero,abs_sub_comm] at hx
    exact (pow_le_pow_left₀ hε.le hx 2).trans_eq (sq_abs _)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hc,nsmul_eq_mul] at hh
  exact ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn).not_ge (hh.trans (h.squares a F))

theorem Bound.slide (h : Bound k D) (y : Cell) :
    Tendsto (fun x => k (x+y) - k x) cofinite (𝓝 0) := by
  let d := fun z x : Cell => k (x+z) - k x
  have he (a : Bool) (z : Cell) :
      Tendsto (fun x => d (z+step a) x - d z x) cofinite (𝓝 0) := by
    have hh := (h.decay a).comp (Equiv.addRight z).injective.tendsto_cofinite
    simpa only [d,← add_assoc,sub_sub_sub_cancel_right,Function.comp_def,
      Equiv.coe_addRight] using hh
  have heq := constant_of_steps (fun z => Tendsto (d z) cofinite (𝓝 0)) (fun a z => by
    apply propext
    constructor
    · intro hz
      simpa only [sub_sub_cancel,sub_zero] using hz.sub (he a z)
    · intro hz
      simpa only [sub_add_cancel,zero_add] using (he a z).add hz) y
  change Tendsto (d y) cofinite (𝓝 0)
  rw [heq]
  simp [d]

end XY.Square.Instrument
