module

public import XXZ.SphereProfile

/-!
# Spatial clustering survives arbitrary on-site spin rotations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

theorem spin_times (a b : ℝ) (z : ℂ) (ω : State) (v : Word Cell) :
    spin a b (fun u => ω u * z) v = spin a b ω v * z := by
  induction v generalizing ω with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,c⟩ := p
    have he (u) : prependWord u (fun w => ω w * z) = fun w => (prependWord u ω) w * z := rfl
    rw [spin,spin,he,he,he,ih,ih,ih,ih]
    ring

theorem spin_split (a b : ℝ) (ω η : State) (v : Word Cell) :
    spin a b (fun u => ω u - η u) v = spin a b ω v - spin a b η v := by
  induction v generalizing ω η with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,c⟩ := p
    have he (u) : prependWord u (fun w => ω w - η w) = fun w =>
      prependWord u ω w - prependWord u η w := rfl
    rw [spin,spin,spin,he,he,he,ih,ih,ih,ih]
    ring

theorem spin_small (a b : ℝ) {m : Cell → State}
    (h : ∀ v, Tendsto (fun x => m x v) cofinite (𝓝 0)) (w : Word Cell) :
    Tendsto (fun x => spin a b (m x) w) cofinite (𝓝 0) := by
  induction w generalizing m with
  | nil => exact h []
  | cons p w ih =>
    obtain ⟨i,c⟩ := p
    have hp (u) := ih (m := fun x => prependWord u (m x)) (fun v => h (u++v))
    simp only [spin]
    simpa only [mul_zero,sub_zero,add_zero] using
      (((hp [(i,c)]).const_mul ((a:ℂ)^2)).sub ((hp [(i,!c)]).const_mul ((b:ℂ)^2))).add
        (((ih h).sub ((hp [(i,true),(i,false)]).const_mul 2)).const_mul ((a:ℂ)*b))

theorem spin_product (a b : ℝ) (ω : State) (u v : Word Cell) :
    spin a b ω (u++v) = spin a b (fun p => spin a b (prependWord p ω) v) u := by
  induction u generalizing ω with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨i,c⟩ := p
    have he (q) : prependWord q (fun r => spin a b (prependWord r ω) v) =
        fun r => spin a b (prependWord r (prependWord q ω)) v := by
      funext r
      change spin a b (prependWord (q++r) ω) v = _
      apply congrArg (fun m => spin a b m v)
      funext s
      simp [prependWord]
    rw [List.cons_append,spin,spin,he,he,he,ih,ih,ih,ih]

theorem cluster_spin (a b : ℝ) (h : SpatialCluster ω) : SpatialCluster (spin a b ω) := by
  intro u v
  let m (x : Cell) (p : Word Cell) :=
    spin a b (prependWord p ω) (plane.word x v) - ω p * spin a b ω (plane.word x v)
  have he (p : Word Cell) : Tendsto (fun x => m x p) cofinite (𝓝 0) := by
    let F (x : Cell) := fun q => ω (p++plane.word x q) - ω (plane.word x q) * ω p
    have ht (q) : Tendsto (fun x => F x q) cofinite (𝓝 0) := by
      apply (h p q).congr
      intro x
      rw [mul_comm]
      rfl
    apply (spin_small a b ht v).congr
    intro x
    unfold F m
    rw [spin_split,spin_times,Shifts.word,spin_relabel,spin_relabel,mul_comm]
    rfl
  apply (spin_small a b he u).congr
  intro x
  unfold m
  rw [spin_split,spin_times,spin_product]
  rfl

theorem word_unit (q : Cell → ℂ) (hq : ∀ i, ‖q i‖ = 1) (w : Word Cell) :
    ‖wordPhase q w‖ = 1 := by
  induction w with
  | nil => simp [wordPhase]
  | cons p w ih =>
    change ‖(if p.2 then conj (q p.1) else q p.1) * wordPhase q w‖ = 1
    rw [norm_mul,ih]
    split <;> simp [hq]

theorem cluster_rotate (q : Cell → ℂ) (hq : ∀ i, ‖q i‖ = 1) (h : SpatialCluster ω) :
    SpatialCluster (rotate q ω) := by
  intro u v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp (h u v)).congr
  intro x
  have he (w) : wordPhase q (u++w) = wordPhase q u * wordPhase q w := by simp [wordPhase]
  simp only [rotate,he,mul_mul_mul_comm (wordPhase q u) (ω u),← mul_sub,norm_mul,
    word_unit q hq,one_mul]

theorem cluster_orbit (ht : 0 < t) (he : Top t η) (hw : ω ∈ spinOrbit η) :
    SpatialCluster ω := by
  obtain ⟨a,b,z,_,hz,rfl⟩ := mem_orbit.mp hw
  apply cluster_rotate _ (fun _ => hz)
  apply cluster_rotate _ sign_unit
  apply cluster_spin
  apply cluster_rotate _ sign_unit
  intro u v
  simp only [he.1.1.2]
  simpa only [sub_self] using (Pulse.Iso.top_clusters ht
    (abs_of_pos (by positivity : 0 < 2*t)).le he.1 he.2 u v).sub_const (η u * η v)

end Neel

end XY.Square
