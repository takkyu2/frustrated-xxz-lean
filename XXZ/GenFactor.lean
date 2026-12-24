module

public import XXZ.Generating

/-!
# Independence of all words from independence of the individual letters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


variable {X : Type} {m n : Table X}

def linear : Word X → (X × Bool → ℂ) → ℂ
  | [],_ => 0
  | a::w,f => linear w f + coeff a * f a

theorem linear_congr (w : Word X) {f g : X × Bool → ℂ} (h : ∀ a ∈ w, f a = g a) :
    linear w f = linear w g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [linear,linear,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),h a List.mem_cons_self]

theorem linear_mul (w : Word X) (c : ℂ) (f : X × Bool → ℂ) :
    linear w (fun a => c * f a) = c * linear w f := by
  induction w with
  | nil => simp [linear]
  | cons a w ih => rw [linear,linear,ih]; ring

theorem linear_mul_right (w : Word X) (f : X × Bool → ℂ) (c : ℂ) :
    linear w (fun a => f a * c) = linear w f * c := by
  simp_rw [mul_comm _ c,linear_mul]

theorem gen_deriv (w : Word X) (m : Table X) :
    HasDerivAt (fun x => gen w x m) (linear w fun a => m [a]) 0 := by
  induction w generalizing m with
  | nil => exact hasDerivAt_const _ _
  | cons a w ih =>
    have hh := (ih m).add ((hasDerivAt_id' (0:ℂ)).mul
      ((ih (fun u => m (a::u))).const_mul (coeff a)))
    simpa only [gen,linear,gen_zero,one_mul,zero_mul,add_zero] using! hh

theorem gen_chain (w : Word X) (x : ℂ) (m : ℂ → Table X) (d : Table X)
    (hd : ∀ u, HasDerivAt (fun y => m y u) (d u) 0) :
    HasDerivAt (fun y => gen w x (m y)) (gen w x d) 0 := by
  induction w generalizing m d with
  | nil => exact hd []
  | cons a w ih =>
    simp only [gen]
    exact (ih m d hd).add (((ih (fun y u => m y (a::u)) (fun u => d (a::u))
      (fun u => hd _)).const_mul _).const_mul _)

theorem gen_y (w v : Word X) (x : ℂ) :
    dy (two m w v) x 0 = gen w x (fun u => linear v (fun b => m (u++[b]))) :=
  (gen_chain w x (fun y u => gen v y (fun t => m (u++t))) _
    (fun u => gen_deriv v (fun t => m (u++t)))).deriv

theorem cross_zero (hm : m [] = 1) (w v : Word X)
    (h : ∀ a ∈ w, ∀ b ∈ v, m [a,b] = m [a] * m [b]) :
    Pair.cross (two m w v) 0 = 0 := by
  have hx : dx (two m w v) 0 0 = linear w (fun a => m [a]) := by
    simp only [dx,two,gen_zero,List.append_nil]
    exact (gen_deriv w m).deriv
  have hy : dx (dy (two m w v)) 0 0 =
      linear w (fun a => linear v (fun b => m [a,b])) := by
    simp only [dx,gen_y]
    exact (gen_deriv w (fun u => linear v (fun b => m (u++[b])))).deriv
  rw [Pair.cross,hx,hy,gen_y,gen_zero,show two m w v 0 0 = 1 by simp [two,gen_zero,hm],
    mul_one,sub_eq_zero,← linear_mul_right]
  refine linear_congr w fun a ha => ?_
  rw [← linear_mul]
  exact linear_congr v (h a ha)

theorem extract (P : X × Bool → Prop)
    (h : ∀ w : Word X, (∀ a ∈ w, P a) → gen w 1 m = gen w 1 n)
    (w : Word X) (hw : ∀ a ∈ w, P a) : m w = n w := by
  induction w generalizing m n with
  | nil => exact h [] (by simp)
  | cons a w ih =>
    simp only [List.forall_mem_cons] at hw
    refine ih (m := fun u => m (a::u)) (n := fun u => n (a::u)) ?_ hw.2
    intro u hu
    have he := h (a::u) (List.forall_mem_cons.mpr ⟨hw.1,hu⟩)
    rw [gen,gen,h u hu,one_mul,one_mul] at he
    exact mul_left_cancel₀ (coeff_ne a) (add_left_cancel he)

theorem factor (h : StableTable m) (w v : Word X)
    (hc : ∀ a ∈ w, ∀ b ∈ v, m [a,b] = m [a] * m [b]) : m (w++v) = m w * m v := by
  refine extract (m := fun u => m (w++u)) (n := fun u => m w * m u)
    (fun b => b ∈ v) ?_ v (fun _ hb => hb)
  intro t ht
  rw [gen_mul,mul_comm]
  refine extract (m := fun u => gen t 1 (fun r => m (u++r))) (n := fun u => gen t 1 m * m u)
    (fun a => a ∈ w) ?_ w (fun _ ha => ha)
  intro l hl
  have he := (h.pair l t).independent (cross_zero h.unit l t
    (fun a ha b hb => hc a (hl a ha) b (ht b hb))) 1 1
  rw [gen_mul,mul_comm]
  simpa only [two,gen_zero,List.append_nil,List.nil_append] using he

end XY.Square.Upper.Generating
