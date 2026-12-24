module

public import XXZ.ThermalPair

/-!
# Two separated families of words and factorization from their pair moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


variable {X : Type}

abbrev JointTable (X : Type) := Word X → Word X → ℂ

def splitGen (m : JointTable X) (w v : Word X) (x y : ℂ) :=
  gen w x (fun u => gen v y (m u))

structure Separate (m : JointTable X) : Prop where
  unit : m [] [] = 1
  real : ∀ u v, (m u v).im = 0
  control : ∀ w v (x y : ℂ), 0 < x.im → 0 < y.im →
    1 ≤ spread w.length x 0 * (spread v.length y 0 * ‖splitGen m w v x y‖)

theorem split_cont (w v : Word X) (x y : ℂ) : Continuous (fun m => splitGen m w v x y) :=
  gen_cont w x (u := fun (m : JointTable X) u => gen v y (m u))
    (fun u => gen_cont v y (u := fun (m : JointTable X) => m u) (fun _ => continuous_apply_apply _ _))

variable {m : JointTable X}

theorem Separate.pair (h : Separate m) (w v : Word X) :
    Pair w.length v.length (splitGen m w v) := by
  refine ⟨fun _ => gen_deg w _,fun x => gen_fixed_deg w x (u := fun y u =>
    gen v y (m u)) (fun _ => gen_deg ..),?_,?_,?_⟩
  · intro x y hx hy he
    have hx' := h.control w v x y hx hy
    norm_num [he] at hx'
  · intro x y
    exact gen_real w x (fun _ => gen_real v y (fun _ => h.real _ _))
  · simp [splitGen,gen_zero,h.unit]

theorem split_y (w v : Word X) (x : ℂ) :
    dy (splitGen m w v) x 0 = gen w x (fun u => linear v (fun b => m u [b])) :=
  (gen_chain w x (fun y u => gen v y (m u)) _ (fun u => gen_deriv v (m u))).deriv

theorem split_zero (hm : m [] [] = 1) (w v : Word X)
    (h : ∀ a ∈ w, ∀ b ∈ v, m [a] [b] = m [a] [] * m [] [b]) :
    Pair.cross (splitGen m w v) 0 = 0 := by
  have hx : dx (splitGen m w v) 0 0 = linear w (fun a => m [a] []) := by
    simp only [dx,splitGen,gen_zero]
    exact (gen_deriv w (fun u => m u [])).deriv
  have hy : dx (dy (splitGen m w v)) 0 0 =
      linear w (fun a => linear v (fun b => m [a] [b])) := by
    simp only [dx,split_y]
    exact (gen_deriv w (fun u => linear v (fun b => m u [b]))).deriv
  rw [Pair.cross,hx,hy,split_y,gen_zero,show splitGen m w v 0 0 = 1 by simp [splitGen,gen_zero,hm],
    mul_one,sub_eq_zero,← linear_mul_right]
  refine linear_congr w fun a ha => ?_
  rw [← linear_mul]
  exact linear_congr v (h a ha)

theorem Separate.factor (h : Separate m) (w v : Word X)
    (hc : ∀ a ∈ w, ∀ b ∈ v, m [a] [b] = m [a] [] * m [] [b]) : m w v = m w [] * m [] v := by
  refine extract (m := m w) (n := fun u => m w [] * m [] u)
    (fun b => b ∈ v) ?_ v (fun _ hb => hb)
  intro t ht
  rw [gen_mul,mul_comm]
  refine extract (m := fun u => gen t 1 (m u)) (n := fun u => gen t 1 (m []) * m u [])
    (fun a => a ∈ w) ?_ w (fun _ ha => ha)
  intro l hl
  have he := (h.pair l t).independent (split_zero h.unit l t
    (fun a ha b hb => hc a (hl a ha) b (ht b hb))) 1 1
  rw [gen_mul,mul_comm]
  simpa only [splitGen,gen_zero] using he

end XY.Square.Upper.Generating
