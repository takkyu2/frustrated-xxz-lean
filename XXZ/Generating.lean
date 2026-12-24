module

public import XXZ.Independence
public import XXZ.RealPath

/-!
# Two groups of signed insertions in a table of word expectations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


open Complex

variable {X : Type} {m n : Table X}

def coeff (a : X × Bool) : ℂ := if a.2 then -1 else 1

theorem coeff_ne (a : X × Bool) : coeff a ≠ 0 := by unfold coeff; split <;> norm_num

def gen : Word X → ℂ → Table X → ℂ
  | [],_,f => f []
  | a::w,x,f => gen w x f + x * (coeff a * gen w x (fun u => f (a::u)))

def two (m : Table X) (w v : Word X) (x y : ℂ) :=
  gen w x (fun u => gen v y (fun t => m (u++t)))

theorem gen_zero (w : Word X) (m : Table X) : gen w 0 m = m [] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [gen,ih]

theorem gen_mul (w : Word X) (x c : ℂ) (m : Table X) :
    gen w x (fun u => c*m u) = c * gen w x m := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih =>
    rw [gen,gen,ih,ih (fun u => m (a::u))]
    ring

theorem gen_real (w : Word X) (x : ℝ) (h : ∀ u, (m u).im = 0) :
    (gen w x m).im = 0 := by
  induction w generalizing m with
  | nil => exact h _
  | cons a w ih =>
    have ha : (coeff a).im = 0 := by unfold coeff; split <;> simp
    rw [gen,add_im,mul_im,mul_im,ha,ofReal_im,ih h,ih (fun u => h (a::u))]
    ring

theorem gen_cont {α : Type} [TopologicalSpace α] {u : α → Table X}
    (w : Word X) (x : ℂ) (h : ∀ v, Continuous fun i => u i v) :
    Continuous fun i => gen w x (u i) := by
  induction w generalizing u with
  | nil => exact h []
  | cons a w ih =>
    simp only [gen]
    exact (ih h).add ((ih (u := fun i v => u i (a::v)) (fun v => h _)).const_mul _ |>.const_mul _)

theorem two_cont (w v : Word X) (x y : ℂ) : Continuous (fun m => two m w v x y) := by
  unfold two
  exact gen_cont w x (u := fun (m : Table X) u => gen v y (fun t => m (u++t)))
    (fun u => gen_cont v y (u := fun (m : Table X) t => m (u++t)) (fun t => continuous_apply _))

theorem gen_deg (w : Word X) (m : Table X) : Deg w.length (fun x => gen w x m) := by
  induction w generalizing m with
  | nil => exact Deg.const _ _
  | cons a w ih =>
    simp only [gen,List.length_cons]
    have hd : Deg 1 (fun x => x) := by simpa using Deg.linear 0 1
    refine ((ih m).mono (by omega)).add ?_
    rw [add_comm]
    exact hd.mul ((ih _).const_mul _)

theorem gen_fixed_deg (w : Word X) (x : ℂ) {u : ℂ → Table X} {d : ℕ}
    (h : ∀ v, Deg d (fun y => u y v)) : Deg d (fun y => gen w x (u y)) := by
  induction w generalizing u with
  | nil => exact h []
  | cons a w ih =>
    simp only [gen]
    exact (ih h).add (((ih (u := fun y v => u y (a::v)) (fun v => h _)).const_mul _).const_mul _)

structure StableTable (m : Table X) : Prop where
  unit : m [] = 1
  real : ∀ w, (m w).im = 0
  control : ∀ w v (x y : ℂ), 0 < x.im → 0 < y.im →
    1 ≤ spread w.length x 0 * (spread v.length y 0 * ‖two m w v x y‖)

theorem closed : IsClosed {m : Table X | StableTable m} := by
  have he : {m : Table X | StableTable m} = {m | m [] = 1} ∩
      {m | ∀ w, (m w).im = 0} ∩
      {m | ∀ w v (x y : ℂ), 0 < x.im → 0 < y.im →
        1 ≤ spread w.length x 0 * (spread v.length y 0 * ‖two m w v x y‖)} := by
    ext m
    exact ⟨fun h => ⟨⟨h.unit,h.real⟩,h.control⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) ?_) ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const
      (continuous_const.mul (continuous_const.mul (two_cont ..).norm))

theorem StableTable.pair (h : StableTable m) (w v : Word X) :
    Pair w.length v.length (two m w v) := by
  refine ⟨fun _ => gen_deg w _,fun x => gen_fixed_deg w x (u := fun y u =>
    gen v y (fun t => m (u++t))) (fun _ => gen_deg ..),?_,?_,?_⟩
  · intro x y hx hy he
    have hx' := h.control w v x y hx hy
    norm_num [he] at hx'
  · intro x y
    exact gen_real w x (fun _ => gen_real v y (fun _ => h.real _))
  · simp [two,gen_zero,h.unit]

end XY.Square.Upper.Generating
