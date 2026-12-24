module

public import J1J2.Isolate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t K g : ℝ} {R : Subalgebra ℂ (Op (Site L))}

theorem isolate_row (t K : ℝ) (x p : Site L) (b : Bool) (hn : ∀ y, y ≠ y+p) :
    isolate x b (∑ y, edgeH t K y (y+p)) =
      (-(t:ℂ)) • (ladder (x+p) b + ladder (x-p) b) := by
  have he (y : Site L) : isolate x b (edgeH t K y (y+p)) =
      (if y = x then (-(t:ℂ)) • ladder (x+p) b else 0) +
      (if y = x-p then (-(t:ℂ)) • ladder (x-p) b else 0) := by
    by_cases h : y = x
    · subst y
      have hs : x ≠ x-p := fun e => hn x (eq_sub_iff_add_eq.mp e).symm
      rw [ite_eq_left rfl,ite_eq_right hs,add_zero,isolate_edge (hn x)]
    rw [ite_eq_right h,zero_add]
    split
    · subst y
      rw [sub_add_cancel,edgeH_swap,isolate_edge (Ne.symm h)]
    rename_i h'
    exact isolate_off (Ne.symm h) (fun e => h' (eq_sub_iff_add_eq.mpr e.symm)) _ _ _
  rw [map_sum]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,smul_add]

theorem isolate_layer (t K : ℝ) (x : Site L) (b : Bool) (d : Bool → Cell)
    (hn : ∀ y a, y ≠ y + project L (d a)) :
    isolate x b (layerH L d t K) = (-(t:ℂ)) •
      (ladder (x+project L (d true)) b + ladder (x-project L (d true)) b +
       (ladder (x+project L (d false)) b + ladder (x-project L (d false)) b)) := by
  rw [layerH,Fintype.sum_bool,map_add,isolate_row _ _ _ _ _ (fun y => hn y true),
    isolate_row _ _ _ _ _ (fun y => hn y false)]
  module

def lateral (g : ℝ) (k j : Coord L) (b : Bool) :=
  ladder (k,j) b - (g:ℂ) • (ladder (k,j+1) b + ladder (k,j-1) b)

theorem isolated (t K g : ℝ) (k j : Coord L) (b : Bool) :
    isolate (k,j) b (boxH L t K g) = (-(t:ℂ)) •
      (lateral g (k+1) j b + lateral g (k-1) j b +
       (ladder (k,j+1) b + ladder (k,j-1) b)) := by
  have hn (x : Site L) (a : Bool) : x ≠ x + project L (diagStep a) := by
    have : Fact (1 < L+3) := ⟨by omega⟩
    intro he
    have hx := congrArg Prod.fst he
    cases a <;> simp [diagStep,step,project] at hx
  rw [boxH,map_add,map_smul,isolate_layer _ _ _ _ _ (neighbor_ne L),isolate_layer _ _ _ _ _ hn]
  simp [lateral,diagStep,step,project,Prod.mk_add_mk,sub_eq_add_neg]
  module

def Column (R : Subalgebra ℂ (Op (Site L))) (k : Coord L) :=
  ∀ j, Knows R (k,j)

theorem next_lateral (ht : 0 < t) (hh : boxH L t K g ∈ R) {k : Coord L}
    (hl : Column R (k-1)) (hc : Column R k) (j : Coord L) (b : Bool) :
    lateral g (k+1) j b ∈ R := by
  have hi := isolate_mem (hc j) b hh
  rw [isolated] at hi
  have hz : (-(t:ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')
  have hy := R.smul_mem hi (-(t:ℂ))⁻¹
  rw [inv_smul_smul₀ hz] at hy
  have hx : lateral g (k-1) j b ∈ R :=
    R.sub_mem (hl j b) (R.smul_mem (R.add_mem (hl (j+1) b) (hl (j-1) b)) _)
  have h := R.sub_mem (R.sub_mem hy (R.add_mem (hc (j+1) b) (hc (j-1) b))) hx
  rwa [add_sub_cancel_right,add_sub_cancel_right] at h

/-- Strict diagonal dominance along a column holds for every linear functional vanishing on the generated operator algebra. -/
theorem lateral_mem (hg : 0 ≤ g) (hu : g < 1/2) {k : Coord L} (b : Bool)
    (h : ∀ j, lateral g k j b ∈ R) (j : Coord L) : ladder (k,j) b ∈ R := by
  by_contra hn
  obtain ⟨f,hf,hL⟩ := Submodule.exists_le_ker_of_notMem
    (p:=R.toSubmodule) (v:=ladder (k,j) b) hn
  let v (i : Coord L) := f (ladder (k,i) b)
  have he (i : Coord L) : v i = (g:ℂ)*(v (i+1) + v (i-1)) := by
    have hm : f (lateral g k i b) = 0 := hL (h i)
    rwa [lateral,map_sub,map_smul,map_add,smul_eq_mul,sub_eq_zero] at hm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    (Finset.univ_nonempty)
  have hmax (r) : ‖v r‖ ≤ ‖v i‖ := hi r (Finset.mem_univ r)
  have hp : 0 < ‖v i‖ := (norm_pos_iff.mpr hf).trans_le (hmax j)
  have hx : ‖v i‖ ≤ g * (‖v i‖ + ‖v i‖) := calc
    _ = g * ‖v (i+1) + v (i-1)‖ := by
      rw [he i,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hmax _) (hmax _))) hg
  nlinarith only [mul_pos (sub_pos.mpr hu) hp,hx]

theorem propagate (ht : 0 < t) (hg : 0 ≤ g) (hu : g < 1/2) (hh : boxH L t K g ∈ R)
    (h0 : Column R 0) (h1 : Column R 1) : ∀ x, Knows R x := by
  have he (n : ℕ) : Column R (n : Coord L) ∧ Column R ((n : Coord L)+1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_add] using And.intro h0 h1
    | succ n ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2,fun j b => lateral_mem hg hu b ?_ j⟩
      intro i
      exact next_lateral ht hh (by rw [add_sub_cancel_right]; exact ih.1) ih.2 i b
  rintro ⟨k,j⟩
  have hk := (he k.val).1
  rw [ZMod.natCast_zmod_val] at hk
  exact hk j

theorem full_control {ψ : Wave (Site L)} {e : Even (L+3)}
    (hp : ((line e false 0).pack ψ).PosSemidef)
    (hm : BoxGround t K g ψ) (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    ∀ x, Knows (stableHalf (line e false 0) ψ) x := by
  apply propagate ht hg hu (stable_hamiltonian hp hm ht hk hg hu)
  · intro j
    have h0 : near false (0 : Site L) (0,j) := by simp [near,side,shiftAxis]
    exact left_knows (line e false 0) ψ ⟨_,h0⟩
  intro j
  have h1 : near false (0 : Site L) (1,j) := by
    have : Fact (1 < L+3) := ⟨by omega⟩
    simp [near,side,shiftAxis,ZMod.val_one]
  exact left_knows (line e false 0) ψ ⟨_,h1⟩

end FrustratedXXZ
