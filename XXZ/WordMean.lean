module

public import XXZ.Links
public import XXZ.TopState

/-!
# From two-letter clustering to full word clustering in spatial mean
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


open Finset

variable {ω : State}

def doubled (b : Bool) (w : Word Cell) := relabel (fun z => (z,b)) w

def position (x : Cell) (i : Layers) := if i.2 then x+i.1 else i.1

def twin (ω : State) (x : Cell) : Table Layers := fun w => ω (relabel (position x) w)

theorem split_left (w : Word Cell) (x : Cell) :
    relabel (position x) (doubled false w) = w := by
  simp [doubled,position,Function.comp_def,relabel]

theorem split_right (w : Word Cell) (x : Cell) :
    relabel (position x) (doubled true w) = plane.word x w := by
  rw [doubled,relabel_comp]; rfl

theorem split_distance (h : TI ω) (w v : Word Cell) (x : Cell) :
    distance (doubled false w) (doubled true v) (twin ω x) =
      ‖ω (w ++ plane.word x v) - ω w * ω v‖ := by
  simp only [distance,twin,relabel_append,split_left,split_right]
  rw [show ω (plane.word x v) = ω v from h.2 x v]

theorem exists_side {b : Bool} {w : Word Cell} {a : Layers × Bool}
    (ha : a ∈ (doubled b w).toFinset) : ∃ z : Cell × Bool, a = ((z.1,b),z.2) := by
  obtain ⟨z,_,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact ⟨z,he.symm⟩

def MeanPair (ω : State) :=
  ∀ a b : Cell × Bool,
  Tendsto (fun L => sample L (fun x => ‖ω ([a] ++ plane.word x [b]) - ω [a]*ω [b]‖))
    atTop (𝓝 0)

theorem sample_total {ι : Type} (L : ℕ) (s : Finset ι) (f : Cell → ι → ℝ) :
    sample L (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, sample L (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp [sample_const]
  | insert i s hi ih => simp only [sum_insert hi,sample_add,ih]

theorem links_limit (h : TI ω) (hp : MeanPair ω) (w v : Word Cell) :
    Tendsto (fun L => sample L
      (fun x => links (doubled false w) (doubled true v) (twin ω x))) atTop (𝓝 0) := by
  let f := fun x a b => ‖twin ω x [a,b] - twin ω x [a]*twin ω x [b]‖
  have hh (a) (ha : a ∈ (doubled false w).toFinset)
      (b) (hb : b ∈ (doubled true v).toFinset) :
      Tendsto (fun L => sample L (fun x => f x a b)) atTop (𝓝 0) := by
    obtain ⟨z,rfl⟩ := exists_side ha
    obtain ⟨u,rfl⟩ := exists_side hb
    have he (x) : f x ((z.1,false),z.2) ((u.1,true),u.2) =
        ‖ω ([z] ++ plane.word x [u]) - ω [z]*ω [u]‖ := split_distance h [z] [u] x
    simp_rw [he]
    exact hp z u
  have he := tendsto_finsetSum _ (fun a ha => tendsto_finsetSum _ (hh a ha))
  simp only [sum_const_zero] at he
  unfold links
  simp_rw [sample_total]
  exact he

theorem words (h : TI ω) (hs : ∀ x, StableTable (twin ω x)) (hp : MeanPair ω)
    (w v : Word Cell) :
    Tendsto (fun L => sample L (fun x => ‖ω (w ++ plane.word x v) - ω w * ω v‖))
      atTop (𝓝 0) := by
  let f := fun x => ‖ω (w ++ plane.word x v) - ω w * ω v‖
  let g := fun x => links (doubled false w) (doubled true v) (twin ω x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := comparison (doubled false w) (doubled true v) (half_pos hε)
  have hu (x) : f x ≤ ε/2 + C*g x := by
    rw [show f x = _ from (split_distance h w v x).symm]
    exact hc _ (hs x) (fun _ => h.1.bound _)
  have hh := ((links_limit h hp w v).const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_lt_self hε))] with L hL
  have he := sample_le L hu
  rw [sample_add,sample_const,sample_real_mul] at he
  have hn : 0 ≤ sample L f := by
    rw [← sample_const L (0:ℝ)]
    exact sample_le _ (fun x => norm_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact he.trans_lt hL

end XY.Square.Upper.Generating
