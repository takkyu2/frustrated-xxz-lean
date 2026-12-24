module

public import XXZ.Source

/-!
# Local nested commutators and factorial growth of current moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

section Expansion

namespace Expansion

/-- Number term, two transverse letters, two pair terms, four directed hops. -/
abbrev Index := Unit ⊕ Bool ⊕ Bool ⊕ Bool × Bool
abbrev Weights := Index → ℂ

def shape : Index → Word Cell
  | .inl _ => [(0,true),(0,false)]
  | .inr (.inl b) => [(0,b)]
  | .inr (.inr (.inl k)) => [(0,true),(0,false),(step k,true),(step k,false)]
  | .inr (.inr (.inr (k,false))) => [(0,true),(step k,false)]
  | .inr (.inr (.inr (k,true))) => [(step k,true),(0,false)]

def support (i : Index) : Finset Cell := ((shape i).map Prod.fst).toFinset

def field (t K μ h : ℝ) : Weights
  | .inl _ => -(μ:ℂ)
  | .inr (.inl _) => -(h:ℂ)
  | .inr (.inr (.inl _)) => K
  | .inr (.inr (.inr _)) => -(t:ℂ)

def flux (t : ℝ) (k : Bool) : Weights
  | .inr (.inr (.inr (a,r))) =>
    if a = k then (if r then -(Complex.I*(t:ℂ)) else Complex.I*(t:ℂ)) else 0
  | _ => 0

def atSite {L : ℕ} (x : Site L) (w : Word Cell) := wordOp (relabel (shiftMap L x) w)
def total (c : Weights) (L : ℕ) :=
  ∑ x : Site L, ∑ i : Index, c i • atSite x (shape i)

theorem small (i : Index) : (shape i).length ≤ 4 ∧ (support i).card ≤ 4 := by
  have h : (shape i).length ≤ 4 := by
    rcases i with _|(_|(_|⟨_,false|true⟩)) <;> simp [shape]
  exact ⟨h,(((shape i).map Prod.fst).toFinset_card_le).trans (by simpa using h)⟩

def Neutral (c : Weights) : Prop := ∀ i, c i ≠ 0 → charge (shape i) = 0

theorem field_neutral (t K μ : ℝ) : Neutral (field t K μ 0) := by
  rintro (_|(_|(_|⟨_,false|true⟩))) hi <;> simp [field,charge,shape] at *

theorem flux_neutral (t : ℝ) (k : Bool) : Neutral (flux t k) := by
  rintro (_|(_|(_|⟨_,false|true⟩))) hi <;> simp [flux,charge,shape] at *

theorem field_continuous (t K μ : ℝ) : Continuous (field t K μ) := by
  apply continuous_pi
  rintro (_|(_|(_|_))) <;> simp only [field] <;> fun_prop

theorem inj_support (L : ℕ) (i : Index) :
    Set.InjOn (project L) (↑(support i)) := by
  have hh (k : Bool) : project L (step k) ≠ 0 := by
    simpa [ne_comm] using neighbor_ne L 0 k
  rcases i with _|(b|(k|⟨k,false|true⟩))
  all_goals
    intro x hx y hy he
    simp [support,shape] at hx hy
    try exact hx.trans hy.symm
  all_goals rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [hh,Ne.symm (hh k)] at *

set_option maxHeartbeats 600000 in
theorem field_total (t K μ h : ℝ) (L : ℕ) : total (field t K μ h) L = fieldOp t K μ h L := by
  rw [total,fieldOp,hamiltonian,XY.transverse,interaction,Finset.smul_sum,
    ← Finset.sum_add_distrib,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_unique,field,shape,atSite,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,
    mul_one,shiftMap,project_zero,add_zero,densityBond,bond,hop,mul_assoc,Matrix.conjTranspose_mul,ladder_adj,Bool.not_false,Bool.not_true,
    smul_add,neg_smul]
  abel

theorem flux_total (t : ℝ) (k : Bool) (L : ℕ) : total (flux t k) L = current t L k := by
  rw [total,current,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases k <;>
    simp [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,flux,
      shape,atSite,bond,ladder_adj,hop,shiftMap,smul_sub] <;> abel

end Expansion

end Expansion

section Anchor

namespace Expansion

def hit (u : Cell) (i : Index) (a : Cell) := relabel (u-a + ·) (shape i)

variable {L : ℕ}

def anchor (x : Site L) (u a : Cell) := shiftMap L x u - project L a

theorem hit_eq (x : Site L) (u : Cell) (i : Index) (a : Cell) :
    atSite x (hit u i a) = atSite (anchor x u a) (shape i) := by
  rw [atSite,hit,relabel_comp,atSite]
  have hh : project L (u-a) = project L u - project L a := by
    apply eq_sub_iff_add_eq.mpr
    rw [← project_add,sub_add_cancel]
  have he : shiftMap L x ∘ (u-a + ·) = shiftMap L (anchor x u a) := by
    ext1 v
    simp only [Function.comp_apply,anchor,shiftMap,project_add,hh]
    abel
  rw [he]

theorem ad_disjoint {X : Type} [Fintype X] (w : Word X) (x : X) (c : Bool)
    (h : ∀ z ∈ w, z.1 ≠ x) : adOp (wordOp w) (ladder x c) = 0 := by
  induction w with
  | nil => simp [adOp]
  | cons z w ih =>
    have hz := h z (by simp)
    have h₁ : adOp (ladder z.1 z.2) (ladder x c) = 0 := by
      rw [adOp,ladder_commute hz,sub_self]
    rw [wordOp_cons,product_ad,h₁,ih (fun y hy => h y (by simp [hy])),zero_mul,mul_zero,add_zero]

theorem ad_miss {x y : Site L} {u : Cell} {i : Index}
    (hy : y ∉ (support i).image (anchor x u)) (b : Bool) :
    adOp (atSite y (shape i)) (ladder (shiftMap L x u) b) = 0 := by
  apply ad_disjoint
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  intro h
  apply hy
  exact Finset.mem_image.mpr ⟨w.1,List.mem_toFinset.mpr (List.mem_map_of_mem hw),
    (sub_eq_iff_eq_add.mpr (show shiftMap L x u = y+project L w.1 from h.symm))⟩

theorem anchor_sum (x : Site L) (u : Cell) (b : Bool) (i : Index) :
    (∑ y : Site L, adOp (atSite y (shape i)) (ladder (shiftMap L x u) b)) =
      ∑ a ∈ support i, adOp (atSite x (hit u i a)) (ladder (shiftMap L x u) b) := by
  have hi : Set.InjOn (anchor x u) (↑(support i)) := by
    intro a ha a' ha' he
    exact inj_support L i ha ha' (by simpa [anchor] using he)
  simp only [hit_eq]
  calc
    _ = ∑ y ∈ (support i).image (anchor x u),
        adOp (atSite y (shape i)) (ladder (shiftMap L x u) b) :=
      (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hy => ad_miss hy b)).symm
    _ = _ := Finset.sum_image hi

theorem ad_letter (x : Site L) (u : Cell) (b : Bool) (c : Weights) :
    adOp (total c L) (ladder (shiftMap L x u) b) =
      ∑ i, c i • ∑ a ∈ support i, adOp (atSite x (hit u i a)) (ladder (shiftMap L x u) b) := by
  rw [total,Finset.sum_comm,sum_ad]
  simp only [sum_ad,smul_ad,← Finset.smul_sum,anchor_sum]

end Expansion

end Anchor

section Leibniz

namespace Expansion

/-- Commutator against a single letter, evaluated by an arbitrary word functional. -/
def single (c : Weights) (f : State) (z : Cell × Bool) :=
  ∑ i, c i * ∑ a ∈ support i, (f (hit z.1 i a ++ [z]) - f (z :: hit z.1 i a))

/-- Leibniz rule on the free word algebra. -/
def layer (c : Weights) (f : State) : State
  | [] => 0
  | z::w => single c (fun v => f (v++w)) z + layer c (fun v => f (z::v)) w

variable {L : ℕ}

theorem cons (x : Site L) (z : Cell × Bool) (w : Word Cell) :
    atSite x (z::w) = ladder (shiftMap L x z.1) z.2 * atSite x w := rfl

theorem append (x : Site L) (v w : Word Cell) :
    atSite x (v++w) = atSite x v * atSite x w := by
  simp [atSite,relabel,List.map_append,wordOp_append]

abbrev Dual (L : ℕ) := Op (Site L) →ₗ[ℂ] ℂ

def readAt (x : Site L) (F : Dual L) : State := fun w => F (atSite x w)

theorem single_eq (x : Site L) (c : Weights) (F : Dual L) (z : Cell × Bool) :
    single c (readAt x F) z = F (adOp (total c L) (ladder (shiftMap L x z.1) z.2)) := by
  rw [ad_letter]
  simp only [single,readAt,append,cons,show atSite x [] = 1 from rfl,mul_one,map_sum,map_smul,smul_eq_mul,adOp,map_sub]

def right (F : Dual L) (B : Op (Site L)) : Dual L where
  toFun A := F (A*B)
  map_add' A C := by simp [add_mul]
  map_smul' z A := by simp

def left (F : Dual L) (B : Op (Site L)) : Dual L where
  toFun A := F (B*A)
  map_add' A C := by simp [mul_add]
  map_smul' z A := by simp

def pull (F : Dual L) (B : Op (Site L)) : Dual L where
  toFun A := F (adOp B A)
  map_add' A C := by rw [ad_linear,map_add]
  map_smul' z A := by rw [ad_smul,map_smul]; rfl

theorem layer_eq (x : Site L) (c : Weights) (F : Dual L) :
    layer c (readAt x F) = readAt x (pull F (total c L)) := by
  funext w
  change layer c (readAt x F) w = F (adOp (total c L) (atSite x w))
  induction w generalizing F with
  | nil => simp [layer,atSite,adOp]
  | cons z w ih =>
    have h₁ : (fun v => readAt x F (v++w)) = readAt x (right F (atSite x w)) := by
      funext v
      rw [readAt,append]
      rfl
    have h₂ : (fun v => readAt x F (z::v)) =
        readAt x (left F (ladder (shiftMap L x z.1) z.2)) := rfl
    rw [layer,h₁,h₂,single_eq,ih,cons,ad_product,map_add]
    rfl

theorem layer_iter (x : Site L) (c : Weights) (n : ℕ) (F : Dual L) (w : Word Cell) :
    (layer c)^[n] (readAt x F) w = F ((adOp (total c L))^[n] (atSite x w)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,layer_eq,ih,Function.iterate_succ_apply' (adOp _)]
    rfl

end Expansion

end Leibniz

section Probe

namespace Expansion

def probe (c d : Weights) (n : ℕ) (f : State) : ℝ :=
  (∑ i, d i * (layer c)^[n] (layer d f) (shape i)).re/2

def value {L : ℕ} (ψ : Wave (Site L)) : Dual L where
  toFun := ev ψ
  map_add' := ev_add ψ
  map_smul' := ev_smul ψ

variable {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ}

def adMap (B : Op (Site L)) : Op (Site L) →ₗ[ℂ] Op (Site L) where
  toFun := adOp B
  map_add' := ad_linear B
  map_smul' := ad_smul B

def nested (B : Op (Site L)) (n : ℕ) : Op (Site L) →ₗ[ℂ] Op (Site L) :=
  (adMap B)^n

theorem nested_apply (B : Op (Site L)) (n : ℕ) (A : Op (Site L)) :
    nested B n A = (adOp B)^[n] A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    unfold nested
    rw [pow_succ']
    rfl

theorem read_value (hi : UniformWave ψ) (x : Site L) :
    readAt x (value ψ) = inBox L ψ := by
  funext w
  have hh := hi.word x (relabel (project L) w)
  rw [relabel_comp] at hh
  exact hh

theorem probe_eq (hi : UniformWave ψ) (c d : Weights) (n : ℕ) :
    probe c d n (inBox L ψ) =
      (ev ψ (adOp (total d L) ((adOp (total c L))^[n] (total d L)))).re / (2*volume L) := by
  let F := (pull (value ψ) (total d L)).comp (nested (total c L) n)
  have he (x : Site L) (i : Index) :
      F (atSite x (shape i)) = (layer c)^[n] (layer d (inBox L ψ)) (shape i) := by
    rw [← read_value hi x,layer_eq,layer_iter]
    simp only [F,LinearMap.comp_apply,nested_apply]
  have hm : ev ψ (adOp (total d L) ((adOp (total c L))^[n] (total d L))) = F (total d L) := by
    simp only [F,LinearMap.comp_apply,nested_apply]
    rfl
  rw [hm]
  simp only [total,map_sum,map_smul,smul_eq_mul,he,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  unfold probe volume
  have hv : 0 < (Fintype.card (Site L):ℝ) := volume_pos L
  field_simp

end Expansion

open Expansion in
theorem FieldGround.current_moment {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ}
    (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) (k : Bool)
    {n : ℕ} (hn : Odd n) :
    (hg.lines k).moment n = probe (field t K μ h) (Expansion.flux t k) n (inBox L ψ) := by
  rw [hg.moment_odd k hn,probe_eq hi,field_total,flux_total]

end Probe

section ProbeLimit

namespace Expansion

variable {α : Type} [TopologicalSpace α] {c d : Weights} {f g : State}

theorem continuous_single {C : α → Weights} {F : α → State}
    (hc : Continuous C) (hf : Continuous F) (z : Cell × Bool) :
    Continuous (fun x => single (C x) (F x) z) := by
  unfold single
  fun_prop

theorem continuous_layer {C : α → Weights} {F : α → State}
    (hc : Continuous C) (hf : Continuous F) :
    Continuous (fun x => layer (C x) (F x)) := by
  apply continuous_pi
  intro w
  induction w generalizing F with
  | nil => simp only [layer]; exact continuous_const
  | cons z w ih =>
    simp only [layer]
    apply Continuous.add
    · exact continuous_single (F:=fun x v => F x (v++w)) hc (by fun_prop) z
    exact ih (F:=fun x v => F x (z::v)) (by fun_prop)

theorem continuous_iter {C : α → Weights} {F : α → State}
    (hc : Continuous C) (hf : Continuous F) (n : ℕ) :
    Continuous (fun x => (layer (C x))^[n] (F x)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact continuous_layer hc ih

theorem continuous_probe (t K μ : ℝ) (k : Bool) (n : ℕ) :
    Continuous (fun x : ℝ × State => probe (field t K μ x.1) (flux t k) n x.2) := by
  have hc := (field_continuous t K μ).comp (continuous_fst (X:=ℝ) (Y:=State))
  have hl := continuous_layer (continuous_const (y:=flux t k))
    (continuous_snd (X:=ℝ) (Y:=State))
  have hi := continuous_iter hc hl n
  unfold probe
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply (shape i)).comp hi)

theorem diff_cons (z : Cell × Bool) (w : Word Cell) :
    diff (z::w) = (if z.2 then (1:ℤ) else -1)+diff w := by simp [diff]

theorem Neutral.layer_congr (hc : Neutral c) (w : Word Cell)
    (he : ∀ v, diff v = diff w → f v = g v) : layer c f w = layer c g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons z w ih =>
    rw [layer,layer]
    congr 1
    · unfold single
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hz : c i = 0
      · rw [hz,zero_mul,zero_mul]
      have hi : diff (shape i) = 0 := hc i hz
      apply congrArg (c i * ·)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1 <;> apply he <;> simp only [diff_add,diff_cons,hit,diff_relabel,hi,
        show diff ([]:Word Cell) = 0 from rfl,zero_add,add_zero]
    apply ih
    intro v hv
    apply he
    rw [diff_cons,diff_cons,hv]

def Same (f g : State) := ∀ w, charge w = 0 → f w = g w

theorem Same.layer (he : Same f g) (hc : Neutral c) : Same (layer c f) (layer c g) := by
  intro w hw
  exact hc.layer_congr w (fun v hv => he v (hv.trans hw))

theorem Same.iter (he : Same f g) (hc : Neutral c) (n : ℕ) :
    Same ((Expansion.layer c)^[n] f) ((Expansion.layer c)^[n] g) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.layer hc

theorem Same.probe_eq (he : Same f g) (hc : Neutral c) (hd : Neutral d) (n : ℕ) :
    probe c d n f = probe c d n g := by
  have hh := (he.layer hd).iter hc n
  unfold probe
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : d i = 0
  · rw [hi,zero_mul,zero_mul]
  rw [hh _ (hd i hi)]

end Expansion

end ProbeLimit

section LayerBound

namespace Expansion

def Within (B : ℝ) (c : Weights) := ∑ i, ‖c i‖ ≤ B

def B (t K μ : ℝ) := (Fintype.card Index:ℝ)*(|t|+|K|+|μ|+1)

theorem B_pos (t K μ : ℝ) : 0 < B t K μ := by
  have : 0 < (Fintype.card Index:ℝ) := by positivity
  unfold B
  positivity

theorem field_within (t K μ : ℝ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    Within (B t K μ) (field t K μ h) := by
  have hl (i : Index) (_ : i ∈ Finset.univ) : ‖field t K μ h i‖ ≤ |t|+|K|+|μ|+1 := by
    rcases i with _|(_|(_|_)) <;> simp [field,abs_of_nonneg hh.1] <;>
      linarith [hh.2,abs_nonneg μ,abs_nonneg t,abs_nonneg K]
  simpa only [B,Within,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hl

theorem flux_within (t K μ : ℝ) (k : Bool) : Within (B t K μ) (flux t k) := by
  have hl (i : Index) (_ : i ∈ Finset.univ) : ‖flux t k i‖ ≤ |t|+|K|+|μ|+1 := by
    rcases i with _|(_|(_|⟨a,b⟩))
    · simp only [flux,norm_zero]; positivity
    · simp only [flux,norm_zero]; positivity
    · simp only [flux,norm_zero]; positivity
    cases b <;> by_cases he : a = k <;> simp [flux,he] <;>
      linarith [abs_nonneg μ,abs_nonneg t,abs_nonneg K]
  simpa only [B,Within,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hl

variable {c : Weights} {D K : ℝ} {f : State}

theorem Within.sum_le (hc : Within D c) (hK : 0 ≤ K) (F : Index → ℂ)
    (h : ∀ i, ‖F i‖ ≤ K) : ‖∑ i, c i*F i‖ ≤ D*K := by
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hK)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

theorem len_hit (u : Cell) (i : Index) (a : Cell) : (hit u i a).length ≤ 4 := by
  simpa [hit,relabel] using (small i).1

theorem Within.single_bound (hc : Within D c) (hK : 0 ≤ K)
    (hf : ∀ v, List.length v ≤ 5 → ‖f v‖ ≤ K) (z : Cell × Bool) :
    ‖single c f z‖ ≤ 8*D*K := by
  rw [show 8*D*K = D*(8*K) by ring]
  apply hc.sum_le (by positivity)
  intro i
  apply le_trans (norm_sum_le _ _)
  have he := (small i).2
  have hs : (↑(support i).card:ℝ) ≤ 4 := by exact_mod_cast he
  calc
    _ ≤ ∑ _ ∈ support i, (K+K) := by
      refine Finset.sum_le_sum fun a _ => (norm_sub_le ..).trans (add_le_add (hf _ ?_) (hf _ ?_))
      all_goals
        simp only [List.length_append,List.length_cons,List.length_nil]
        have := len_hit z.1 i a
        omega
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hs hK]

theorem Within.layer_bound (hc : Within D c) (hK : 0 ≤ K) (w : Word Cell)
    (hf : ∀ v, List.length v ≤ w.length+4 → ‖f v‖ ≤ K) :
    ‖layer c f w‖ ≤ (w.length:ℝ)*(8*D)*K := by
  induction w generalizing f with
  | nil => simp [layer]
  | cons z w ih =>
    rw [layer,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply le_trans (norm_add_le _ _)
    rw [show ((w.length:ℝ)+1)*(8*D)*K = 8*D*K+w.length*(8*D)*K by ring]
    refine add_le_add (hc.single_bound hK ?_ z) (ih ?_)
    · intro v hv
      apply hf
      rw [List.length_append,List.length_cons]
      omega
    intro v hv
    apply hf
    simp only [List.length_cons]
    omega

end Expansion

end LayerBound

section Factorial

namespace Expansion

open Jet

variable {c d : Weights} {D K : ℝ} {f : State}

theorem Within.increase (hc : Within D c) (hD : 0 < D) (hK : 0 ≤ K) (n : ℕ)
    (hf : ∀ v, List.length v ≤ 4*(n+2) → ‖f v‖ ≤ K) (w : Word Cell)
    (hw : w.length ≤ 4*(n+1)) :
    ‖layer c f w‖ ≤ (32*D)*((n:ℝ)+1)*K := by
  have hh : (w.length:ℝ) ≤ 4*((n:ℝ)+1) := by exact_mod_cast hw
  apply (hc.layer_bound hK w fun v hv => hf v (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ hK
  linarith only [mul_le_mul_of_nonneg_right hh hD.le]

theorem grow_succ (D : ℝ) (n : ℕ) :
    grow D (n+1) = grow D n * (D*((n:ℝ)+1)) := by
  rw [grow,grow,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem Within.iter_bound (hc : Within D c) (hD : 0 < D) (hK : 0 ≤ K) (n : ℕ)
    (hf : ∀ v, List.length v ≤ 4*(n+1) → ‖f v‖ ≤ K) (w : Word Cell)
    (hw : w.length ≤ 4) : ‖(layer c)^[n] f w‖ ≤ grow (32*D) n*K := by
  induction n generalizing f K with
  | zero => simpa [grow] using hf w hw
  | succ n ih =>
    rw [Function.iterate_succ_apply,grow_succ,mul_assoc]
    exact ih (by positivity) (hc.increase hD hK n hf)

theorem probe_bound (hc : Within D c) (hd : Within D d) (hD : 0 < D)
    (hf : ∀ v, ‖f v‖ ≤ 1) (n : ℕ) : probe c d n f ≤ 32*D^2 * grow (64*D) n := by
  have hb (i : Index) : ‖(layer c)^[n] (layer d f) (shape i)‖ ≤ grow (32*D) (n+1) := by
    rw [grow_succ]
    apply hc.iter_bound hD (by positivity) _ _ _ (small i).1
    intro w hw
    simpa only [mul_one] using hd.increase hD zero_le_one n (fun v _ => hf v) w hw
  have hh := hd.sum_le (by unfold grow; positivity) _ hb
  have hu := grow_add (show 0 ≤ 32*D by positivity) n 1
  rw [show 2*(32*D)=64*D by ring,show grow (64*D) 1 = 64*D by simp [grow]] at hu
  unfold probe
  apply le_trans (div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans hh) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hu hD.le]

end Expansion

open Expansion in
theorem FieldGround.controlled {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ}
    (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (k : Bool) : (hg.lines k).Controlled (32*(B t K μ)^2) (64*B t K μ) := by
  intro n hn
  rw [hg.current_moment hi k hn]
  exact probe_bound (field_within t K μ hh) (flux_within t K μ k) (B_pos _ _ _) (inBox_bound hg.unit) n

end Factorial

end XY.Square
