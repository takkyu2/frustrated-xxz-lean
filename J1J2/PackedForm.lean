module

public import J1J2.SignedForm

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Sharp

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {ψ : Wave (Site L)} {f : X ↪ Cell} {G : Instrument.Graph X E}
  {D : Instrument.Graph X F} {v : U ↪ X} {d : Bool → Cell}

open Mirror

variable {j : X ↪ Site L} {s : Finset (Site L)}

def packed (j : X ↪ Site L) (s : Finset (Site L)) (u : X → ℝ) (x : Site L) :=
  ∑ z ∈ s, spread (tr j z) u x

theorem packed_at (hs : Separated j s) {z} (hz : z ∈ s) (u : X → ℝ) (i : X) :
    packed j s u (tr j z i) = u i := by
  rw [packed,sum_eq_single_of_mem z hz,spread_at]
  intro y hy hne
  have h : tr j z i ∉ Set.range (tr j y) := by
    rintro ⟨k,hk⟩
    exact hs y hy z hz hne k i hk
  rw [spread,dite_eq_right h]

theorem outside_support (j : X ↪ Site L) (v : U ↪ X) (w : U → ℝ) (x : Site L)
    (h : ∀ i, j (v i) ≠ x) : spread j (spread v w) x = 0 := by
  by_cases h' : x ∈ Set.range j
  · obtain ⟨i,rfl⟩ := h'
    have hi : i ∉ Set.range v := by
      rintro ⟨k,rfl⟩
      exact h k rfl
    rw [spread_at,spread,dite_eq_right hi]
  rw [spread,dite_eq_right h']

theorem one_copy (hv : G.Interior v)
    (hj : ∀ e, j (G.tip e) = j (G.site e) + project L (d (G.axis e)))
    (w : U → ℝ) (b : Site L → ℝ) :
    form d (spread j (spread v w)) b =
      ∑ e, (spread v w (G.site e)-spread v w (G.tip e)) *
        (b (j (G.site e))-b (j (G.tip e))) := by
  let a := spread j (spread v w)
  let val (p : Site L × Bool) :=
    (a p.1-a (p.1+project L (d p.2))) * (b p.1-b (p.1+project L (d p.2)))
  have he : ∑ p ∈ univ.map (G.onBox j), val p = ∑ p, val p := by
    apply sum_subset (subset_univ _)
    rintro ⟨x,c⟩ _ hn
    have hx : a x = 0 := by
      apply outside_support
      intro i hi
      obtain ⟨e,he,ha⟩ := (hv i c).1
      exact hn (mem_map.mpr ⟨e,mem_univ _,Prod.ext ((congrArg j he).trans hi) ha⟩)
    have hy : a (x+project L (d c)) = 0 := by
      apply outside_support
      intro i hi
      obtain ⟨e,he,ha⟩ := (hv i c).2
      have hm := hj e
      rw [he,ha,hi] at hm
      exact hn (mem_map.mpr ⟨e,mem_univ _,Prod.ext (add_right_cancel hm.symm) ha⟩)
    simp only [val,hx,hy,sub_self,zero_mul]
  rw [sum_map,Fintype.sum_prod_type,sum_comm (f:=fun x c => val (x,c))] at he
  refine he.symm.trans (sum_congr rfl fun e _ => ?_)
  change (a (j (G.site e))-a (j (G.site e)+project L (d (G.axis e)))) *
    (b (j (G.site e))-b (j (G.site e)+project L (d (G.axis e)))) = _
  rw [← hj]
  simp only [a,spread_at]

theorem form_sum (j : X ↪ Site L) (s : Finset (Site L)) (d : Bool → Cell)
    (u : X → ℝ) (b : Site L → ℝ) :
    form d (packed j s u) b = ∑ z ∈ s, form d (spread (tr j z) u) b := by
  simp only [form,packed,← sum_sub_distrib,sum_mul]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem packed_square (hv : G.Interior v) (hs : Separated j s)
    (hj : ∀ z e, tr j z (G.tip e) = tr j z (G.site e) + project L (d (G.axis e)))
    (w : U → ℝ) :
    form d (packed j s (spread v w)) (packed j s (spread v w)) =
      ∑ _z ∈ s, dirichlet G (spread v w) := by
  rw [form_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [one_copy hv (hj z)]
  simp only [packed_at hs hz,dirichlet,sq]

def channel (G : Instrument.Graph X E) (f : X ↪ Cell) (u : X → ℝ) (r : ℝ) :=
  response false G f (1/2) 0 (scaledGradient G u r)

theorem packed_linear (hv : G.Interior v) (f : X ↪ Cell)
    (hj : ∀ z e, tr j z (G.tip e) = tr j z (G.site e) + project L (d (G.axis e)))
    (s : Finset (Site L)) (w : U → ℝ) (r : ℝ) (ψ : Wave (Site L)) :
    (ev ψ (∑ z ∈ s, extendOp (tr j z) (channel G f (spread v w) r))).re =
    r * form d (packed j s (spread v w)) (px ψ) := by
  rw [form_sum,ev_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [one_copy hv (hj z)]
  simp only [channel,response,Instrument.weight,Instrument.spin,Bool.false_eq_true,ite_false,scaledGradient,
    extend_sum,extend_smul,extend_sub,extend_x,ev_sum,Complex.re_sum,ev_sub,ev_smul,
    Complex.re_ofReal_mul,Complex.sub_re,spinX_re,mul_sum]
  exact sum_congr rfl fun e _ => by ring

end Sharp
end FrustratedXXZ
