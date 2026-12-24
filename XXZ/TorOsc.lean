module

public import XXZ.TorEdge

/-!
# Exact first energy sum rule for both spin components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

variable {m : ℤ} {ω : State}

def offset (q : Bool) (t K : ℝ) (ω : State) :=
  if q then 4*t*Cx ω else 2*t*Cx ω + K*Cz ω
def slope (q : Bool) (t K : ℝ) (ω : State) :=
  if q then 4*t*Cx ω else K*Cx ω + 2*t*Cz ω

theorem bond_read (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) (u : Site L → ℝ) (i : Site L) (a : Bool) :
    let j := i + project L (step a)
    (ev ψ (osc (sample q u) (piece t K (2*K) i j))).re =
      offset q t K (inBox L ψ) * (u i ^ 2 + u j ^ 2) +
        2 * slope q t K (inBox L ψ) * (u i * u j) := by
  dsimp only
  cases q
  · have hs : sample false u = Instrument.mode spinX u := rfl
    rw [hs,osc_x u _ _ (neighbor_ne L i a),ev_add,Complex.add_re,ev_smul,ev_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,skew_coeff ht hg hn,vertical_coeff ht hg]
    simp only [offset,slope,Bool.false_eq_true,ite_false]
    ring
  have hs : sample true u = Instrument.mode spinZ (fun i => u i * color L i) := by
    simp only [sample,axis,ite_true,Instrument.mode,smul_smul,Complex.ofReal_mul]
  rw [hs,osc_z,ev_smul,Complex.re_ofReal_mul,both_orders ht hg]
  simp only [color_step hl,offset,slope,ite_true]
  rw [show u i * color L i - u (i + project L (step a)) * -color L i =
      (u i + u (i + project L (step a))) * color L i by ring,mul_pow,sq (color L i),color_unit]
  ring

theorem on_bond (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) (p i : Site L) (a : Bool) :
    (ev ψ (osc (sample q (cosWave p)) (indexed L (piece t K (2*K)) (i,a)))).re +
    (ev ψ (osc (sample q (sinWave p)) (indexed L (piece t K (2*K)) (i,a)))).re =
      2*offset q t K (inBox L ψ) + 2*slope q t K (inBox L ψ) * cosP p a := by
  simp only [indexed,bond_read hl ht hg hn]
  linear_combination offset q t K (inBox L ψ)*wave_norm p i +
    offset q t K (inBox L ψ)*wave_norm p (i+project L (step a)) +
    2*slope q t K (inBox L ψ)*wave_prod p i a

theorem first_sum (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) (p : Site L) :
    first q t K ψ (cosWave p) + first q t K ψ (sinWave p) =
      4 * volume L * (offset q t K (inBox L ψ) + slope q t K (inBox L ψ) * gamma p) := by
  have he (u : Site L → ℝ) : first q t K ψ u =
      ∑ i, ∑ a, (ev ψ (osc (sample q u) (indexed L (piece t K (2*K)) (i,a)))).re := by
    simp only [first,box_eq,osc,ad_sum,← sum_neg_distrib,ev_sum,Complex.re_sum,Fintype.sum_prod_type]
  rw [he,he,← sum_add_distrib]
  simp only [← sum_add_distrib,on_bond hl ht hg hn]
  simp only [Fintype.sum_bool,sum_const,card_univ,
    nsmul_eq_mul,volume,gamma]
  ring

end Momentum

end XY.Square
