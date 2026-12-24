module

public import XXZ.PatchClass

/-!
# Closure of the cone of realizable responses under sums and nonnegative multiples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

open scoped Pointwise
variable {F H : State → ℝ}

theorem scale_response (L L' : Form) (ha : 0 ≤ a) (he : ∀ p, L' p = a * L p) (r : ℝ) :
    response L' r = a * response L r := by
  have hu : Set.range (Spectral.value L' r) = a • Set.range (Spectral.value L r) := by
    have hh (p) : Spectral.value L' r p = a • Spectral.value L r p := by
      rw [Spectral.value,Spectral.value,he,he,smul_eq_mul]
      ring
    exact Set.ext fun x => ⟨by
      rintro ⟨p,rfl⟩
      exact ⟨_,Set.mem_range_self p,(hh p).symm⟩,by
      rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,hh p⟩⟩
  rw [response,hu,Real.sSup_smul_of_nonneg ha]
  rfl

theorem scale_lines (G : BulkOp) (w : Observer) (A : BulkOp) (s : ℝ) (p : P) :
    lines G w (s • A) p = s^2 * lines G w A p := by
  have hh : applyP G p (s • A) = s • applyP G p A := map_smul _ _ _
  rw [lines_eq,lines_eq,hh,map_smul,star_smul,star_trivial,br_scale,br_scale',
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def Note.adjust (n : Note) (a : ℝ) : Note := {n with op := Real.sqrt a • n.op}

theorem Note.Works.adjust {n : Note} (h : n.Works) (a : ℝ) : (n.adjust a).Works := by
  refine ⟨h.1,h.2.1.real _,h.2.2.1.real _,?_⟩
  change star (Real.sqrt a • n.op) = if n.plus then Real.sqrt a • n.op else -(Real.sqrt a • n.op)
  rw [star_smul,star_trivial,h.2.2.2]
  split <;> simp

theorem Note.adjust_term (n : Note) (ha : 0 ≤ a) (G : BulkOp) (w : Observer) :
    (n.adjust a).term G w = a * n.term G w := by
  dsimp only [adjust,term]
  rw [scale_response _ _ (sq_nonneg _) (scale_lines G w n.op (Real.sqrt a)),Real.sq_sqrt ha]
  unfold symSign
  split <;> ring

namespace Plays

theorem zero (t K μ : ℝ) : Plays t K μ (fun _ => 0) := by
  intro ε he
  exact ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun _ _ _ _ _ =>
    by simpa [tune] using he.le⟩

theorem add (h : Plays t K μ F) (k : Plays t K μ H) :
    Plays t K μ (fun ω => F ω + H ω) := by
  intro ε he
  obtain ⟨ι,hi,N,hn,hN⟩ := h (ε/2) (half_pos he)
  obtain ⟨κ,hj,U,hu,hU⟩ := k (ε/2) (half_pos he)
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim N U,fun i => ?_,?_⟩
  · cases i with
    | inl i => exact hn i
    | inr j => exact hu j
  intro w hw ω ho ht
  rw [tune,Fintype.sum_sum_type]
  change |tune _ N _ + tune _ U _ - _| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hN w hw ω ho ht)
    (hU w hw ω ho ht)).trans_eq (add_halves ε))

theorem scale (h : Plays t K μ F) (ha : 0 ≤ a) :
    Plays t K μ (fun ω => a * F ω) := by
  intro ε he
  obtain ⟨ι,hi,N,hn,hN⟩ := h (ε/(a+1)) (by positivity)
  refine ⟨ι,hi,fun i => (N i).adjust a,fun i => (hn i).adjust a,?_⟩
  intro w hw ω ho ht
  simp only [tune,Note.adjust_term _ ha,← mul_sum,← mul_sub,abs_mul,abs_of_nonneg ha]
  have hh := (le_div_iff₀' (show 0 < a+1 by positivity)).mp (hN w hw ω ho ht)
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)) hh

theorem sum {ι : Type} {V : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Plays t K μ (V i)) : Plays t K μ (fun ω => ∑ i ∈ s, V i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero t K μ
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem congr (h : Plays t K μ F) (he : ∀ ω, Minimizes t K μ ω → F ω = H ω) :
    Plays t K μ H := by
  intro ε hε
  obtain ⟨ι,hi,N,hn,hN⟩ := h ε hε
  exact ⟨ι,hi,N,hn,fun w hw ω ho ht => by rw [← he ω ho]; exact hN w hw ω ho ht⟩

end Plays

end XY.Square.Pulse
