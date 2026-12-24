module

public import XXZ.XBlock

/-!
# One-sided approximation of perturbations by finite-frequency scores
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

variable {d : Bool}

variable {C : Spot}


variable {V U : State → ℝ}

def Ready (t K μ : ℝ) (V : State → ℝ) :=
  ∃ (F : ℕ → State → ℝ) (c : ℝ), (∀ n, Score t K μ (F n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ω, Minimizes t K μ ω → F n ω + c ≤ V ω + ε) ∧
    ∀ ω, Extremal t K μ ω → transverse ω = 0 →
      Tendsto (fun n => F n ω + c) atTop (𝓝 (V ω))

namespace Ready

theorem constant (t K μ c : ℝ) : Ready t K μ (fun _ => c) := by
  refine ⟨fun _ _ => 0,c,fun _ => Score.zero _ _ _,?_,?_⟩
  · intro ε he
    exact Eventually.of_forall fun _ _ _ => by linarith
  intros
  simp

theorem equal (h : Ready t K μ V) (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) :
    Ready t K μ U := by
  obtain ⟨F,c,hf,hs,hg⟩ := h
  exact ⟨F,c,hf,fun ε he' => (hs ε he').mono fun n hn ω hω => (hn ω hω).trans_eq
    (congrArg (· + ε) (he _ hω)),fun ω hω hx => by rw [← he _ hω.1]; exact hg _ hω hx⟩

theorem add (h : Ready t K μ V) (k : Ready t K μ U) :
    Ready t K μ (fun ω => V ω + U ω) := by
  obtain ⟨F,c,hf,hs,hg⟩ := h
  obtain ⟨G,d,hG,ht,hh⟩ := k
  refine ⟨fun n ω => F n ω + G n ω,c+d,fun n => (hf n).add (hG n),?_,?_⟩
  · intro ε he
    filter_upwards [hs _ (half_pos he),ht _ (half_pos he)] with n hn hm ω hω
    linarith only [hn _ hω,hm _ hω]
  intro ω hω hx
  exact ((hg _ hω hx).add (hh _ hω hx)).congr fun n => by dsimp; ring

theorem scale (h : Ready t K μ V) (ha : 0 ≤ a) :
    Ready t K μ (fun ω => a * V ω) := by
  rcases ha.eq_or_lt with he|ha
  · simpa [← he] using constant t K μ 0
  obtain ⟨F,c,hf,hs,hg⟩ := h
  refine ⟨fun n ω => a * F n ω,a*c,fun n => (hf n).scale ha.le,?_,?_⟩
  · intro ε he
    filter_upwards [hs _ (div_pos he ha)] with n hn ω hω
    have hh := mul_le_mul_of_nonneg_left (hn _ hω) ha.le
    rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hh
    exact hh
  intro ω hω hx
  exact ((hg _ hω hx).const_mul a).congr fun n => by dsimp; ring

theorem sum {ι : Type} {F : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Ready t K μ (F i)) : Ready t K μ (fun ω => ∑ i ∈ s, F i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant t K μ 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem plusX (ha : Drive true A)
    (hs : ∀ ω, Extremal t K μ ω → transverse ω = 0 → Silent t K μ ω A) :
    Ready t K μ (fun ω => size t K μ ω A) := by
  refine ⟨_,0,sign_score ha t K μ,?_,?_⟩
  · intro ε he
    refine Eventually.of_forall fun n ω h => ?_
    simp only [ite_true,one_mul,add_zero]
    linarith only [he,(rest_bounds h ha.patch n).1]
  intro ω h hx
  simpa using (Silent.limit h.1 ha (hs ω h hx)).const_sub (size t K μ ω A)

theorem minusY (ha : Drive false A) (hs : ∀ ω, Minimizes t K μ ω → Silent t K μ ω A) :
    Ready t K μ (fun ω => -size t K μ ω A) := by
  refine ⟨_,0,sign_score ha t K μ,?_,?_⟩
  · have hd : TendstoUniformlyOn (rest t K μ A) (fun _ => 0) atTop {ω | Minimizes t K μ ω} :=
      Antitone.tendstoUniformlyOn_of_forall_tendsto (min_compact _ _ _)
        (rest_cont ha _ _ _) (fun _ h => rest_mono h ha.patch)
        continuousOn_const (fun ω h => Silent.limit h ha (hs ω h))
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd ε he] with n hn ω h
    have hh := hn ω h
    simp [Real.dist_eq] at hh
    simp
    linarith only [(abs_lt.mp hh).2]
  intro ω h _
  simpa using ((Silent.limit h.1 ha (hs ω h.1)).const_sub (size t K μ ω A)).neg

end Ready

end XY.Square.Pulse
