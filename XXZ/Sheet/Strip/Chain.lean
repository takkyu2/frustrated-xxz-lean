module

public import XXZ.Sheet.Strip.Marginals
public import XXZ.Sheet.Bath.View

/-!
# Consecutive cells of a trial strip

A finite product of column matrices realizes an open chain. The labels
of both the physical observations and the discarded outcomes are actual
functions on an interval, so a subinterval uses the same order as the
physical strip Hamiltonian.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder Kronecker

variable {d f g k l : Type} [Fintype d] [Fintype f] [Fintype g] [Fintype k] [Fintype l]
variable [DecidableEq d] {ρ σ : Mat d}

theorem Flow.rename {K : k → f → Mat d} {L : l → g → Mat d}
    (h : Flow K ρ σ) (q : l ≃ k) (e : g ≃ f) (he : ∀ i x, L i x = K (q i) (e x)) :
    Flow L ρ σ := by
  constructor
  · rw [← h.preserve, ← Equiv.sum_comp q]
    refine sum_congr rfl fun i _ => ?_
    unfold gram
    simp_rw [he]
    exact e.sum_comp fun x => K (q i) x * (K (q i) x)ᴴ
  · rw [← h.transport, ← Equiv.sum_comp q]
    refine sum_congr rfl fun i _ => ?_
    unfold push
    simp_rw [he]
    exact e.sum_comp fun x => (K (q i) x)ᴴ * ρ * K (q i) x

theorem Protected.rename {K : k → f → Mat d} {L : l → g → Mat d} {m : k} {a : ℝ}
    (h : Protected K ρ σ m a) (q : l ≃ k) (e : g ≃ f)
    (he : ∀ i x, L i x = K (q i) (e x)) (v : l) (hv : q v = m) :
    Protected L ρ σ v a := by
  refine ⟨h.toFlow.rename q e he,?_,h.nonneg⟩
  have h₁ : gram (L v) = gram (K m) := by
    simp only [gram,he,hv]
    exact e.sum_comp fun x => K m x * (K m x)ᴴ
  rw [h₁]
  exact h.lower

omit [Fintype f] [Fintype g] [DecidableEq d] in
theorem state_rename {K : k → f → Mat d} {L : l → g → Mat d}
    (q : l ≃ k) (e : g ≃ f) (he : ∀ i x, L i x = K (q i) (e x)) (ρ : Mat d) (x y : g) :
    state L ρ x y = state K ρ (e x) (e y) := by
  rw [state, state, Matrix.sum_apply, Matrix.sum_apply]
  simp only [density, Matrix.of_apply, he]
  exact q.sum_comp fun i => ((K i (e x))ᴴ * ρ * K i (e y)).trace

omit [Fintype d] [DecidableEq d] in
theorem trace_rename (X A : Mat f) (e : g ≃ f) :
    (X * A).trace =
      (Matrix.reindex e.symm e.symm X * Matrix.reindex e.symm e.symm A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← e.sum_comp (fun i => ∑ j, X i j * A j i)]
  refine sum_congr rfl fun i _ => ?_
  exact (e.sum_comp fun j => X (e i) j * A j (e i)).symm

def run (T : f → Mat d) (N : ℕ) (x : Fin N → f) :=
  (List.ofFn fun i => T (x i)).prod

def chain (K : k → f → Mat d) (N : ℕ) (v : Fin N → k) (x : Fin N → f) :=
  (List.ofFn fun i => K (v i) (x i)).prod

variable {K : k → f → Mat d}
omit [Fintype f] [Fintype k] in
theorem chain_add (K : k → f → Mat d) (N M : ℕ)
    (u : Fin (N+M) → k) (x : Fin (N+M) → f) :
    chain K (N+M) u x = thenCols (chain K N) (chain K M)
      ((Fin.appendEquiv N M).symm u) ((Fin.appendEquiv N M).symm x) := by
  rw [chain, List.ofFn_add, List.prod_append]
  rfl

def singleton (α : Type) : (Fin 1 → α) ≃ α :=
  Equiv.funUnique (Fin 1) α

omit [Fintype f] [Fintype k] in
theorem chain_single (K : k → f → Mat d) (u : Fin 1 → k) (x : Fin 1 → f) :
    chain K 1 u x = K (singleton k u) (singleton f x) := by
  rw [chain, List.ofFn_succ]
  simp
  rfl

theorem Flow.chain (h : Flow K ρ ρ) (n : ℕ) : Flow (Strip.chain K n) ρ ρ := by
  induction n with
  | zero =>
    constructor <;> simp [gram,push,Strip.chain]
  | succ n ih =>
    have h₁ : Flow (Strip.chain K 1) ρ ρ := h.rename (singleton _) (singleton _) (chain_single K)
    exact (ih.thenCols h₁).rename (Fin.appendEquiv n 1).symm
      (Fin.appendEquiv n 1).symm (chain_add K n 1)

theorem Protected.chain {m : k} {a : ℝ} (h : Protected K ρ ρ m a) (n : ℕ) :
    Protected (Strip.chain K n) ρ ρ (fun _ => m) (a^n) := by
  induction n with
  | zero =>
    refine ⟨h.toFlow.chain 0,?_,by simp⟩
    simp [gram,Strip.chain]
    exact nonneg_iff_posSemidef.mp le_rfl
  | succ n ih =>
    have h₁ : Protected (Strip.chain K 1) ρ ρ (fun _ => m) a :=
      h.rename (singleton _) (singleton _) (chain_single K) _ rfl
    rw [pow_succ]
    exact (ih.thenCols h₁).rename (Fin.appendEquiv n 1).symm
      (Fin.appendEquiv n 1).symm (chain_add K n 1) _ rfl

omit [Fintype k] [Fintype f] in
theorem chain_mark {m : k} {s : ℝ} {T : f → Mat d}
    (h : ∀ x, K m x = s • T x) (N : ℕ) (x : Fin N → f) :
    chain K N (fun _ => m) x = s^N • run T N x := by
  induction N with
  | zero => simp [chain,run]
  | succ N ih =>
    rw [chain,run,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,h]
    change s • T (x 0) * chain K N (fun _ => m) (fun i => x i.succ) =
      s^(N+1) • (T (x 0) * run T N (fun i => x i.succ))
    rw [ih,Matrix.smul_mul, Matrix.mul_smul, smul_smul,pow_succ']

end Strip

end SquareBand
