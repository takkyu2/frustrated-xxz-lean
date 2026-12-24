module

public import XXZ.Residue

/-!
# Detecting all stationary overlaps by subtracting a point mass at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset


variable {L N Q : Form} {T U : Average} {f : Curve} {r : ℝ}

def takeAway (N : Form) (r : ℝ) : Form where
  toFun p := N p - r*p.eval 0
  map_add' := by intros; simp only [map_add,eval_add,mul_add]; ring
  map_smul' := by intros; simp only [RingHom.id_apply,map_smul,smul_eq_mul,eval_smul]; ring

theorem takeAway_positive (hn : Positive N) (hp : ∀ p : P, r * (p.eval 0)^2 ≤ N (p^2)) :
    Positive (takeAway N r) := by
  constructor
  · intro p
    change 0 ≤ N (p^2) - r*(p^2).eval 0
    rw [eval_pow]
    exact sub_nonneg.mpr (hp p)
  intro p
  change 0 ≤ N (X*p^2) - r*(X*p^2).eval 0
  simpa using hn.sx p

theorem Realizes.agree (h : Realizes N L T) (k : Realizes Q L U) (hf : Bank f) :
    T f = U f := by
  induction hf with
  | single hv => rw [h.pole_eq hv,k.pole_eq hv]
  | scale _ a _ ih => rw [map_smul,ih,map_smul]
  | add _ _ ih ik => rw [map_add,ih,ik,map_add]

theorem Realizes.stationary_lower (h : Realizes N L T) (hn : Positive N)
    (hp : ∀ p : P, r * (p.eval 0)^2 ≤ N (p^2)) (n : ℕ) : r ≤ T (low n) := by
  obtain ⟨U,hU⟩ := (takeAway_positive hn hp).extend
  have hk : Realizes (takeAway N r) L U := by
    refine ⟨hU,fun p => ?_,h.cls⟩
    change N (odd p) - r*(odd p).eval 0 = L p
    rw [h.link]
    simp [odd]
  have he := (hU.low_bounds n).1
  rw [low,map_sub,hU.one,← h.agree hk (high_bank n)] at he
  change 0 ≤ N 1 - r*(1:P).eval 0 - T (high n) at he
  rw [eval_one,mul_one] at he
  rw [low,map_sub,h.ext.one]
  linarith only [he]


end XY.Square.Spectral
