module

public import XXZ.Carrier

/-!
# A simultaneous realization of the response for all maximizing states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Spectral

structure Note where
  v : ℝ
  op : BulkOp
  plus : Bool

def symSign (s : Bool) (x : ℝ) := if s then x/2 else -x/2

theorem sign_sub (s : Bool) (x y : ℝ) :
    |symSign s x - symSign s y| = |x-y|/2 := by
  cases s
  · simp only [symSign,Bool.false_eq_true,ite_false,← sub_div,← neg_sub',abs_div,abs_neg]
    norm_num
  simp [symSign,← sub_div,abs_div]

namespace Note

def Works (n : Note) := 0 < n.v ∧ LocalSum n.op ∧ Allowed n.op ∧
  star n.op = (if n.plus then n.op else -n.op)

def term (n : Note) (G : BulkOp) (w : Observer) :=
  symSign n.plus (response (lines G w n.op) (n.v^2))

variable {G : BulkOp} {w : Observer} {n : Note} {ε δ : ℝ}

theorem Works.make (h : n.Works) (hg : LocalSum G) (hs : star G = G) (he : 0 < ε) :
    ∃ p : Tone, p.Valid G ∧ p.v = n.v ∧ (Allowed p.X ∧ Allowed p.Y) ∧
      ∀ w, Passive G w → w (fine G p.R) ≤ ε ∧ |w p.boost - n.term G w| ≤ ε := by
  obtain ⟨hv,ha,hl,hn⟩ := h
  obtain ⟨M,R,hM,hR,hb⟩ := common_class hg ha
  have hp := pow_pos hv 2
  let η := min ε (ε*n.v^2)
  have hh : 0 < η := lt_min he (mul_pos he hp)
  have hk : η/n.v^2 ≤ ε := (div_le_iff₀ hp).mpr (min_le_right _ _)
  obtain ⟨p,hu⟩ := accurate hM hR hp hh
  by_cases hx : n.plus = true
  · rw [ite_eq_left hx] at hn
    refine ⟨cosine G n.op n.v p,cos_valid hg hs ha hn hv _,rfl,⟨hl,Allowed.zero⟩,?_⟩
    intro w hw
    have hd := hb w hw
    constructor
    · rw [cos_fine hw ha hn]
      exact (div_le_div_of_nonneg_right (hu _ hd).2 hp.le).trans hk
    rw [cos_boost hw ha hn hv,term,symSign,ite_eq_left hx,← sub_div,abs_div]
    have ht := (hu.sandwich hp hd).2.trans hk
    norm_num
    linarith
  rw [ite_eq_right hx] at hn
  refine ⟨sine G n.op n.v p,sin_valid hg hs ha hn hv _,rfl,⟨Allowed.zero,hl⟩,?_⟩
  intro w hw
  have hd := hb w hw
  constructor
  · rw [sin_fine hw ha hn]
    exact (hu _ hd).1.trans (min_le_left _ _)
  rw [sin_boost hw ha hn,term,symSign,ite_eq_right hx,← sub_div,← neg_sub',abs_div,abs_neg]
  have ht := (hu.sandwich hp hd).1.trans hk
  norm_num
  linarith

end Note

end XY.Square.Pulse
