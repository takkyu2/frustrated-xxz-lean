module

public import XXZ.TakeAway

/-!
# Additivity of the stationary test for exact polynomial identities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset


variable {L N H Q : Form} {T U : Average} {M R a b : ℝ}

theorem Realizes.add (h : Realizes N L T) (k : Realizes Q H U) :
    Realizes (N+Q) (L+H) (T+U) := by
  constructor
  · exact ⟨fun p => by simp only [LinearMap.add_apply,h.ext.agrees,k.ext.agrees],
      fun f hf hu => add_nonneg (h.ext.nonneg f hf hu) (k.ext.nonneg f hf hu)⟩
  · intro p
    rw [LinearMap.add_apply,h.link,k.link]; rfl
  obtain ⟨M,R,hm,hr,hl⟩ := h.cls
  obtain ⟨a,b,ha,hb,hq⟩ := k.cls
  refine ⟨M+a,max R b,by positivity,by positivity,
    fun p => add_nonneg (hl.square p) (hq.square p),
    fun p => add_nonneg (hl.shift p) (hq.shift p),fun n => ?_⟩
  rw [LinearMap.add_apply,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hl.moments _).trans ?_) ((hq.moments _).trans ?_))
  · gcongr
    exact le_max_left _ _
  gcongr
  exact le_max_right _ _

theorem Realizes.low_eq (h : Realizes N L T) (k : Realizes Q H U) (he : N = Q)
    (n : ℕ) : T (low n) = U (low n) := by
  have hf : L = H := by
    apply LinearMap.ext
    intro p
    rw [← h.link,← k.link,he]
  subst Q H
  rw [low,map_sub,map_sub,h.ext.one,k.ext.one,h.agree k (high_bank n)]


end XY.Square.Spectral
