module

public import XXZ.TorPerturb

/-!
# The finite-box double-commutator estimate for an unnormalized real wave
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

open scoped ComplexOrder

theorem osc_shift (hg : Ground t K (2*K) L ψ) {P : Op (Site L)} (hp : Pᴴ = P) :
    ev ψ (osc P (hamiltonian t K (2*K) L)) =
      2 * ev (P *ᵥ ψ) (shifted t K (2*K) (energy t K (2*K) L ψ) L) := by
  let H := shifted t K (2*K) (energy t K (2*K) L ψ) L
  have hz : H *ᵥ ψ = 0 := by
    rw [show H = hamiltonian t K (2*K) L - _ by rfl,sub_mulVec,smul_mulVec,one_mulVec,
      show _ = _ from hg.eigen,sub_self]
  have hm : adOp P H = adOp P (hamiltonian t K (2*K) L) := by
    rw [show H = hamiltonian t K (2*K) L - _ by rfl,ad_sub,ad_smul,
      show adOp P 1 = 0 by simp [adOp],smul_zero,sub_zero]
  have he : ev ψ (P*P*H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,hz,mulVec_zero]
    simp [br]
  have hh := ev_adjoint ψ (P*P*H)
  rw [conjTranspose_mul,conjTranspose_mul,hp,show Hᴴ=H from hg.positive.isHermitian.eq,he,map_zero] at hh
  have hi : osc P H = P*H*P + P*H*P - P*P*H - H*(P*P) := by
    unfold osc adOp
    noncomm_ring
  rw [osc,← hm,← osc,hi,ev_post,hp,ev_sub,ev_sub,ev_add,he,hh,two_mul,sub_zero,sub_zero]

theorem eig.scale (h : eig u d) (r : ℝ) : eig (fun x => r*u x) d := by
  intro x
  dsimp only
  rw [mul_left_comm d r,← h x,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sample_scale (q : Bool) (u : Site L → ℝ) (r : ℝ) :
    sample q (fun x => r*u x) = (r:ℂ) • sample q u := by
  simp only [sample,Instrument.mode,Complex.ofReal_mul,smul_sum,smul_smul]

def value (q : Bool) (ψ : Wave (Site L)) (u : Site L → ℝ) :=
  mass (sample q u *ᵥ ψ)

def first (q : Bool) (t K : ℝ) (ψ : Wave (Site L)) (u : Site L → ℝ) :=
  (ev ψ (osc (sample q u) (hamiltonian t K (2*K) L))).re

theorem hessian (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) (h : eig u d) (hd : 0 ≤ d) (q : Bool) (r : ℝ) :
    4 * strength q t K d * r * value q ψ u - first q t K ψ u ≤
      strength q t K d * r^2 * ∑ x, u x * u x := by
  have he := probe hl ht hk hg (h.scale r) hd q
  rw [sample_scale] at he
  have hh := he.hessian (ψ := ψ) (by rw [ev_shifted,hg.1,mul_one,sub_self])
    (by simp only [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,sample_adj])
    (sample q u *ᵥ ψ)
  have hs : ∑ x, r*u x*(r*u x) = r^2*∑ x, u x*u x := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs,smul_mulVec,smul_mulVec,br_smul,br_smul,br_self,ev_smul,ev_one,hg.1,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re,
    Complex.ofReal_re] at hh
  rw [first,osc_shift hg (sample_adj q u),two_mul,Complex.add_re,value]
  linarith only [hh]

end Momentum

end XY.Square
