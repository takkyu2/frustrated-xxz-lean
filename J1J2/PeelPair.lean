module

public import J1J2.Correlations
public import XXZ.RotorPressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {C : Circuit ι X} {g : Bipart ι X} {a b c d : ι} {z w p q : X} {A B M : Op X} {S : Finset ι}

/-- Pair of circuit gates sharing a single common vertex z among the edges incident to two observed sites. -/
structure Pair (C : Circuit ι X) (S : Finset ι) (a b : ι) (z : X) : Prop where
  neq : a ≠ b
  left : a ∉ S
  right : b ∉ S
  anti_left : Anti (pauliZ z) (C.P a)
  anti_right : Anti (pauliZ z) (C.P b)
  remote : ∀ i ∈ S, Commute (pauliZ z) (C.P i)

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem kill (r : Rotor) (he : ∀ i ∈ S, Commute (pauliZ z) (C.P i))
    (ha : Anti (pauliZ z) A) :
    C.weight r S A = 0 := by
  have hc := C.run_commute r S he
  have hv : pauliZ z *ᵥ C.state r S = C.state r S := by
    rw [Circuit.state,Matrix.mulVec_mulVec,hc.eq,← Matrix.mulVec_mulVec,empty_z]
  exact ha.zero (z_adj z) hv

omit [Fintype ι] [DecidableEq X] in
theorem Pair.reduce (h : Pair C S a b z) (r : Rotor)
    (ha : Anti (C.P a) A) (hb : Anti (C.P b) A) (hz : Commute (pauliZ z) A)
    (hm : C.P a * C.P b = M) :
    C.weight r (insert a (insert b S)) A =
      (r.cos:ℂ)^2 * C.weight r S A + (r.sin:ℂ)^2 * C.weight r S (M*A) := by
  have hn : a ∉ insert b S := by simp [h.neq,h.left]
  have hk := hb.right_mul (C.commute b a)
  rw [C.weight_insert r hn ha,C.weight_insert r h.right hb,C.weight_insert r h.right hk,
    kill r h.remote (h.anti_left.mul_right hz),kill r h.remote (h.anti_right.mul_right hz),
    ← mul_assoc,(C.commute b a).eq,hm]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem involution (hm : C.P a * C.P b = M) : M*M = 1 := by
  subst M
  rw [← mul_assoc,mul_assoc (C.P a),(C.commute b a).eq,← mul_assoc,C.sq,
    mul_assoc,C.sq,neg_one_mul,neg_neg]

omit [Fintype ι] [DecidableEq X] in
/-- On the two common neighbors only the even contributions survive. The
other four incident edges each have their own independent witness. -/
theorem two_pairs (r : Rotor)
    (hz : Pair C (insert c (insert d S)) a b z) (hw : Pair C S c d w)
    (hm : C.P a*C.P b = M) (hm' : C.P c*C.P d = M)
    (ha : Anti (C.P a) A) (hb : Anti (C.P b) A) (hc : Anti (C.P c) A) (hd : Anti (C.P d) A)
    (he : Commute (pauliZ z) A) (hf : Commute (pauliZ w) A)
    (hu : ∀ i ∈ S, Anti (C.P i) A) (h1 : C.Witness S A) (h2 : C.Witness S (M*A))
    (hs : S.card = 4) :
    C.weight r (insert a (insert b (insert c (insert d S)))) A =
      ((r.cos:ℂ)^4 + (r.sin:ℂ)^4)*(r.cos:ℂ)^4 * ev (emptyWave X) A +
      2*(r.cos:ℂ)^6*(r.sin:ℂ)^2 * ev (emptyWave X) (M*A) := by
  have hmc (i) : Commute (C.P i) M := by
    rw [← hm]
    exact (C.commute i a).mul_right (C.commute i b)
  have hmw : Commute (pauliZ w) M := by
    rw [← hm']
    exact hw.anti_left.both hw.anti_right
  rw [hz.reduce r ha hb he hm,hw.reduce r hc hd hf hm',
    hw.reduce r (hc.right_mul (hmc c)) (hd.right_mul (hmc d)) (hmw.mul_right hf) hm',
    ← mul_assoc M,involution hm,one_mul,C.weight_pure r hu h1,
    C.weight_pure r (fun i hi => (hu i hi).right_mul (hmc i)) h2,hs]
  ring

end Trial
end FrustratedXXZ
