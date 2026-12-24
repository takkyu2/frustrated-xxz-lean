module

public import J1J2.Shared

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {C : Circuit ι X} {g : Bipart ι X} {a b c d : ι} {z w p q : X} {A B M : Op X} {S : Finset ι}

def sharedCos (r : Rotor) := (r.cos^4 + r.sin^4)*r.cos^4
def sharedSin (r : Rotor) := 2*r.cos^6*r.sin^2

structure LocalPair (g : Bipart ι X) (C : Circuit ι X) (A : Op X) (p q : X) : Prop where
  far : ∀ i, i ∉ incident g p q → Commute A (C.P i)
  near : ∀ i ∈ incident g p q, Anti (C.P i) A
  remote : ∀ i, Commute (pauliZ (g.dst i)) A

structure Paired (g : Bipart ι X) (C : Circuit ι X) (M : Op X) (p q : X) : Prop where
  link : ∀ a b, g.src a = p → g.src b = q → g.dst a = g.dst b → C.P a * C.P b = M
  remote : ∀ i, Commute (pauliZ (g.dst i)) M

theorem evaluate (k : Corner g p q) (r : Rotor) (h : Leaf g C) (hg : g.Regular)
    (hm : Paired g C M p q) (ha : LocalPair g C A p q) :
    ev (C.state r univ) A =
      (sharedCos r:ℂ) * ev (emptyWave X) A + (sharedSin r:ℂ) * ev (emptyWave X) (M*A) := by
  change C.weight r _ _ = _
  rw [C.weight_restrict r (subset_univ (incident g p q)) (fun i _ => ha.far i),← k.full]
  unfold sharedCos sharedSin
  push_cast
  exact two_pairs r (k.left_pair h) (k.right_pair h) (hm.link _ _ k.sa k.sb k.ab)
    (hm.link _ _ k.sc k.sd k.cd) (ha.near _ (at_root.mpr (.inl k.sa)))
    (ha.near _ (at_root.mpr (.inr k.sb))) (ha.near _ (at_root.mpr (.inl k.sc)))
    (ha.near _ (at_root.mpr (.inr k.sd))) (ha.remote k.a) (ha.remote k.c)
    (fun i hi => ha.near i (k.at_rest.mp hi).1) (k.witness h ha.remote)
    (k.witness h (fun i => (hm.remote i).mul_right (ha.remote i))) (k.card h hg)

structure Field (g : Bipart ι X) (C : Circuit ι X) (O : X → Op X) : Prop where
  on_site : ∀ i, Anti (C.P i) (O (g.src i))
  off_site : ∀ i j, g.src i ≠ g.src j → Commute (O (g.src i)) (C.P j)
  remote : ∀ i j, Commute (pauliZ (g.dst i)) (O (g.src j))

omit [DecidableEq ι] in
theorem local_product (k : Corner g p q) {O : X → Op X} (h : Field g C O) :
    LocalPair g C (O p * O q) p q := by
  have he (i) (hi : g.src i ≠ p) : Commute (O p) (C.P i) := by
    rw [← k.sa]
    exact h.off_site k.a i (by rwa [k.sa,ne_comm])
  have hf (i) (hi : g.src i ≠ q) : Commute (O q) (C.P i) := by
    rw [← k.sb]
    exact h.off_site k.b i (by rwa [k.sb,ne_comm])
  refine ⟨fun i hi => (he i (fun h => hi (at_root.mpr (.inl h)))).mul_left
    (hf i (fun h => hi (at_root.mpr (.inr h)))),?_,?_⟩
  · intro i hi
    have ha := h.on_site i
    rcases at_root.mp hi with hx|hy
    · rw [hx] at ha
      exact ha.mul_right (hf i (hx.symm ▸ k.ne)).symm
    rw [hy] at ha
    exact ha.right_mul (he i (hy.symm ▸ k.ne.symm)).symm
  · intro i
    simpa only [k.sa,k.sb] using (h.remote i k.a).mul_right (h.remote i k.b)

def reverse (g : Bipart ι X) : Bipart ι X :=
  ⟨g.dst,g.src,fun i j => (g.apart j i).symm,fun h k => g.unique k h⟩

omit [Fintype X] [DecidableEq ι] [DecidableEq X] in
theorem reversed (h : g.Regular) : (reverse g).Regular := ⟨h.r,h.l⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem left_leaf (g : Bipart ι X) : Leaf g g.circuit :=
  ⟨fun i => g.z_dst i i rfl,g.z_dst_off⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem right_leaf (g : Bipart ι X) : Leaf (reverse g) g.circuit :=
  ⟨fun i => g.z_src i i rfl,g.z_src_off⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem left_z (g : Bipart ι X) : Field g g.circuit pauliZ :=
  ⟨fun i => (g.z_src i i rfl).symm,g.z_src_off,fun _ _ => z_z ..⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem right_z (g : Bipart ι X) : Field (reverse g) g.circuit pauliZ :=
  ⟨fun i => (g.z_dst i i rfl).symm,g.z_dst_off,fun _ _ => z_z ..⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem left_x (g : Bipart ι X) : Field g g.circuit pauliX :=
  ⟨fun _ => ((anti_yx _).symm.mul_right (x_x _ _)).symm,
    fun _ _ h => (x_y h).mul_right (x_x ..),fun i j => z_x (g.apart j i).symm⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem right_y (g : Bipart ι X) : Field (reverse g) g.circuit skewY :=
  ⟨fun _ => ((anti_yx _).right_mul (y_y ..)).symm,
    fun _ _ h => (y_y ..).mul_right (x_y h.symm).symm,fun i j => z_y (g.apart i j)⟩

end Trial
end FrustratedXXZ
