module

public import XXZ.PickGrid

/-!
# Polynomial functions of bounded degree and boundary specializations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Polynomial Complex

def Deg (n : ℕ) (f : ℂ → ℂ) := ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, p.eval z = f z

namespace Deg

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem of_poly (p : ℂ[X]) (hp : p.natDegree ≤ n) : Deg n (fun z => p.eval z) :=
  ⟨p,hp,fun _ => rfl⟩

theorem const (n : ℕ) (c : ℂ) : Deg n (fun _ => c) :=
  ⟨C c, by simp,fun _ => eval_C⟩

theorem linear (c b : ℂ) : Deg 1 (fun z => c + b*z) := by
  refine ⟨C c + C b*X,(natDegree_add_le ..).trans (max_le ?_ ?_),fun _ => by simp⟩
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem mono (h : Deg m f) (hm : m ≤ n) : Deg n f :=
  ⟨_,h.choose_spec.1.trans hm,h.choose_spec.2⟩

theorem congr (h : Deg n f) (he : ∀ z, f z = g z) : Deg n g := funext he ▸ h

theorem add (h : Deg n f) (k : Deg n g) : Deg n (fun z => f z + g z) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := k
  exact ⟨p+q,(natDegree_add_le ..).trans (max_le hp hq),by simp [hf,hg]⟩

theorem sub (h : Deg n f) (k : Deg n g) : Deg n (fun z => f z - g z) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := k
  exact ⟨p-q,(natDegree_sub_le ..).trans (max_le hp hq),by simp [hf,hg]⟩

theorem mul (h : Deg n f) (k : Deg m g) : Deg (n+m) (fun z => f z * g z) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [hf,hg]⟩

theorem mul_const (h : Deg n f) (c : ℂ) : Deg n (fun z => f z*c) := h.mul (const 0 _)
theorem const_mul (h : Deg n f) (c : ℂ) : Deg n (fun z => c*f z) :=
  (h.mul_const c).congr fun _ => mul_comm ..

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Deg n (f i)) :
    Deg n (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp; exact const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem diff (h : Deg n f) : Differentiable ℂ f := by
  obtain ⟨p,_,hp⟩ := h
  rw [← funext hp]
  exact fun z => (p.hasDerivAt z).differentiableAt

theorem contin (h : Deg n f) : Continuous f := h.diff.continuous

theorem deriv_deg (h : Deg n f) : Deg n (deriv f) := by
  obtain ⟨p,hp,hf⟩ := h
  rw [← funext hf]
  exact ⟨derivative p,(natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp),
    fun z => (p.hasDerivAt z).deriv.symm⟩

theorem real_deriv (h : Deg n f) (hr : ∀ x : ℝ, (f x).im = 0) (a : ℝ) :
    (deriv f a).im = 0 := by
  have hh := (((h.diff a).hasDerivAt.mul_const (-I)).real_of_complex)
  have he := hh.deriv
  simp [mul_neg,hr] at he
  exact he.symm

theorem anti (h : Deg n f) (hf : ∀ w : ℂ, 0 < w.im → f w ≠ 0)
    {z : ℂ} (hz : 0 ≤ z.im) (he : f z ≠ 0) : (deriv f z / f z).im ≤ 0 := by
  obtain ⟨p,_,hp⟩ := h
  have hu : Free p := fun w hw => (hp w).trans_ne (hf w hw)
  rw [← funext hp,(p.hasDerivAt z).deriv]
  exact hu.anti hz ((hp z).trans_ne he)

theorem interpolate_fn (h : Deg n f) (z : ℂ) :
    f z = ∑ i ∈ Finset.range (n+1), f (node 0 i) * (piece n 0 i).eval z := by
  obtain ⟨p,hp,hf⟩ := h
  conv => lhs; rw [← hf,interpolate p n hp 0]
  rw [eval_finsetSum]
  simp [hf]

end Deg

def OpenPair (F : ℂ → ℂ → ℂ) :=
  ∀ x y : ℂ, 0 < x.im → 0 < y.im → F x y ≠ 0

variable {F : ℂ → ℂ → ℂ} {n k : ℕ}

theorem OpenPair.symm (h : OpenPair F) : OpenPair (fun x y => F y x) :=
  fun x y hx hy => h y x hy hx

theorem OpenPair.boundary (h : OpenPair F) (hx : ∀ y, Deg k (fun x => F x y))
    (hy : ∀ x, Deg n (F x)) (a : ℝ) (ha : F a 0 ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    F a z ≠ 0 := by
  intro he
  have ht : Tendsto (fun s : ℝ => (a:ℂ)+s*I) (𝓝[>] 0) (𝓝 (a:ℂ)) := by
    have hv : Continuous (fun s : ℝ => (a:ℂ)+s*I) := by fun_prop
    simpa using (hv.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hb : ‖F a 0‖ ≤ spread n z 0 * ‖F a z‖ := by
    refine le_of_tendsto_of_tendsto
      (((hx 0).contin.continuousAt.tendsto.comp ht).norm)
      (((hx z).contin.continuousAt.tendsto.comp ht).norm.const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    let w := (a:ℂ)+s*I
    have hw : 0 < w.im := by simpa [w] using (show 0 < s from hs)
    obtain ⟨q,hq,hf⟩ := hy w
    have hh : Free q := fun y hu => (hf _).trans_ne (h w y hw hu)
    change ‖F w 0‖ ≤ _ * ‖F w z‖
    rw [← hf,← hf z]
    exact hh.bound hq hz _
  simp [he,ha] at hb

end XY.Square.Upper
