module

public import J1J2.SurfaceShift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

variable {N : ℕ → ℕ} {G D Y : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {a : Bool}

theorem along (b : Boxes N φ (fun _ => 1/2) Y G) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Boxes (N ∘ j) (fun n => φ (j n)) (fun _ => 1/2) (Y ∘ j) (G ∘ j) :=
  ⟨b.grows.comp hj,fun n => b.even (j n),fun n => b.pos (j n),fun n => b.vertical (j n),
    fun n => b.diag (j n),fun n => b.upper (j n),fun n => b.ground (j n)⟩

theorem sublimit (b : Boxes N φ (fun _ => 1/2) Y G) (j : ℕ → ℕ) :
    ∃ (ω : State) (k : ℕ → ℕ), StrictMono k ∧
    converges (N:=N ∘ (j ∘ k)) (fun n => φ (j (k n))) ω := by
  obtain ⟨w,_,k,hk,h⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => inBox (N (j n)) (φ (j n)))
    (fun n => mem_bounded.mpr (inBox_bound (b.ground (j n)).1))
  exact ⟨w,k,hk,h⟩

theorem event_limit {u : ℕ → ℝ} {X : ℝ} (a : Bool)
    (h : Tendsto (fun n => face a (u n)) atTop (𝓝 (face a X))) :
    Tendsto u atTop (𝓝 X) := by
  simpa only [Function.comp_def,flip] using (compact_face a).continuousAt.tendsto.comp h

/-- At any subsequential limit the maximizing or minimizing longitudinal
energy is forced by the tilted finite variational principle. -/
theorem exposed (b : Boxes N φ (fun _ => 1/2) (fun n => shift a (D n)) G)
    (hw : converges φ ω) (hd : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop (𝓝 g))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop) (hp : ∀ n, 0 < D n)
    (he : Tendsto (fun n => extreme a (G n)) atTop (𝓝 (extreme a g))) :
    zRate g ω = extreme a g := by
  have hf := (compact_face a).continuousAt.tendsto.comp (converging b hw hg)
  have hl := ((compact_face a).continuousAt.tendsto.comp he).sub (cost_vanish (a:=a) hd hg hs)
  rw [sub_zero] at hl
  have h := le_of_tendsto_of_tendsto hl hf (Eventually.of_forall fun n =>
    (squeeze (a:=a) (b.even n) (hp n) (b.ground n)).1.trans
      (squeeze (a:=a) (b.even n) (hp n) (b.ground n)).2)
  have hm := b.minimum hw tendsto_const_nhds (tilt a hd) hg
  simpa only [flip] using congrArg (face a) (le_antisymm (toward a g hm) h)

/-- Ground-state longitudinal bond energies along a single sequence of growing even tori converge to the
thermodynamic one-sided derivative, without assuming local state convergence or infinite-volume uniqueness. -/
theorem readout (b : Boxes N φ (fun _ => 1/2) (fun n => shift a (D n)) G)
    (hd : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop (𝓝 g))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop) (hp : ∀ n, 0 < D n)
    (he : Tendsto (fun n => extreme a (G n)) atTop (𝓝 (extreme a g))) :
    Tendsto (fun n => secant (N n) (G n) (shift a (D n))) atTop (𝓝 (extreme a g)) ∧
    Tendsto (fun n => response (G n) (φ n)) atTop (𝓝 (extreme a g)) := by
  have hu : Tendsto (fun n => response (G n) (φ n)) atTop (𝓝 (extreme a g)) := by
    apply tendsto_of_subseq_tendsto
    intro j hj
    obtain ⟨w,k,hk,hw⟩ := sublimit b j
    have hr := hj.comp hk.tendsto_atTop
    have ha := along b hr
    have hw' := exposed (a:=a) (D:=D ∘ (j ∘ k)) ha hw (hd.comp hr) (hg.comp hr)
      (hs.comp hr) (fun _ => hp _) (he.comp hr)
    exact ⟨k,hw' ▸ converging ha hw (hg.comp hr)⟩
  refine ⟨event_limit a ?_,hu⟩
  have hf := (compact_face a).continuousAt.tendsto.comp hu
  have hl := ((compact_face a).continuousAt.tendsto.comp he).sub (cost_vanish (a:=a) hd hg hs)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hf
    (fun n => (squeeze (a:=a) (b.even n) (hp n) (b.ground n)).1)
    (fun n => (squeeze (a:=a) (b.even n) (hp n) (b.ground n)).2)

end Surface
end FrustratedXXZ
