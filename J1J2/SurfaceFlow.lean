module

public import J1J2.SurfacePattern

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

theorem endpoint (a : Bool) (hr : 0 < radiusSq) (hg : Tendsto G atTop (𝓝 0))
    (hu : ∀ n, 0 ≤ G n) : Tendsto (fun n => extreme a (G n)) atTop (𝓝 (extreme a 0)) := by
  have he : Tendsto G atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hg,Eventually.of_forall hu⟩
  cases a
  · exact (rates_continuous hr).1.comp he
  exact (rates_continuous hr).2.1.comp he

/-- The size and both couplings vary. The ground vector may be chosen
anew at every size. The side is resolved if the increment dominates
the surface-to-volume ratio, independently of how g tends to zero. -/
theorem outer (b : Boxes N φ (fun _ => 1/2) (fun n => shift a (D n)) G)
    (hd : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop (𝓝 0))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop) (hp : ∀ n, 0 < D n) :
    Tendsto (fun n => signal (φ n)) atTop (𝓝 (pattern a)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨w,k,hk,hw⟩ := sublimit b j
  have hr := hj.comp hk.tendsto_atTop
  have ha := along b hr
  have hy := (tilt a hd).comp hr
  have hm := ha.minimum hw tendsto_const_nhds hy (hg.comp hr)
  have he : (bX w,bY w,bZ w) = pattern a := forced hm (equal_xy ha hw) (fun hp' =>
    exposed (a:=a) (D:=D ∘ (j ∘ k)) ha hw (hd.comp hr) (hg.comp hr)
      (hs.comp hr) (fun _ => hp _) ((endpoint a hp' hg b.diag).comp hr))
  exact ⟨k,he ▸ signal_limit ha hw hy (hg.comp hr)⟩

theorem balanced (b : Boxes N φ (fun _ => 1/2) (fun _ => 1) G)
    (hw : converges φ ω) (hg : Tendsto G atTop (𝓝 0)) :
    zRate 0 ω = physical (1/2) 1 0 ω / 3 := by
  have he := converging b hw hg
  have hf := (physical_limit (tendsto_const_nhds (x:=(1/2:ℝ))) (tendsto_const_nhds (x:=1))
    hg (show Tendsto (fun n => inBox (N n) (φ n)) atTop (𝓝 ω) from hw)).div_const 3
  refine tendsto_nhds_unique he (hf.congr fun n => ?_)
  have hn := b.ground n
  rw [← hn.average_eq (b.even n) (b.pos n) (b.vertical n) (b.diag n) (b.upper n),
    hn.average (b.even n), ← response_eq _ hn.1]
  exact (FiniteSweep.level_rate (b.even n) (b.diag n) (b.upper n) hn).symm

theorem center (b : Boxes N φ (fun _ => 1/2) (fun _ => 1) G)
    (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => signal (φ n)) atTop (𝓝 (radiusSq/3,radiusSq/3,radiusSq/3)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨w,k,hk,hw⟩ := sublimit b j
  have hr := hj.comp hk.tendsto_atTop
  have ha := along b hr
  have hm := ha.minimum hw tendsto_const_nhds tendsto_const_nhds (hg.comp hr)
  have he := symmetric hm (equal_xy ha hw) (balanced ha hw (hg.comp hr))
  exact ⟨k,he ▸ signal_limit ha hw tendsto_const_nhds (hg.comp hr)⟩

end Surface
end FrustratedXXZ
