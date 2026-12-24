module

public import J1J2.Calibrate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

variable {ε : ℝ}

def Calibrated (D ε g : ℝ) (ω : State) :=
  |zRate g ω + D*bZ ω - leftRate 0| < ε ∧
  |zRate g ω - D*(bX ω+bY ω) - rightRate 0| < ε

/-- The unperturbed identities have an error going to zero uniformly
over all the tilted minimizing faces. The anisotropy and frustration
may approach their limits at unrelated rates. -/
theorem Calibration.stable (hD : Calibration D) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c → ∀ K, |K-1| ≤ c →
      ∀ ω, Ground (1/2) K g ω → Calibrated D ε g ω := by
  by_contra! hn
  let d : ℕ → ℝ := fun n => 1/((n:ℝ)+4)
  have hd : Tendsto d atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono ?_
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    intro n
    linarith
  have hp (n) : 0 < d n ∧ d n ≤ 1/4 := by
    unfold d
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by simp)⟩
  choose g hg hg' K hK v hv hf using fun n => hn (d n) (hp n).1 (hp n).2
  obtain ⟨ω,hw,j,hj,he⟩ := Square.ti_compact.tendsto_subseq (x:=v) (fun i => (hv i).1)
  have ht := (squeeze_zero hg hg' hd).comp hj.tendsto_atTop
  have htK : Tendsto K atTop (𝓝 1) := by
    have h := squeeze_zero_norm (f:=fun i => K i-1)
      (fun n => by simpa only [Real.norm_eq_abs] using hK n) hd
    simpa using h.add_const 1
  have hy := htK.comp hj.tendsto_atTop
  have h0 := ground_limit (tendsto_const_nhds (x:=(1/2:ℝ))) hy ht he
    (Eventually.of_forall fun i => hv (j i))
  have hs : ∀ᶠ i in atTop, 0 ≤ (1/2:ℝ) ∧ 0 ≤ (K ∘ j) i ∧ 0 ≤ (g ∘ j) i ∧
      Ground (1/2) ((K ∘ j) i) ((g ∘ j) i) ((v ∘ j) i) :=
    (hy.eventually (lt_mem_nhds zero_lt_one)).mono fun i hi =>
      ⟨by norm_num,hi.le,hg _,hv _⟩
  have hz := longitudinal_continuity he hw tendsto_const_nhds hy ht (by norm_num) zero_lt_one hs
  have hx := plane_continuity he hw tendsto_const_nhds hy ht (by norm_num) (by norm_num) hs
  have hr := physical_limit (tendsto_const_nhds (x:=(0:ℝ)))
    (tendsto_const_nhds (x:=(1:ℝ))) ht he
  have hl := (((hr.add (hz.const_mul D)).sub_const (leftRate 0))).abs
  have hu := (((hr.sub (hx.const_mul D)).sub_const (rightRate 0))).abs
  have ha : |zRate 0 ω + D*bZ ω - leftRate 0| < ε := by
    rwa [hD.plane _ h0,sub_self,abs_zero]
  have hb : |zRate 0 ω - D*(bX ω+bY ω) - rightRate 0| < ε := by
    rwa [hD.axis _ h0,sub_self,abs_zero]
  obtain ⟨i,hi,hj'⟩ := ((hl.eventually (gt_mem_nhds ha)).and
    (hu.eventually (gt_mem_nhds hb))).exists
  exact hf (j i) ⟨hi,hj'⟩

end FrustratedXXZ
