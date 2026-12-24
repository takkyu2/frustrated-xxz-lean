module

public import XXZ.ChessZero

/-!
# Order parameters of periodic extreme states at half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace CellOrder

open Finset

variable {L : ℕ} {t K μ : ℝ} {ω η ξ : State} {x y : Cell} {u v w : Word Cell}


theorem Pure.constant_b (h : Pure t K (2*K) L ω) (ht : 0 < t) (hk : 0 ≤ K)
    (x : Cell) : ω [(x,false)] = amplitude ω := by
  have hu : Tendsto (fun z => cellMean L ω (adjW [(0,false)] ++ plane.word z [(0,false)]))
      cofinite (𝓝 (condensate (cellMean L ω) : ℂ)) := by
    apply (Instrument.pair_limit ht hk h.min.2).congr
    intro z
    simp [corr,adjW,flipW,Shifts.word,relabel,plane]
  have he := h.uniform _ hu x
  change ω [(x+0,false)] = _ at he
  rwa [add_zero] at he

theorem Pure.mean_b (h : Pure t K (2*K) L ω) (ht : 0 < t) (hk : 0 ≤ K) :
    amplitude (cellMean L ω) = amplitude ω := by
  have he (x : Cell) : atPos ω [(0,false)] x = amplitude ω := by
    change ω [(x+0,false)] = _
    rw [add_zero,h.constant_b ht hk]
  rw [amplitude,mean_word]
  simp only [he,block_const]

theorem Pure.condensed (h : Pure t K (2*K) L ω) (ht : 0 < t) (hk : 0 ≤ K) :
    condensate (cellMean L ω) = ‖amplitude ω‖^2 := by
  have hu : Tendsto (fun z => cellMean L ω (adjW [(0,false)] ++ plane.word z [(0,false)]))
      cofinite (𝓝 (condensate (cellMean L ω) : ℂ)) := by
    apply (Instrument.pair_limit ht hk h.min.2).congr
    intro z
    simp [corr,adjW,flipW,Shifts.word,relabel,plane]
  have he (i : Site L) : values ω [(0,false)] 0 i = amplitude ω := by
    change ω [(liftSite L i+0+0,false)] = _
    rw [h.constant_b ht hk]
  have hh := h.asymptotic _ hu 0 0
  simp only [second,he,block_const,Complex.conj_mul',← Complex.ofReal_pow] at hh
  exact Complex.ofReal_injective hh.symm

theorem even_sign (hl : Even (L+3)) (x : Cell) : stagger ((L+3) • x) = 1 := by
  obtain ⟨r,hr⟩ := hl
  rw [hr,add_smul,stagger_add,stagger_unit]

theorem real_n (hw : Local ω) (x : Cell) : corr ω x x = ((corr ω x x).re : ℂ) := by
  have he : conj (corr ω x x) = corr ω x x := (hw.valid.conj [(x,true),(x,false)]).symm
  exact Complex.ext rfl ((Complex.conj_eq_iff_im.mp he).trans (Complex.ofReal_im _).symm)

theorem Pure.clear (h : Pure t K (2*K) L ω) (ht : 0 < t) (hk : 0 < K) (hl : Even (L+3))
    (hz : ∀ x, (corr ω x x).re = 1/2) : bz (cellMean L ω) = 0 := by
  let v : Word Cell := [(0,true),(0,false)]
  have hh := h.min.2
  have he (i : Cell) : atPos ω v i = 1/2 := by
    change corr ω (i+0) (i+0) = _
    rw [add_zero,real_n h.min.1.1,hz]
    norm_num
  have ht' := h.mixed v v
  simp only [he,block_const] at ht'
  have hu := Complex.continuous_re.continuousAt.tendsto.comp ht'
  have hf := (Instrument.checker_limit ht.le hk hh).comp ((stride L).free 0).tendsto_cofinite
  have hv : Tendsto (fun x => (cellMean L ω (v ++ (stride L).word x v)).re)
      cofinite (𝓝 (bz (cellMean L ω) + 1/4)) := by
    apply (hf.add_const _).congr
    intro x
    change checkerCorr (cellMean L ω) 0 ((L+3) • x + 0) + 1/4 =
      joint (cellMean L ω) 0 ((L+3) • x + 0)
    rw [checker_formula hh.1,add_zero,even_sign hl,stagger_zero,Instrument.half_rho ht hk.le hh]
    ring
  have hy := Complex.continuous_re.continuousAt.tendsto.comp
    (sample_converges (Complex.continuous_ofReal.continuousAt.tendsto.comp hv))
  simp only [Function.comp_def,sample_re,Complex.ofReal_re] at hu hy
  have hx := tendsto_nhds_unique hu hy
  norm_num at hx
  linarith

end CellOrder

end XY.Square
