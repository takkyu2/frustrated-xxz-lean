module

public import XXZ.NoGrad

/-!
# Spatial averaging of stationary transverse components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}


theorem dot_left_block (L : ℕ) (f : Site L → Spot) :
    dot t K μ ω (block L f) A = block L (fun i => dot t K μ ω (f i) A) := by
  simp only [block,dot,star_sum,star_smul,star_trivial,sum_mul,smul_mul_assoc,map_sum,map_smul]

theorem dot_right_block (L : ℕ) (f : Site L → Spot) :
    dot t K μ ω A (block L f) = block L (fun i => dot t K μ ω A (f i)) := by
  simp only [block,dot,mul_sum,mul_smul_comm,map_sum,map_smul]

def xBlock (L : ℕ) : Spot := block L (fun i => exciter true (liftSite L i))

theorem xBlock_size (h : Minimizes t K μ ω) (L : ℕ) :
    size t K μ ω (xBlock L) = XY.sample L (fun y =>
      dot t K μ ω (exciter true 0) (exciter true y)) := by
  have he (x y : Cell) (a b : Bool) :
      ω [(x,a),(y,b)] = ω [(0,a),(y-x,b)] := by
    simpa using h.1.2 x [(0,a),(y-x,b)]
  unfold size xBlock
  rw [dot_left_block]
  simp only [dot_right_block,XY.sample,excite_dot h]
  congr 1
  funext i
  congr 1
  funext j
  rw [he _ _ false false,he _ _ false true,he _ _ true false,he _ _ true true]

theorem xBlock_limit (h : Extremal t K μ ω) :
    Tendsto (fun L => size t K μ ω (xBlock L)) atTop (𝓝 (transverse ω ^ 2)) := by
  have he (a b : Bool) : Tendsto (fun L => XY.sample L (fun x => ω [(0,a),(x,b)]))
      atTop (𝓝 (ω [(0,a)] * ω [(0,b)])) := by
    simpa [plane,Shifts.word] using h.ergodic.cluster [(0,a)] [(0,b)]
  have hs := ((he false false).add (he false true)).add ((he true false).add (he true true))
  simp only [xBlock_size h.1,excite_dot h.1,← sample_re,sample_add]
  have hn := Complex.continuous_re.continuousAt.tendsto.comp hs
  simp only [Function.comp_def,Complex.add_re,Complex.mul_re,creation_amplitude h.1.1.1,
    Complex.conj_re,Complex.conj_im,amplitude] at hn
  rw [transverse_eq h.1.1.1,amplitude]
  convert hn using 2
  ring

theorem NoGrad.stationary (hg : NoGrad t K μ) (h : Extremal t K μ ω)
    (hx : transverse ω = 0) (x : Cell) : Silent t K μ ω (exciter true x) := by
  apply Silent.close h.1 (drive true x).patch
  intro ε he
  have hl := xBlock_limit h
  rw [hx,zero_pow (by decide : 2 ≠ 0)] at hl
  obtain ⟨L,hL⟩ := (hl.eventually (gt_mem_nhds he)).exists
  refine ⟨exciter true x - xBlock L, (drive true x).patch.sub ?_, ?_, by
    rw [sub_sub_cancel]; exact hL.le⟩
  · exact PatchOp.sum _ (fun i _ => (drive true (liftSite L i)).patch.real _)
  have hs := Silent.sum (F := fun i => (volume L)⁻¹ •
    (exciter true x - exciter true (liftSite L i))) univ
    (fun i _ => (hg ω h.1 true x _).real _)
  simp only [smul_sub,sum_sub_distrib] at hs
  exact (show block L (fun _ => exciter true x) = exciter true x from block_const _ _) ▸
    (show Silent t K μ ω (block L (fun _ => exciter true x) - xBlock L) from hs)

end XY.Square.Pulse
