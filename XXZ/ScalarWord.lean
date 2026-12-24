module

public import XXZ.TileClosure

/-!
# Neutral data determine a state with nonzero saturated condensate amplitude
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

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

def lowerBlock (L : ℕ) := block L (fun i => letter (liftSite L i) false)

theorem lower_patch (L : ℕ) : PatchOp (lowerBlock L) :=
  PatchOp.sum _ fun _ _ => (PatchOp.single ..).real _

theorem lower_size (h : Minimizes t K μ ω) (L : ℕ) :
    size t K μ ω (lowerBlock L) = window ω (univ.map (liftSite L)) := by
  unfold size lowerBlock
  rw [dot_left_block]
  simp only [dot_right_block]
  simp only [dot,letter_adj,Bool.not_false,read_letters h,
    block_formula,window_mapped,pair,← sum_div,div_div,volume,pow_two]

theorem lower_center (h : Minimizes t K μ ω) (L : ℕ) :
    dot t K μ ω (lowerBlock L) 1 = (amplitude ω).re := by
  rw [dot_sym h (lower_patch L) PatchOp.one,lowerBlock,dot_right_block]
  have he (i) : dot t K μ ω 1 (letter (liftSite L i) false) = (amplitude ω).re := by
    rw [dot,star_one,one_mul,letter_eq,read_chain h]
    simpa [amplitude] using congrArg Complex.re (h.1.2 (liftSite L i) [(0,false)])
  simp only [he,block_const]

theorem lower_norm (h : Minimizes t K μ ω) (he : condensate ω = (amplitude ω).re^2) :
    Tendsto (fun L => size t K μ ω (lowerBlock L - (amplitude ω).re • (1:Spot)))
      atTop (𝓝 0) := by
  have hl := condensate_limit h.1
  let r := (amplitude ω).re
  have hh := (((hl.sub_const (r*r)).sub_const (r*r)).add_const (r*r))
  rw [he,show (amplitude ω).re^2 - r*r - r*r + r*r = 0 by unfold r; ring] at hh
  apply hh.congr
  intro L
  have hu : dot t K μ ω 1 1 = 1 := by rw [dot,star_one,one_mul,patch_unit h]
  rw [size,dot_sub,dot_diff,dot_diff,dot_real,dot_real,dot_scaled,dot_scaled,hu,
    dot_sym h PatchOp.one (lower_patch _),lower_center h,← lower_size h,size]
  unfold r
  ring

theorem lower_dot (h : Minimizes t K μ ω) (he : condensate ω = (amplitude ω).re^2)
    (ha : PatchOp A) :
    Tendsto (fun L => dot t K μ ω (lowerBlock L) A)
      atTop (𝓝 ((amplitude ω).re * measureAt t K μ ω A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have hv : dot t K μ ω 1 A = measureAt t K μ ω A := by rw [dot,star_one,one_mul]
  have hh := (lower_norm h he).mul_const (size t K μ ω A + 1)
  rw [zero_mul] at hh
  refine small_of_sq (fun L => ?_) hh
  rw [← hv,← dot_real,← dot_sub]
  exact dot_cs h ((lower_patch L).sub (PatchOp.one.real _)) ha

theorem read_scaled (h : Minimizes t K μ ω) (z : ℂ) (u : Word Cell) :
    measureAt t K μ ω (z • atWord u) = (z * ω u).re := by
  change sensor _ _ _ _ (orbit _) = _
  rw [map_smul orbit,orbit_atWord,(sensor_spec h).2]

theorem same_lower (hw : Minimizes t K μ ω) (hv : Minimizes t K μ η)
    (he : Agrees ω η) (hc : condensate ω = (amplitude ω).re^2)
    (ha : (amplitude ω).re = (amplitude η).re) (hp : (amplitude ω).re ≠ 0) : ω = η := by
  have hc' : condensate η = (amplitude η).re^2 := by rw [← he.condensed,hc,ha]
  have hh (n : ℕ) : ∀ u : Word Cell, XY.diff u = -(n:ℤ) → ω u = η u := by
    induction n with
    | zero =>
      intro u hu
      exact he u (by change XY.diff _ = 0; simpa using hu)
    | succ n ih =>
      intro u hu
      have heq (x : Cell) : ω ((x,true)::u) = η ((x,true)::u) := by
        apply ih
        rw [show (x,true)::u = [(x,true)]++u from rfl,diff_add,show XY.diff [(x,true)] = 1 by rfl]
        omega
      have hf (z : ℂ) : (z * ω u).re = (z * η u).re := by
        have hs := (PatchOp.atom u).scale z
        have hx := lower_dot hw hc hs
        have hy := lower_dot hv hc' hs
        rw [ha,read_scaled hw] at hx
        rw [read_scaled hv] at hy
        refine mul_left_cancel₀ (show (amplitude η).re ≠ 0 by rw [← ha]; exact hp)
          (tendsto_nhds_unique_of_eventuallyEq hx hy (Eventually.of_forall fun L => ?_))
        simp only [lowerBlock,dot_left_block]
        simp only [dot,letter_adj,Bool.not_false,mul_smul_comm,
          ← atWord_step,read_scaled hw,read_scaled hv,heq]
      exact Complex.ext (by simpa using hf 1) (by simpa using hf Complex.I)
  funext u
  rcases le_total (XY.diff u) 0 with hu|hu
  · exact hh (XY.diff u).natAbs u (by omega)
  have ha' := hh (XY.diff u).natAbs (adjW u) (by rw [Upper.adj_charge]; omega)
  rw [hw.1.1.valid.conj,hv.1.1.valid.conj] at ha'
  exact (starRingEnd ℂ).injective ha'

end XY.Square.Pulse
