module

public import XXZ.BoardSecond

/-!
# Pure staggered order equals the square of the signed one-point function
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem mag_formula (ω : State) :
    mag ω = block 1 fun i => color 1 i * occAt ω (liftSite 1 i) := by
  simp only [mag,signedWord,occAt,block,Complex.re_sum,Complex.smul_re,smul_eq_mul]

theorem mag_translate (h : Repeats 1 ω) (x : Cell) :
    block 1 (fun j => color 1 j * occAt ω (x+liftSite 1 j)) = stagger x * mag ω := by
  have hh := congrArg Complex.re (signed_shift h num x)
  simpa only [mag,signedWord,occAt,block,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    add_comm x] using hh

theorem bragg (ht : 0 < t) (hk : 0 < K) (h : Pure t K (2*K) 1 ω) :
    bz (cellMean 1 ω) = mag ω ^ 2 := by
  let m := bz (cellMean 1 ω)
  let f (i j : Site 1) := color 1 j *
    (occAt ω (liftSite 1 i) * occAt ω (liftSite 1 i + liftSite 1 j))
  have hx (j : Site 1) : block 1 (fun i => f i j) = color 1 j * (1/4) + m := by
    unfold f
    rw [← block_mul,second_moment ht hk h,mul_add,← mul_assoc]
    rw [show color 1 j * stagger (liftSite 1 j) = 1 from color_unit _,one_mul]
  have hy (i : Site 1) : block 1 (f i) = mag ω * (color 1 i * occAt ω (liftSite 1 i)) := by
    have he := congrArg (occAt ω (liftSite 1 i) * ·) (mag_translate h.min.1 (liftSite 1 i))
    rw [block_mul] at he
    calc
      _ = _ := (show block 1 (f i) = block 1 (fun j => occAt ω (liftSite 1 i) *
        (color 1 j * occAt ω (liftSite 1 i + liftSite 1 j))) from by
          exact congrArg (block 1) (funext fun j => mul_left_comm ..))
      _ = _ := by rw [he]; unfold color; ring
  have hh := exchange 1 1 f
  simp only [hx,hy] at hh
  rw [← block_mul,← mag_formula,← pow_two] at hh
  rw [hh]
  have hz : block 1 (fun j => color 1 j * (1/4) + m) =
      block 1 (color 1) * (1/4) + block 1 (fun _ => m) := by
    simp only [block,smul_eq_mul,mul_add,sum_add_distrib,Finset.sum_mul,mul_assoc]
  rw [hz,color_zero four,zero_mul,zero_add,block_const]

end Axis

end XY.Square.Pulse
