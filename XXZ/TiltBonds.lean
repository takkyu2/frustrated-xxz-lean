module

public import XXZ.TiltPair

/-!
# The cost of a uniform symmetric rotation of a translation-invariant state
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

variable {m : Table X} {p q h : ℝ}

def centeredZ (ω : State) := pairs ω - 2*rho ω

theorem z_bounds (hw : TI ω) : -1 ≤ centeredZ ω ∧ centeredZ ω ≤ 0 := by
  have hn := (pairs_bounds hw.holes).1
  rw [pairs_holes hw] at hn
  unfold centeredZ
  constructor <;> linarith [(pairs_bounds hw).1,(pairs_bounds hw).2.1]

theorem pair_rotation (hw : TI ω) (hs : a^2+b^2=1) (hp : p^2+q^2=1)
    (hc : Neel.cosine p q = 0) (hd : Neel.sine p q = 1) (e : Bool) :
    let R := fun η => joint η 0 (step e) - rho η
    R (spin a b ω) + R (spin a (-b) ω) =
      2 * R ω + 2 * Neel.sine a b ^ 2 * (R (spin p q ω) - R ω) := by
  let F : Finset Cell := {0,step e}
  let i : F := ⟨0,by simp [F]⟩
  let j : F := ⟨step e,by simp [F]⟩
  let f := inPatch F
  have hr (u v : ℝ) : spin u v (pull f ω) = pull f (spin u v ω) :=
    funext fun _ => (spin_relabel ..).symm
  have hz (η : State) (h : TI η) :
      zz (pull f η) i j = 4 * (joint η 0 (step e) - rho η) + 1 := by
    rw [read_zz (m := pull f η) (h.1 _ f)]
    change 4 * joint η 0 (step e) - 2 * pair η 0 0 - 2 * pair η (step e) (step e) + 1 = _
    rw [diag_pair h,diag_pair h]
    ring
  have hl := pair_tilt (m := pull f ω) (hw.1 _ f) hs hp hc hd i j
  have hn : a^2 + (-b)^2 = 1 := by simpa using hs
  rw [hr,hr,hr,hz _ (hw.spin hs),hz _ (hw.spin hn),hz _ hw,hz _ (hw.spin hp)] at hl
  dsimp only
  linarith only [hl]

theorem delta_energy (hw : TI ω) (hs : a^2+b^2=1) (t K : ℝ) :
    densityEnergy t K (2*K) (spin a b ω) - densityEnergy t K (2*K) ω =
    (2*t+K) * (centeredZ (spin a b ω) - centeredZ ω) := by
  have hex (e : Bool) := exchange_spin hs hw.1 (step_ne e)
  have hdi (x : Cell) : (corr (spin a b ω) x x).re = rho (spin a b ω) := diag_pair (hw.spin hs) x
  have hd (x : Cell) : (corr ω x x).re = rho ω := diag_pair hw x
  simp only [densityEnergy,pairs,centeredZ,Fintype.sum_bool,Neel.exchange,hdi,hd] at hex ⊢
  linear_combination -t/2 * hex true - t/2 * hex false

theorem uniform_cost (hw : TI ω) (hs : a^2+b^2=1) (hk : 0 ≤ 2*t+K) :
    densityEnergy t K (2*K) (spin a b ω) + densityEnergy t K (2*K) (spin a (-b) ω) ≤
      2 * densityEnergy t K (2*K) ω + 2 * (2*t+K) * Neel.sine a b ^ 2 := by
  obtain ⟨p,q,hp,hc,hd⟩ := choose_angle (c := 0) (d := 1) (by norm_num)
  have hi : centeredZ (spin a b ω) + centeredZ (spin a (-b) ω) = 2 * centeredZ ω +
      2 * Neel.sine a b ^ 2 * (centeredZ (spin p q ω) - centeredZ ω) := by
    simp only [centeredZ,pairs,Fintype.sum_bool]
    have he (e) := pair_rotation hw hs hp hc hd e
    dsimp only at he
    linarith only [he true,he false]
  have hn : a^2 + (-b)^2 = 1 := by simpa using hs
  have hle : centeredZ (spin p q ω) - centeredZ ω ≤ 1 := by
    linarith [(z_bounds (hw.spin hp)).2,(z_bounds hw).1]
  linear_combination delta_energy hw hs t K + delta_energy hw hn t K + (2*t+K)*hi +
    (2*(2*t+K)*Neel.sine a b ^ 2)*hle

end Axis

end XY.Square.Pulse
