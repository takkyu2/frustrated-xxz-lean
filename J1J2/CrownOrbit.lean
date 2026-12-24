module

public import J1J2.Triangle
public import J1J2.Correlations
public import J1J2.SectorProof

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

abbrev Node := Fin 12
abbrev Shell := Fin 7
def site : Node → Cell := ![(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
def ray : Shell → Cell := ![(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]

def orbit (v : Cell) : List Cell :=
  let a := v.1
  let b := v.2
  [(a,b),(-a,-b),(a,-b),(-a,b),(b,a),(-b,-a),(b,-a),(-b,a)]

def image (θ : Fin 8) (i : Node) : Cell := (orbit (site i))[θ.val]'θ.isLt

set_option maxRecDepth 8192 in
theorem images : ∀ θ i j, image θ i = image θ j → i = j := by decide +kernel

def place (θ : Fin 8) : Node ↪ Cell := ⟨image θ,fun _ _ => images θ _ _⟩

def label (i j : Node) : Shell :=
  let u := (site j - site i).1.natAbs
  let v := (site j - site i).2.natAbs
  if max u v = 1 then if min u v = 0 then 0 else 1
  else if max u v = 2 then if min u v = 0 then 2 else if min u v = 1 then 3 else 4
  else if min u v = 0 then 5 else 6

def offsets (i j : Node) := List.ofFn fun θ => image θ j-image θ i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem orbit_test :
    ∀ i j, i ≠ j → (offsets i j).Perm (orbit (ray (label i j))) := by decide +kernel

def average (f : Cell → ℝ) (a : Shell) := ((orbit (ray a)).map f).sum/8

theorem reduce {i j : Node} (h : i ≠ j) (f : Cell → ℝ) :
    (∑ θ, f (place θ j - place θ i)) = 8*average f (label i j) := by
  have ha := ((orbit_test i j h).map f).sum_eq
  rw [offsets,List.map_ofFn,List.sum_ofFn] at ha
  unfold average
  rw [← ha]
  change (∑ θ, f (image θ j-image θ i)) =
    8*((∑ θ, f (image θ j-image θ i))/8)
  ring

theorem site_value (h : TI ω) (hb : Balanced ω) (b : Link 12) (θ : Fin 8) :
    b.value (pull (place θ) ω) =
    4*((b.t:ℝ)*transverseKernel ω (place θ b.y-place θ b.x) +
       (b.z:ℝ)*zPair ω (place θ b.y-place θ b.x)) := by
  let a := place θ b.x
  let c := place θ b.y
  have ha : 0 ≠ c-a := Ne.symm (sub_ne_zero.mpr ((place θ).injective.ne b.ne.symm))
  have hj : joint ω a c = joint ω 0 (c-a) := by
    simpa only [add_sub_cancel] using joint_shift h a (c-a)
  have hp : pair ω a c = pair ω 0 (c-a) := by
    simpa only [add_sub_cancel] using pair_shift h a (c-a)
  change (b.t:ℝ)*(2*pair ω a c) + (b.z:ℝ)*(1-2*(pair ω a a+pair ω c c-2*joint ω a c)) =
    4*((b.t:ℝ)*transverseKernel ω (c-a)+(b.z:ℝ)*zPair ω (c-a))
  rw [hp,hj,diag_pair h,diag_pair h,zPair,(hb _ ha).1]
  ring

theorem link_value (h : TI ω) (hb : Balanced ω) (b : Link 12) :
    ∑ θ, b.value (pull (place θ) ω) =
    32*((b.t:ℝ)*average (transverseKernel ω) (label b.x b.y) +
        (b.z:ℝ)*average (zPair ω) (label b.x b.y)) := by
  simp only [site_value h hb,← mul_sum,sum_add_distrib,reduce b.ne]
  ring

end Crown
end FrustratedXXZ
