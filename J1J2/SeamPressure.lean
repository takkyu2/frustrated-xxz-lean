module

public import J1J2.SeamBond
public import J1J2.Correlations

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel


variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table Y} {ω : State}
variable {D : Table Patch}

theorem pull_moment (hm : Rep m) (f : X ↪ Y) (A : Op X) :
    moment (pull f m) A = moment m (extendOp f A) := (hm.embedded f A).symm

theorem lift_ladder (f : X ↪ Y) (i : X) (b : Bool) :
    extendOp f (ladder i b) = ladder (f i) b := by
  simpa using extend_word f [(i,b)]

theorem lift_x (f : X ↪ Y) (i : X) : extendOp f (pauliX i) = pauliX (f i) := by
  rw [pauliX,extend_add,lift_ladder,lift_ladder,pauliX]

theorem lift_y (f : X ↪ Y) (i : X) : extendOp f (skewY i) = skewY (f i) := by
  rw [skewY,extend_sub,lift_ladder,lift_ladder,skewY]

theorem lift_z (f : X ↪ Y) (i : X) : extendOp f (pauliZ i) = pauliZ (f i) := by
  rw [pauliZ,extend_sub,extend_one,extend_smul,hop,extend_mul,lift_ladder,lift_ladder]
  rfl

theorem lift_link (hm : Rep m) (f : X ↪ Y) (t K : ℝ) (a b : X) :
    link (pull f m) t K a b = link m t K (f a) (f b) := by
  simp only [link,pull_moment hm,extend_mul,lift_x,lift_y,lift_z]

def row (D : Table Patch) (K g : ℝ) (i : Row) : ℝ :=
  link D (1/2) K (face i (0,0)) (face i (1,0)) +
  link D (1/2) K (face i (0,0)) (face i (0,1)) +
  g*(link D (-(1/2)) K (face i (0,0)) (face i (1,1)) +
     link D (-(1/2)) K (face i (0,1)) (face i (1,0)))

theorem read_density (hw : TI ω) (hD : Rep D)
    (h : ∀ w, (4:ℂ)*pull root ω w = ∑ i : Row, pull (face i) D w) (K g : ℝ) :
    16*density (1/2) K g (swapX ω) = ∑ i, row D K g i := by
  have h₀ := shifted_value hw h (a:=(0,0)) (b:=(1,0)) (by decide) (1/2) K
  have h₁ := shifted_value hw h (a:=(0,0)) (b:=(0,1)) (by decide) (1/2) K
  have h₂ := shifted_value hw h (a:=(0,0)) (b:=(1,1)) (by decide) (-(1/2)) K
  have h₃ := shifted_value hw h (a:=(0,1)) (b:=(1,0)) (by decide) (-(1/2)) K
  rw [show root (1,0)-root (0,0)=step false by decide] at h₀
  rw [show root (0,1)-root (0,0)=step true by decide] at h₁
  rw [show root (1,1)-root (0,0)=diagStep false by decide] at h₂
  rw [show root (1,0)-root (0,1)=diagStep true by decide] at h₃
  simp only [lift_link hD] at h₀ h₁ h₂ h₃
  simp only [density,Fintype.sum_bool,row,sum_add_distrib,← Finset.mul_sum,← h₀,← h₁,← h₂,← h₃]
  ring

variable {d k : Type} [Fintype k] [Fintype d] [DecidableEq d]
variable {T : k → Config Row → Strip.Mat d} {ρ : Strip.Mat d} {U : Op Bool}

theorem trial (h : Strip.Flow T ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hu : IsGate U) (K g : ℝ) : ∃ v, TI v ∧
    16*density (1/2) K g v = ∑ i, row (joined (finite T ρ 2) U) K g i := by
  obtain ⟨m,hm,he⟩ := joined_state h hd ht hu
  obtain ⟨v,hv,hv'⟩ := average hm he
  have hr := hm.rep (patch 0 0)
  rw [he] at hr
  exact ⟨swapX v,swapX_ti hv,read_density hv hr hv' K g⟩

theorem lower {K g : ℝ} (hw : Minimizer (1/2) K g ω)
    (h : Strip.Flow T ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1) (hu : IsGate U) :
    -(∑ i, row (joined (finite T ρ 2) U) K g i)/32 ≤
      2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  obtain ⟨v,hv,he⟩ := trial h hd ht hu K g
  have hm := hw.2 v hv
  rw [corr_density] at hm
  linarith only [hm,he]

end Seam

end FrustratedXXZ
