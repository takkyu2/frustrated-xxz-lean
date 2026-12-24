module

public import J1J2.SectorCode

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

/-- Two-site interaction term storing the site pair together with its transverse exchange and longitudinal Z-product coefficients. -/
structure Link (n : ℕ) where
  x : Fin n
  y : Fin n
  t : ℤ
  z : ℤ
  ne : x ≠ y

namespace Link

variable (e : Link n)

def flag (k : ℕ) := k.testBit e.x.val ^^ k.testBit e.y.val

def field (k : ℕ) := bif e.flag k then -e.z else e.z
def hopAt (a : ℕ) := bif a == mask e.x e.y then e.t else 0

def exchange : RealOp (Fin n) := Matrix.of fun σ τ =>
  if active (code σ) (code σ ^^^ code τ) then (e.hopAt (code σ ^^^ code τ):ℝ) else 0

def value (m : Table (Fin n)) :=
  (e.t:ℝ) * (2*pair m e.x e.y) + (e.z:ℝ) *
    (1-2*(pair m e.x e.x + pair m e.y e.y - 2*joint m e.x e.y))

theorem exchange_eq (σ τ : Spin n) :
    e.exchange σ τ =
      if σ e.x = σ e.y then 0 else (if τ = Diag.flip e.x e.y σ then (e.t:ℝ) else 0) := by
  rw [exchange,Matrix.of_apply]
  by_cases ha : (code σ ^^^ code τ) = mask e.x e.y
  · simp only [ha,touches e.ne,hopAt,beq_self_eq_true]
    by_cases hd : σ e.x = σ e.y
    · simp [hd]
    simp [hd,(flip_iff hd).mp ha]
  have hx : e.hopAt (code σ ^^^ code τ) = 0 := by simp [hopAt,ha]
  rw [hx]
  by_cases hd : σ e.x = σ e.y
  · simp [hd]
  have hn := mt (flip_iff hd).mpr ha
  simp [hd,hn]

theorem motion {m : Table (Fin n)} (hm : Rep m) :
    expect m e.exchange = (e.t:ℝ) * (2*pair m e.x e.y) := by
  rw [expect,edge_identity hm e.ne,mul_sum]
  apply sum_congr rfl
  intro σ _
  by_cases hd : σ e.x = σ e.y
  · simp [exchange_eq,hd]
  simp [exchange_eq,hd,ite_mul,corr]

theorem field_eq (σ : Spin n) :
    (e.field (code σ):ℝ) = (e.z:ℝ) * (1-2*((if σ e.x then 1 else 0) +
      (if σ e.y then 1 else 0) - 2*(if σ e.x ∧ σ e.y then 1 else 0))) := by
  simp only [field,flag,bit]
  cases σ e.x <;> cases σ e.y <;> simp <;> ring

theorem onsite {m : Table (Fin n)} (hm : m ∈ ensembles (Fin n)) :
    expect m (diagonal fun σ => (e.field (code σ):ℝ)) =
    (e.z:ℝ) * (1-2*(pair m e.x e.x + pair m e.y e.y - 2*joint m e.x e.y)) := by
  have h : Rep m := ensemble_family hm
  rw [expect_diag]
  simp only [field_eq,mean_mul,mean_sub,mean_add,mean_const hm,mean_num h,mean_joint h]

end Link

end Sector
end FrustratedXXZ
