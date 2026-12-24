module

public import XXZ.BathPhysical
public import XXZ.Localized

/-!
# Reading the physical layer as the sum over its exterior occupations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

theorem probe_ext {Y : Type} [Fintype Y] (f : X ↪ Y) (A : Probe) (i : X) :
    extendOp f (A.atSite i) = A.atSite (f i) := by
  cases A <;> simp only [Probe.atSite,pauliX,skewY,extend_sub,extend_add,extend_smul,extend_one,
    Instrument.extend_ladder,hop,extend_mul]

theorem obs_slice {Y : Type} [Fintype Y] (f : X ↪ Y) (A D : Probe) (φ : Wave Y) (i j : X) :
    obs φ A D (f i) (f j) = ∑ τ, obs (slice f φ τ) A D i j := by
  rw [obs,← probe_ext f,← probe_ext f,← extend_mul,extend_ev,Complex.re_sum]
  rfl

def root (L : ℕ) : Site L ↪ Node L := ⟨site,fun _ _ e => congrArg Prod.fst e⟩

def raw (B : Frame) (v : Wave (Site L)) :=
  ∑ b : Bool, ∑ x : Site L, base B v x (x + project L (step b))

theorem value_raw {Y : Type} [Fintype Y] (g : Site L ↪ Y) (B : Frame) (φ : Wave Y) :
    (∑ b : Bool, ∑ x : Site L, base B φ (g x) (g (x + project L (step b)))) = ∑ τ, raw B (slice g φ τ) := by
  have he (x y : Site L) : base B φ (g x) (g y) =
      ∑ τ, base B (slice g φ τ) x y := by
    simp only [base,obs_slice g,sum_add_distrib,← mul_sum]
  simp only [he,raw]
  rw [sum_comm (f := fun τ b => ∑ x : Site L, base B (slice g φ τ) x (x + project L (step b)))]
  exact sum_congr rfl fun b _ => sum_comm

theorem raw_limit (B : Frame) (c : ℝ)
    (hh : ∀ ψ : Wave (Site L), mass ψ = 1 → raw B ψ ≤ c)
    (ψ : Wave (Site L)) : raw B ψ ≤ mass ψ * c := by
  obtain ⟨φ,hφ,he⟩ := pure_normalize ψ
  have hv (A : Op (Site L)) : (ev ψ A).re = mass ψ * (ev φ A).re := by
    rw [← moment_pure,he,← moment_pure,← Complex.re_ofReal_mul]
    simp only [moment,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
    simp only [mul_left_comm (mass ψ : ℂ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh _ hφ) (mass_nonneg ψ))
  simp only [raw,base,obs,hv,Finset.mul_sum,mul_add]
  exact le_of_eq (sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring)

theorem raw_slice {Y : Type} [Fintype Y] (g : Site L ↪ Y)
    (B : Frame) (c : ℝ) (hh : ∀ ψ : Wave (Site L), mass ψ = 1 → raw B ψ ≤ c)
    (φ : Wave Y) (hφ : mass φ = 1) :
    (∑ b : Bool, ∑ x : Site L, base B φ (g x) (g (x + project L (step b)))) ≤ c := by
  rw [value_raw]
  apply le_trans (sum_le_sum (fun τ _ => raw_limit B c hh (slice g φ τ)))
  rw [← sum_mul,mass_slice,hφ,one_mul]

theorem readout (h : Even (L+3)) (B : Frame) (c : ℝ)
    (hh : ∀ ψ : Wave (Site L), mass ψ = 1 → raw B ψ ≤ c)
    (φ : Wave (Node L)) (hφ : mass φ = 1) : value B true φ ≤ c := by
  obtain ⟨ξ,hξ,hv⟩ := physical h B hφ
  exact hv.trans (raw_slice (root L) B c hh ξ hξ)

end XY.Square.Bath
