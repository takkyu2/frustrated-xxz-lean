module

public import J1J2.Schmidt
public import J1J2.Physical
public import XXZ.BoardGate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t s K g : ℝ} {ψ φ : Wave (Site L)}
  {z : ℂ} {q : Site L → ℂ} {ω : State}

/-- Finite-torus bond energy parameterized by independent axial and diagonal transverse signs t and s. -/
def exchangeCost (t s K g : ℝ) (ψ : Wave (Site L)) :=
  Mirror.total (bare t K) ψ + g * diagonals (bare s K ψ) false

def torusEnergy (t K g : ℝ) (ψ : Wave (Site L)) := exchangeCost (-t) (-t) K g ψ

def TorusGround (t K g : ℝ) (ψ : Wave (Site L)) :=
  mass ψ = 1 ∧ ∀ φ : Wave (Site L), mass φ = 1 → torusEnergy t K g ψ ≤ torusEnergy t K g φ

theorem exchange_eq (t s K g : ℝ) (ψ : Wave (Site L)) :
    exchangeCost t s K g ψ =
      (∑ a, ∑ x, bare t K ψ x (x + project L (step a))) +
      g * ∑ a, ∑ x, bare s K ψ x (x + project L (diagStep a)) := by
  rw [sum_diagonals]
  rfl

theorem mass_phase {X : Type} [Fintype X] (ψ : Wave X) {q : X → ℂ}
    (hq : ∀ i, ‖q i‖ = 1) : mass (phased q ψ) = mass ψ := by
  simp only [mass,phased,norm_mul,wavePhase_norm q hq,one_mul]

theorem rotated_bare (h : mass ψ = 1) (hq : ∀ i, ‖q i‖ = 1) (t K : ℝ)
    {x y : Site L} {e : ℝ} (he : conj (q x)*q y = (e:ℂ)) :
    bare t K (phased q ψ) x y = bare (e*t) K ψ x y := by
  have hi (x) : conj (q x) * q x = 1 := (mul_comm _ _).trans (unit_mul_conj (hq x))
  have hp (x) : pair (rotate q (pureMoments ψ)) x x = pair (pureMoments ψ) x x := by
    simp [pair,rotate,wordPhase,hi]
  have hj : joint (rotate q (pureMoments ψ)) x y = joint (pureMoments ψ) x y := by
    simp [joint,rotate,wordPhase,hi]
  have hc : pair (rotate q (pureMoments ψ)) x y = e * pair (pureMoments ψ) x y := by
    simp [pair,rotate,wordPhase,he]
  simp only [bare,pair_eq ((mass_phase ψ hq).trans h),pair_eq h,← pair_pure,
    ← phase_moments q hq,hc,hj,hp]
  ring

theorem exchange_phase (hm : mass ψ = 1) (hq : ∀ i, ‖q i‖ = 1) {e : ℝ}
    (ha : ∀ i a, conj (q i) * q (i+project L (step a)) = (e:ℂ))
    (hd : ∀ i a, conj (q i) * q (i+project L (diagStep a)) = 1)
    (t s K g : ℝ) :
    exchangeCost t s K g (phased q ψ) = exchangeCost (e*t) s K g ψ := by
  have hi i a : conj (q i) * q (i+project L (diagStep a)) = ((1:ℝ):ℂ) := by
    rw [hd,Complex.ofReal_one]
  simp only [exchange_eq,rotated_bare hm hq t K (ha _ _),rotated_bare hm hq s K (hi _ _),one_mul]

open Pulse.Axis

def checkerPhase (L : ℕ) (i : Site L) := (color L i : ℂ)

theorem checker_norm (i : Site L) : ‖checkerPhase L i‖ = 1 := by
  simp [checkerPhase,color,stagger_abs]

theorem exchange_checker (hm : mass ψ = 1) (h : Even (L+3)) (t s K g : ℝ) :
    exchangeCost t s K g (phased (checkerPhase L) ψ) = exchangeCost (-t) s K g ψ := by
  have he (i : Site L) (x : Cell) :
      conj (checkerPhase L i) * checkerPhase L (i+project L x) = (stagger x:ℂ) := by
    simp only [checkerPhase,Complex.conj_ofReal,color_project h,← Complex.ofReal_mul,
      ← mul_assoc,color_unit,one_mul]
  simpa only [neg_one_mul] using exchange_phase hm checker_norm (e := -1)
    (fun i a => by rw [he,stagger_step]) (fun i a => by rw [he,stagger_diagStep,Complex.ofReal_one])
    t s K g

theorem TorusGround.gauged (hw : TorusGround t K g ψ) (h : Even (L+3)) :
    BoxGround t K g (phased (checkerPhase L) ψ) := by
  refine ⟨(mass_phase ψ checker_norm).trans hw.1,fun φ hφ => ?_⟩
  change exchangeCost t (-t) K g _ ≤ exchangeCost t (-t) K g _
  rw [exchange_checker hw.1 h]
  have hc := hw.2 _ ((mass_phase φ checker_norm).trans hφ)
  rwa [torusEnergy,torusEnergy,exchange_checker hφ h,neg_neg] at hc

theorem BoxGround.physical (hw : BoxGround t K g ψ) (h : Even (L+3)) :
    TorusGround t K g (phased (checkerPhase L) ψ) := by
  refine ⟨(mass_phase ψ checker_norm).trans hw.1,fun φ hφ => ?_⟩
  rw [torusEnergy,exchange_checker hw.1 h,neg_neg,torusEnergy]
  have hc := hw.2 _ ((mass_phase φ checker_norm).trans hφ)
  change exchangeCost t (-t) K g ψ ≤ exchangeCost t (-t) K g _ at hc
  rwa [exchange_checker hφ h] at hc

theorem TorusGround.unique (hw : TorusGround t K g ψ) (hv : TorusGround t K g φ)
    (he : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ := by
  obtain ⟨c,hc,h⟩ := (hw.gauged he).unique (hv.gauged he) he ht hk hg hu
  refine ⟨c,hc,?_⟩
  funext σ
  have hn : wavePhase (checkerPhase L) σ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [wavePhase_norm _ checker_norm]; norm_num)
  apply mul_left_cancel₀ hn
  have hh := congrFun h σ
  simp only [phased,Pi.smul_apply,smul_eq_mul] at hh ⊢
  rw [hh,mul_left_comm]

end FrustratedXXZ
