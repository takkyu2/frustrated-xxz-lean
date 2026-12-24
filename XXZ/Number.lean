module

public import XXZ.Axes

/-!
# Particle–hole pairing and the obstruction on odd tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X : Type} [Fintype X] {L : ℕ} {ψ : Wave (Site L)} {m : ℤ} {t K μ : ℝ}

def totalN (L : ℕ) (m : Word (Site L) → ℂ) := ∑ x, pair m x x

theorem count_eq (m : ℤ) (φ : Wave X) (hn : HasCount m φ) :
    (∑ x, pair (pureMoments φ) x x) = (m : ℝ) * mass φ := by
  simp only [number_pair,mass]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hz : φ σ = 0
  · simp [hz]
  rw [← hn σ hz,countBits,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by cases σ x <;> simp [deltaBit]

theorem total_chemical (t K μ ν : ℝ) (L : ℕ) (p : Word (Site L) → ℂ) :
    total t K ν L p = total t K μ L p + (μ-ν)*totalN L p := by
  simp only [total,XY.total,totalN,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem energy_chemical (t K μ ν : ℝ) (hn : HasCount m ψ) (hu : mass ψ = 1) :
    energy t K ν L ψ = energy t K μ L ψ + (μ-ν)*(m:ℝ) := by
  rw [← total_pure,total_chemical t K μ ν,total_pure,totalN,count_eq _ _ hn,hu,mul_one]

theorem pairs_complement {p : Word (Site L) → ℂ} (hp : p ∈ ensembles (Site L)) :
    countPairs L (holes p) = 2 * volume L - 4 * totalN L p + countPairs L p := by
  have hs (a : Bool) : ∑ x, pair p (x + project L (step a)) (x + project L (step a)) =
      totalN L p := Equiv.sum_comp (Equiv.addRight _) (fun x => pair p x x)
  unfold countPairs
  rw [Finset.sum_comm,Finset.sum_comm (f := fun x a => joint p x (x + project L (step a)))]
  have hb (a : Bool) : (∑ x, joint (holes p) x (x + project L (step a))) =
      volume L - 2 * totalN L p + ∑ x, joint p x (x + project L (step a)) := by
    simp only [joint_holes hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hs]
    unfold volume totalN
    ring
  simp only [hb,Fintype.sum_bool]
  ring

theorem total_complement (t K μ : ℝ) {p : Word (Site L) → ℂ} (hp : p ∈ ensembles (Site L)) :
    total t K (4*K-μ) L (holes p) = total t K μ L p + volume L * (μ-2*K) := by
  simp only [total,XY.total,pairs_complement hp,holes_number hp,
    holes_pair hp (neighbor_ne L _ _),Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,volume,totalN]
  ring

theorem energy_complement (t K μ : ℝ) (hu : mass ψ = 1) :
    energy t K (4*K-μ) L (holeWave ψ) = energy t K μ L ψ + volume L * (μ-2*K) := by
  rw [← total_pure, ← hole_moments, total_complement t K μ (pure_ensemble hu),total_pure]

theorem Ground.complement (h : Ground t K μ L ψ) :
    Ground t K (4*K-μ) L (holeWave ψ) := by
  refine ⟨(hole_mass _).trans h.1,?_⟩
  intro φ hf
  have hv := h.2 (holeWave φ) ((hole_mass _).trans hf)
  have he := energy_complement t K (4*K-μ) hf
  rw [sub_sub_cancel] at he
  rw [energy_complement _ _ _ h.1]
  linarith

theorem box_pressure_holes (t K μ : ℝ) (L : ℕ) :
    boxPressure t K (4*K-μ) L = boxPressure t K μ L - μ + 2*K := by
  obtain ⟨ψ,h⟩ := exists_ground t K μ L
  rw [h.complement.pressure,h.pressure,energy_complement _ _ _ h.1]
  have hv := volume_pos L
  field_simp
  ring

theorem Ground.sector_eigen (hg : Ground t K μ L ψ) (m : ℤ) :
    AtEnergy t K μ (energy t K μ L ψ) L (sector m ψ) := by
  funext σ
  have he := congrFun hg.eigen σ
  simp only [hamiltonian_add,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,
    Pi.smul_apply,hamiltonian_action,interaction,Matrix.sum_mulVec,Finset.sum_apply,
    densityBond,occupation_action] at he ⊢
  by_cases hn : countBits σ = m
  · simpa only [swapWeight,sector,count_perm,hn,ite_true] using he
  simp [swapWeight,sector,count_perm,hn]

theorem sector_ground (t K μ : ℝ) (L : ℕ) :
    ∃ v m, Ground t K μ L v ∧ HasCount m v := by
  obtain ⟨ψ,hg⟩ := exists_ground t K μ L
  obtain ⟨σ,hσ⟩ : ∃ σ, ψ σ ≠ 0 := by
    by_contra! hz
    have hu := hg.1
    simp [mass,hz] at hu
  let m := countBits σ
  have hv : sector m ψ σ ≠ 0 := by simpa [sector,m] using hσ
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos_at hv)
  have he : AtEnergy t K μ (energy t K μ L ψ) L (z • sector m ψ) := by
    rw [AtEnergy,Matrix.mulVec_smul,show _ *ᵥ sector m ψ = _ from hg.sector_eigen m,smul_comm]
  have hk := (hg.iff_eigen _).mpr he
  rw [hz,mul_one] at hk
  exact ⟨_,m,⟨hz,fun _ h => hk.trans_le (hg.2 _ h)⟩,(sector_count _ _).smul z⟩

theorem number_support (h : Ground t K μ L ψ) (hn : HasCount m ψ) (ν : ℝ) :
    boxPressure t K μ L + (ν-μ) * (m:ℝ) / volume L ≤ boxPressure t K ν L := by
  obtain ⟨φ,hφ⟩ := exists_ground t K ν L
  rw [h.pressure,hφ.pressure,← add_div,div_le_div_iff_of_pos_right (volume_pos L)]
  have he := hφ.2 _ h.1
  rw [energy_chemical t K μ ν hn h.1] at he
  linarith

theorem centered_pair (t K : ℝ) (L : ℕ) :
    ∃ (ψ : Wave (Site L)) (m : ℤ), Ground t K (2*K) L ψ ∧ HasCount m ψ ∧
      Ground t K (2*K) L (holeWave ψ) ∧ HasCount (Fintype.card (Site L) - m) (holeWave ψ) := by
  obtain ⟨ψ,m,hg,hn⟩ := sector_ground t K (2*K) L
  exact ⟨ψ,m,hg,hn,by simpa only [show 4*K-2*K=2*K by ring] using hg.complement,hn.hole⟩

theorem odd_separation (hL : Odd (L+3)) (m : ℤ) :
    m ≠ (Fintype.card (Site L) : ℤ) - m := by
  have ho : Odd (Fintype.card (Site L)) := by
    simpa [Site,Coord,Fintype.card_prod,ZMod.card] using hL.mul hL
  obtain ⟨k,hk⟩ := ho
  omega

theorem odd_pressure (t K h : ℝ) (hL : Odd (L+3)) :
    boxPressure t K (2*K) L + h/2 + |h| / (2 * volume L) ≤ boxPressure t K (2*K+h) L := by
  obtain ⟨ψ,m,hg,hn,hf,hc⟩ := centered_pair t K L
  have ha := number_support hg hn (2*K+h)
  have hb := number_support hf hc (2*K+h)
  rw [add_sub_cancel_left,Int.cast_sub,Int.cast_natCast] at hb
  rw [add_sub_cancel_left] at ha
  have hv := volume_pos L
  have hs : 2*m + 1 ≤ (Fintype.card (Site L) : ℤ) ∨
      (Fintype.card (Site L) : ℤ) + 1 ≤ 2*m := by
    have := odd_separation hL m
    omega
  have he : 2*(m:ℝ) + 1 ≤ volume L ∨ volume L + 1 ≤ 2*(m:ℝ) := by
    unfold volume
    exact_mod_cast hs
  change _ + h * (volume L - (m:ℝ)) / volume L ≤ _ at hb
  field_simp at ha hb ⊢
  rcases le_total 0 h with hp|hp
  · rw [abs_of_nonneg hp]
    rcases he with hu|hu <;> linarith [mul_le_mul_of_nonneg_left hu hp]
  · rw [abs_of_nonpos hp]
    rcases he with hu|hu <;> linarith [mul_le_mul_of_nonpos_left hu hp]

end XY.Square
