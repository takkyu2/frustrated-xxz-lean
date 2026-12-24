module

public import XXZ.Tracks

/-!
# Identifying the energy and the transverse source in translation averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open XY.Square.Dynamic Switch Expansion

variable {t K μ a b c : ℝ} {v : Trial Run} {w : Observer} {ω : State}

def ordinate (ω : State) := (Complex.I * (ω [(0,false)] - ω [(0,true)])).re

theorem Tracks.base_eval (h : Tracks w ω) (hv : ∀ u, ω (adjW u) = conj (ω u)) (a b c : ℝ) :
    w (base a b c) = -densityEnergy a b c ω := by
  rw [base_eq,total_eq,map_neg,map_sum]
  unfold Tracks at h
  simp_rw [h]
  have he (i : Bool) :
      ω [(step i,true),(0,false)] = conj (ω [(0,true),(step i,false)]) :=
    hv [(0,true),(step i,false)]
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique,
    Expansion.field,Expansion.shape,he,densityEnergy,rho,corr,pairs,joint,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.zero_re,
    neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.conj_re]
  ring

theorem Tracks.source (h : Tracks w ω) : w spins = ordinate ω := by
  rw [spins_eq,smul_sub,map_sub,h,h,ordinate,mul_sub,Complex.sub_re]

theorem Tracks.target (h : Tracks w ω) (hv : TI ω) (a b c x : ℝ) :
    w (target a b c x) = x * ordinate ω - densityEnergy a b c ω := by
  rw [Pulse.target,map_add,h.base_eval hv.1.valid.conj,map_smul,smul_eq_mul,h.source]
  ring

def Trial.observeAt (v : Trial Run) (i : Run) : Observer where
  toFun A := v.read A i
  map_add' A B := read_add v A B i
  map_smul' r A := read_scale v r A i

theorem read_base (v : Trial Run) (i : Run) (t K μ : ℝ) :
    v.read (base t K μ) i = -densityEnergy t K μ (v.sample i) := by
  have he : Tracks (v.observeAt i) (v.sample i) := read_flat v i
  apply he.base_eval
  intro u
  have hr : Rep (central (v.m i)) := ensemble_family (central_mem (v.unit i))
  rw [Trial.sample,meanRead_eq (v.unit i),view,view,relabel_adjW,hr.conj]

theorem crest_base (t K μ : ℝ) (L : ℕ) :
    crest (base t K μ L) / volume L = boxPressure t K μ L := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K μ L
  have hh (φ : Wave (Site L)) : val φ (base t K μ L) = -energy t K μ L φ := by
    rw [base,Pi.neg_apply,← neg_one_smul ℝ (hamiltonian t K μ L),val_scale,neg_one_mul]
    rfl
  rw [hψ.pressure]
  congr 1
  refine le_antisymm (crest_le (Cap.unit ?_)) (le_crest ⟨ψ,hψ.1,(hh ψ).symm.le⟩)
  intro φ hφ
  rw [hh]
  exact neg_le_neg (hψ.2 φ hφ)

theorem loss_base (v : Trial Run) (i : Run) (t K μ : ℝ) :
    v.loss (base t K μ) i = densityEnergy t K μ (v.sample i) + boxPressure t K μ (v.L i) := by
  rw [Trial.loss,crest_base,read_base]
  ring

end XY.Square.Pulse
