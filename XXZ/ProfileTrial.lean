module

public import XXZ.PoolVariance

/-!
# A preparation detecting any stationary gradient in an aligned extreme state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion
variable {L : ℕ} {t K μ D : ℝ} {b : Bool} {ω η ξ : State}
  {m : (L : ℕ) → Table (Site L)} {f : ℕ → ℕ}

variable {x : Cell} {v : ℝ}

theorem component {P : ∀ L, Pool L} (hw : Extremal t K μ ω)
    (hm : Tendsto (fun L => image (P L).mix) atTop (𝓝 ω))
    (hd : 0 < D) (hc : ∀ L, D ≤ ∑ i, (P L).p i * contrastSize b ((P L).m i)) :
    ∃ m : ∀ L, Table (Site L), (∀ L, m L ∈ ensembles (Site L) ∧ D/2 ≤ contrastSize b (m L)) ∧
      Tendsto (fun L => image (m L)) atTop (𝓝 ω) := by
  apply pool_choice (F := fun L m => m ∈ ensembles (Site L) ∧ D/2 ≤ contrastSize b m)
  · intro L
    obtain ⟨i,hi,_⟩ := Pool.find (ω := ω) hd (hc L) ∅ zero_lt_one
      (by simpa [scatter] using (show 0 < D/4 by positivity))
    exact ⟨_,(P L).mem i,hi⟩
  intro s ε he
  filter_upwards [(pool_concentrates hw hm s).eventually
    (gt_mem_nhds (show 0 < D*ε^2/4 by positivity))] with L hL
  obtain ⟨i,hi,h⟩ := Pool.find hd (hc L) s he hL
  exact ⟨_,⟨(P L).mem i,hi⟩,h⟩

def Detects (ω : State) (b : Bool) :=
  ∃ D : ℝ, 0 < D ∧ ∃ m : ∀ L, Table (Site L), (∀ L, m L ∈ ensembles (Site L) ∧
    D ≤ contrastSize b (m L)) ∧ Tendsto (fun L => image (m L)) atTop (𝓝 ω)

theorem AlignedState.detects (hw : AlignedState t K μ η) (ht : 0 < t)
    (hp : 0 < (amplitude η).re) (he : Extremal t K μ η)
    (hb : 0 < residue t K μ (Pulse.jump x (x+step b)) η) : Detects η b := by
  obtain ⟨D,hd,h⟩ := hw.records ht hp hb
  choose m hm using h
  obtain ⟨P,hP,hc⟩ := record_pools (m := m) ht hw hp hm
  exact ⟨_,half_pos hd,component he hP hd hc⟩

theorem image_rotate (m : Table (Site L)) (z : ℂ) :
    image (XY.rotate (fun _ => z) m) = phase z (image m) := by
  funext w
  simp only [phase,XY.rotate,image_word,block,phase_relabel,Function.comp_def,
    Complex.real_smul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem Detects.phase (h : Detects ω b) {z : ℂ} (hz : ‖z‖ = 1) :
    Detects (XY.phase z ω) b := by
  obtain ⟨D,hd,m,hm,h⟩ := h
  refine ⟨D,hd,fun L => XY.rotate (fun _ => z) (m L),fun L =>
    ⟨ensemble_rotate (fun _ => hz) (hm L).1,?_⟩,?_⟩
  · have he : conj z * z = 1 := (mul_comm _ _).trans (unit_mul_conj hz)
    simpa [contrastSize,gradient,XY.pair,XY.rotate,wordPhase,he] using (hm L).2
  simp only [image_rotate]
  exact tendsto_pi_nhds.mpr fun w => (tendsto_pi_nhds.mp h w).const_mul _

def edgeSign (y : ℝ) := if y < 0 then (-1:ℝ) else 1

theorem profile (b : Bool) (hv : 0 < v) (m : ∀ L, Table (Site L))
    (hm : ∀ L, m L ∈ ensembles (Site L)) :
    ∃ f, Port.Small f v ∧ Port.Balanced f ∧ ∀ L,
      Pulse.mean (m L) (Port.Potential f L) / volume L = v/2*contrastSize b (m L) := by
  let a (L i) := v/2 * edgeSign (gradient (m L) b i)
  let π L := Equiv.addRight (project L (step b))
  have hd L := divergence (π L) (a L) (fun i => XY.pair (m L) i i)
  refine ⟨fun L i => a L i - a L ((π L).symm i),?_,fun L => (hd L).1,?_⟩
  · intro L i
    have he (i) : |a L i| = v/2 := by
      simp only [a,abs_mul,abs_of_pos (half_pos hv),edgeSign]
      split <;> simp
    exact (abs_sub ..).trans (by rw [he,he,add_halves])
  intro L
  rw [Port.mean_potential (hm L),(hd L).2.1,contrastSize,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  change a L i * gradient (m L) b i = _
  unfold a
  rw [mul_assoc]
  unfold edgeSign
  split
  · rename_i hi; rw [abs_of_neg hi,neg_one_mul]
  rename_i hi
  rw [abs_of_nonneg (le_of_not_gt hi),one_mul]

end XY.Square.Selection
