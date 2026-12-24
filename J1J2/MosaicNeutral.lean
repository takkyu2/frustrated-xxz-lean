module

public import J1J2.MosaicSeries
public import J1J2.Twirl

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


/-- Project onto equal particle number in every finite marginal. -/
def neutral {X : Type} (v : Table X) (w : Word X) := if diff w = 0 then v w else 0

def sliced (ψ : ι → Wave X)
    (b : ι × Set.range (countBits (X:=X))) := sector b.2.val (ψ b.1)

theorem sliced_eq (ψ : ι → Wave X) (σ τ : Config X) (he : countBits σ = countBits τ) :
    Diag.entry (family (sliced ψ)) σ τ = Diag.entry (family ψ) σ τ := by
  rw [Diag.entry_family,Diag.entry_family,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  let b : Set.range (countBits (X:=X)) := ⟨countBits σ,σ,rfl⟩
  rw [Fintype.sum_eq_single b]
  · simp [sliced,sector,b,he]
  intro a ha
  have hh : countBits σ ≠ a.val := fun h => ha (Subtype.ext h.symm)
  simp [sliced,sector,hh]

theorem sliced_family (ψ : ι → Wave X) : family (sliced ψ) = neutral (family ψ) := by
  funext w
  unfold neutral
  split
  next hw =>
    have h0 : Rep (family ψ) := by
      exact rep_family ψ
    have h1 : Rep (family (sliced ψ)) := rep_family _
    rw [← h0.word w,← h1.word w,moment,moment]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    by_cases hz : wordOp w σ τ = 0
    · simp [hz]
    exact congrArg _ (sliced_eq ψ σ τ (weight_neutral w hw σ τ hz))
  next hw =>
    simp only [family,Finset.sum_apply]
    exact sum_eq_zero fun i _ => (sector_count _ _).neutral w hw

theorem ensemble_neutral {v : Table X} (h : v ∈ ensembles X) :
    neutral v ∈ ensembles X := by
  obtain ⟨ψ,rfl⟩ := ensemble_family h
  rw [← sliced_family]
  apply family_normal
  rw [sliced_family]
  simp [neutral,diff,ensemble_empty h]

theorem ti_neutral (hw : TI ω) : TI (neutral ω) := by
  constructor
  · intro X inst f
    have he : (fun w => neutral ω (relabel f w)) = neutral (pull f ω) := by
      funext w
      rw [neutral,neutral,diff_relabel,pull_apply]
    rw [he]
    exact ensemble_neutral (hw.1 X f)
  intro x w
  rw [neutral,neutral,diff_relabel,hw.2]

theorem minimum_neutral (hw : Minimizer t K g ω) : Minimizer t K g (neutral ω) := by
  refine ⟨ti_neutral hw.1,fun v hv => ?_⟩
  have h0 : density t K g (neutral ω) = density t K g ω := by
    simp [density,bondMean,joint,pair,neutral,diff]
  rw [h0]
  exact hw.2 _ hv

theorem neutral_pair (ω : State) (x y : Cell) :
    pair (neutral ω) x y = pair ω x y := by simp [pair,neutral,diff]

theorem neutral_balanced (h : TI ω) : Balanced (neutral ω) := by
  intro x hx
  have ht := ti_neutral h
  have hh : transverseKernel (neutral ω) x = pair (neutral ω) 0 x / 2 := by
    rw [xx_off ht.1 hx]
    simp [XY.corr,pair,neutral,diff]
  refine ⟨hh,?_⟩
  have he : transverseKernel (neutral ω) x + yPair (neutral ω) x = pair (neutral ω) 0 x :=
    xy_off ht hx
  linarith only [hh,he]

theorem physical (h : Ground t K g ω) :
    ∃ ξ, Minimizer t K g ξ ∧ Balanced ξ ∧ XY.Symmetric ξ ∧ 2*bx ξ = bX ω+bY ω := by
  obtain ⟨u,hu,hb,he⟩ := twirl_physical h
  have hn := neutral_balanced hu.1
  have hx : transverseKernel (neutral u) = transverseKernel u := by
    funext x
    by_cases hz : 0 = x
    · subst x
      rw [xx_zero (ti_neutral hu.1),xx_zero hu.1]
    rw [(hn x hz).1,(hb x hz).1,neutral_pair]
  refine ⟨_,minimum_neutral hu,hn,fun w hw => ite_eq_right hw,?_⟩
  simpa only [bx,atom,Instrument.kernel,Bool.false_eq_true,ite_false,hx] using he

theorem charge_count (σ : Spin n) : countBits σ = (Fold.charge σ:ℤ) := by
  rw [countBits,Fold.charge,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases σ i <;> rfl

theorem entry_zero (h : XY.Symmetric ω) (e : Fin n ↪ Cell)
    (hn : Fold.charge σ ≠ Fold.charge τ) :
    Diag.entry (pull e ω) σ τ = 0 := by
  rw [Diag.entry,pull_apply]
  apply h
  change diff (relabel e (matrixWord σ τ)) ≠ 0
  rw [diff_relabel,diff_matrixWord,charge_count,charge_count,sub_ne_zero]
  exact_mod_cast hn

end Mosaic
end FrustratedXXZ
