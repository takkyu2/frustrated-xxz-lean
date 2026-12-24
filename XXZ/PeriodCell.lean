module

public import XXZ.FarWords
public import XXZ.PhaseLaw

/-!
# Translation by a full period and minimization of the cell energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace CellOrder

open Finset

variable {L : ℕ} {t K μ : ℝ} {ω η ξ : State} {x y : Cell} {u v w : Word Cell}

def stride (L : ℕ) : Shifts Cell where
  τ x i := (L+3) • x + i
  zero := by simp
  add := by intros; rw [smul_add,add_assoc]
  free := by
    intro i x y h
    have he := add_right_cancel h
    exact smul_right_injective _ (by omega : L+3 ≠ 0) he

theorem lifted (i : Site L) : project L (liftSite L i) = i := by
  simp [project,liftSite]

theorem same (h : project L x = project L y) : ∃ z : Cell, x = (L+3) • z + y := by
  have he (a b : ℤ) (ha : (a : Coord L) = (b : Coord L)) :
      ∃ r : ℤ, a = (L+3 : ℕ) • r + b := by
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (L+3)).mp
      (by rw [Int.cast_sub,ha,sub_self])
    exact ⟨r,by rw [nsmul_eq_mul,← hr,sub_add_cancel]⟩
  obtain ⟨a,ha⟩ := he x.1 y.1 (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := he x.2 y.2 (congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext ha hb⟩

def atPos (ω : State) (w : Word Cell) (x : Cell) := ω (plane.word x w)

theorem period (hw : Repeats L ω) (w : Word Cell) (h : project L x = project L y) :
    atPos ω w x = atPos ω w y := by
  obtain ⟨z,rfl⟩ := same h
  rw [atPos,← plane.comp]
  exact hw.2 z _

theorem mean_word (L : ℕ) (ω : State) (w : Word Cell) :
    cellMean L ω w = block L (fun i => atPos ω w (liftSite L i)) := rfl

theorem mean_ti (hw : Repeats L ω) : TI (cellMean L ω) := by
  constructor
  · have he : cellMean L ω = block L (fun i => slide plane ω (liftSite L i)) := by
      funext w
      simp only [mean_word,block,Finset.sum_apply,Pi.smul_apply]
      rfl
    rw [he]
    exact block_mem valid_convex L _ (fun i => hw.1.valid.restrict ⟨_,plane.inj _⟩)
  intro x w
  change cellMean L ω (plane.word x w) = _
  rw [mean_word,mean_word,block,block]
  apply Fintype.sum_equiv (Equiv.addRight (project L x))
  intro i
  apply congrArg ((volume L)⁻¹ • · : ℂ → ℂ)
  unfold atPos
  rw [plane.comp]
  exact period hw _ (by rw [project_add,lifted,lifted]; rfl)

theorem mean_of_ti (h : TI ω) (L : ℕ) : cellMean L ω = ω := by
  funext w
  simp only [mean_word,atPos,show ∀ x, ω (plane.word x w) = ω w from fun x => h.2 x w,block_const]

theorem periodic_of_min (h : Minimizes t K μ ω) (L : ℕ) : PeriodicMin t K μ L ω :=
  ⟨⟨h.1.1,fun _ => h.1.2 _⟩,by rw [mean_of_ti h.1]; exact h⟩

theorem continuous_mean (L : ℕ) : Continuous (cellMean L) := by
  unfold cellMean
  fun_prop

theorem mean_mid (L : ℕ) (h : Mid ω η ξ) : Mid (cellMean L ω) (cellMean L η) (cellMean L ξ) := by
  intro w
  simp only [cellMean,h _,Complex.real_smul,mul_div_assoc',mul_add,
    sum_add_distrib,← sum_div]

theorem compact_min (t K μ : ℝ) (L : ℕ) : IsCompact {ω | PeriodicMin t K μ L ω} :=
  (stationary_compact (stride L)).inter_right
    ((min_compact t K μ).isClosed.preimage (continuous_mean L))

def Pure (t K μ : ℝ) (L : ℕ) (ω : State) :=
  Upper.Corner {η | PeriodicMin t K μ L η} ω

theorem Pure.min (h : Pure t K μ L ω) : PeriodicMin t K μ L ω := h.1

theorem Pure.ergodic (h : Pure t K μ L ω) : ErgodicTable (stride L) ω := by
  refine ⟨h.min.1,?_⟩
  intro η ξ hη hξ hm
  obtain ⟨hu,hv⟩ := h.min.2.split (mean_ti hη) (mean_ti hξ) (mean_mid L hm)
  exact h.2 η ⟨hη,hu⟩ ξ ⟨hξ,hv⟩ hm

end CellOrder

end XY.Square
