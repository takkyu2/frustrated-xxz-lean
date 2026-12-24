module

public import XXZ.PeriodCell

/-!
# Coset-resolved second moments from full-period ergodicity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace CellOrder

open Finset

variable {L : ℕ} {t K μ : ℝ} {ω η ξ : State} {x y : Cell} {u v w : Word Cell}


theorem block_sample (L N : ℕ) (f : Site L → Cell → ℂ) :
    sample N (fun x => block L (fun i => f i x)) = block L (fun i => sample N (f i)) := by
  unfold block
  simp only [Complex.real_smul]
  generalize (univ : Finset (Site L)) = s
  induction s using Finset.induction_on with
  | empty => simp [sample_const]
  | insert i s hi ih => simp only [sum_insert hi,sample_add,sample_mul,ih]

theorem word_shift (L : ℕ) (u : Word Cell) (x y : Cell) :
    (stride L).word x (plane.word y u) = plane.word y ((stride L).word x u) := by
  change plane.word ((L+3) • x) (plane.word y u) = plane.word y (plane.word ((L+3) • x) u)
  rw [plane.comp,plane.comp,add_comm]

theorem Pure.mixed (h : Pure t K μ L ω) (u v : Word Cell) :
    Tendsto (fun N => sample N (fun x => cellMean L ω (u ++ (stride L).word x v)))
      atTop (𝓝 (block L fun i => atPos ω u (liftSite L i) * atPos ω v (liftSite L i))) := by
  let f := fun i x => ω (plane.word (liftSite L i) u ++ (stride L).word x (plane.word (liftSite L i) v))
  have hh (x) : cellMean L ω (u ++ (stride L).word x v) = block L (fun i => f i x) := by
    rw [mean_word]
    apply congrArg (block L)
    funext i
    unfold f
    rw [word_shift]
    exact congrArg ω (relabel_append ..)
  simp_rw [hh,block_sample]
  exact tendsto_finsetSum _ fun i _ => (h.ergodic.cluster (plane.word (liftSite L i) u)
    (plane.word (liftSite L i) v)).const_smul _

def values (ω : State) (w : Word Cell) (x : Cell) (i : Site L) :=
  atPos ω w (liftSite L i + x)

def second (L : ℕ) (ω : State) (w : Word Cell) (x y : Cell) :=
  block L fun i => conj (values ω w x i) * values ω w y i

theorem Pure.second_limit (h : Pure t K μ L ω) (w : Word Cell) (x y : Cell) :
    Tendsto (fun N => sample N (fun z => cellMean L ω
      (adjW (plane.word x w) ++ (stride L).word z (plane.word y w))))
      atTop (𝓝 (second L ω w x y)) := by
  have hu := h.mixed (adjW (plane.word x w)) (plane.word y w)
  have he (a b : Cell) : atPos ω (adjW (plane.word b w)) a = conj (atPos ω w (a+b)) := by
    rw [atPos,Shifts.word,relabel_adjW,h.min.1.1.valid.conj,← Shifts.word,plane.comp]
    rfl
  simp only [he] at hu
  simp only [atPos,plane.comp] at hu
  exact hu

theorem Pure.asymptotic (h : Pure t K μ L ω) (w : Word Cell) {c : ℂ}
    (hc : Tendsto (fun z => cellMean L ω (adjW w ++ plane.word z w)) cofinite (𝓝 c))
    (x y : Cell) : second L ω w x y = c := by
  let f (z : Cell) := -x + ((L+3) • z + y)
  have hf : Function.Injective f := by
    intro a b he
    exact (stride L).free y (add_left_cancel he)
  have he (z : Cell) :
      cellMean L ω (adjW w ++ plane.word (f z) w) =
        cellMean L ω (adjW (plane.word x w) ++ (stride L).word z (plane.word y w)) := by
    rw [← show cellMean L ω (plane.word x (adjW w ++ plane.word (f z) w)) =
        cellMean L ω (adjW w ++ plane.word (f z) w) from h.min.2.1.2 _ _]
    change cellMean L ω (relabel _ _) = cellMean L ω (_ ++ plane.word ((L+3) • z) _)
    rw [relabel_append,relabel_adjW,← Shifts.word,← Shifts.word,plane.comp,plane.comp]
    simp [f]
  have hu := sample_converges (hc.comp hf.tendsto_cofinite)
  simp only [Function.comp_def,he] at hu
  exact tendsto_nhds_unique (h.second_limit w x y) hu

end CellOrder

end XY.Square
