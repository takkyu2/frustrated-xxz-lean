module

public import XXZ.Scores
public import XXZ.Pushed

/-!
# Embedding a local word patch in each sufficiently large torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

open XY.Square.Dynamic Switch Instrument

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {f : X ↪ Cell} {u : Y ↪ X}
  {P Q : Op X}

def Copies (f : X ↪ Cell) (P : Op X) (A : Spot) :=
  ∀ (L : ℕ) (i : Site L) (g : X ↪ Site L), (∀ x, g x = shiftMap L i (f x)) →
    A L i = extendOp g P

namespace Copies

theorem one (f : X ↪ Cell) : Copies f 1 1 :=
  fun _ _ _ _ => (extend_one _).symm

theorem add (h : Copies f P A) (k : Copies f Q B) : Copies f (P+Q) (A+B) := by
  intro L i g hg
  rw [extend_add,← h L i g hg,← k L i g hg]
  rfl

theorem sub (h : Copies f P A) (k : Copies f Q B) : Copies f (P-Q) (A-B) := by
  intro L i g hg
  rw [extend_sub,← h L i g hg,← k L i g hg]
  rfl

theorem mul (h : Copies f P A) (k : Copies f Q B) : Copies f (P*Q) (A*B) := by
  intro L i g hg
  rw [extend_mul,← h L i g hg,← k L i g hg]
  rfl

theorem adj (h : Copies f P A) : Copies f Pᴴ (star A) := by
  intro L i g hg
  rw [extend_adj,← h L i g hg]
  rfl

theorem scale (h : Copies f P A) (z : ℂ) : Copies f (z • P) (z • A) := by
  intro L i g hg
  rw [extend_smul,← h L i g hg]
  rfl

theorem push {R : Op Y} {j : Y ↪ Cell} (h : Copies j R A) (he : ∀ y, f (u y) = j y) :
    Copies f (extendOp u R) A := by
  intro L i g hg
  rw [extend_comp]
  exact h L i (u.trans g) fun y => (hg _).trans (congrArg _ (he y))

theorem word (f : X ↪ Cell) (v : Word X) :
    Copies f (wordOp v) (atWord (relabel f v)) := by
  intro L i g hg
  rw [extend_word,atWord,atSite,relabel_comp]
  exact congrArg wordOp (congrArg (fun j => relabel j v) (funext hg).symm)

end Copies

theorem PatchOp.copies (h : PatchOp A) :
    ∃ s : Finset Cell, ∀ r : Finset Cell, s ⊆ r → ∃ P, Copies (inPatch r) P A := by
  induction h with
  | atom v =>
    refine ⟨sites v,fun r hr => ?_⟩
    obtain ⟨u,rfl⟩ := local_word hr
    exact ⟨_,Copies.word _ _⟩
  | plus _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s∪t,fun r hr => ?_⟩
    obtain ⟨P,hP⟩ := hs r (subset_trans subset_union_left hr)
    obtain ⟨Q,hQ⟩ := ht r (subset_trans subset_union_right hr)
    exact ⟨_,hP.add hQ⟩
  | scale _ z ha =>
    obtain ⟨s,hs⟩ := ha
    refine ⟨s,fun r hr => ?_⟩
    obtain ⟨_,hp⟩ := hs r hr
    exact ⟨_,hp.scale _⟩

theorem Copies.read (h : Copies f P A) (ha : PatchOp A) (hw : Minimizes t K μ ω) :
    measureAt t K μ ω A = readout ω f P := by
  obtain ⟨F,hF,hE⟩ := ha.read
  let v : Trial Run := ⟨Prod.snd,fun i => sampleBox ω i.2,fun i => sampleBox_mem hw.1.1 i.2⟩
  have hs (i : Run) : v.sample i = approx ω i.2 := by
    rw [Trial.sample,meanRead_eq (v.unit i),central_id (uniform ω i.2)]
    rfl
  have he (i) : F (approx ω i.2) = v.read (orbit A) i := by
    rw [← hs]
    exact (hE (v.observeAt i) (v.sample i) (read_flat v i)).symm
  have hu := approx_limit hw.1
  refine (hE _ _ (sensor_spec hw).2).trans ?_
  apply tendsto_nhds_unique_of_eventuallyEq (hF.continuousAt.tendsto.comp hu)
    ((readout_continuous f P).continuousAt.tendsto.comp hu)
  filter_upwards [project_eventually_injective f] with L hi
  have hh (z : Site L) : (moment (sampleBox ω L) (A L z)).re = readout (approx ω L) f P := by
    rw [h L z (tr (reduction L f hi) z) (fun _ => rfl)]
    exact Instrument.translate hw.1.1 f P hi z
  change F (approx ω L) = readout (approx ω L) f P
  rw [he (0,L)]
  change (moment (sampleBox ω L) (orbit A L)).re / volume L = _
  rw [orbit_eq,moment_sum,Complex.re_sum]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (volume_pos _).ne'

end XY.Square.Pulse
