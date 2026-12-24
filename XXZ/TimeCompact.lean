module

public import XXZ.TimeClosed

/-!
# Compactness and stability of the entire positive-time orbit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

variable {ι : Type} {l : Filter ι} {C : ι → Weights} {T : ι → ℝ → State}

theorem subnet (p : Ultrafilter ι) (ht : ∀ᶠ i in p, Solution (C i) (T i))
    (hc : ∀ᶠ i in p, Within D (C i)) (hd : 0 < D) (he : Tendsto C p (𝓝 c)) :
    ∃ F, Solution c F ∧ ∀ s, 0 ≤ s → Tendsto (fun i => T i s) p (𝓝 (F s)) := by
  have he' (s : ℝ) : ∃ m, 0 ≤ s → Tendsto (fun i => T i s) p (𝓝 m) := by
    by_cases hs : 0 ≤ s
    · have hb : unitTables Cell ∈ p.map (fun i => T i s) := by
        change ∀ᶠ i in p, T i s ∈ unitTables Cell
        filter_upwards [ht] with i hi w _
        simpa using hi.small w s hs
      obtain ⟨m,_,hm⟩ := (table_compact Cell).ultrafilter_le_nhds' _ hb
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h => False.elim (hs h)⟩
  choose F hF using he'
  exact ⟨F,closed ht hc hd he hF,hF⟩

theorem extend [l.NeBot] (ht : ∀ᶠ i in l, Solution (C i) (T i))
    (hc : ∀ᶠ i in l, Within D (C i)) (hd : 0 < D) (hl : Within D c)
    (he : Tendsto C l (𝓝 c)) (hi : Tendsto (fun i => T i 0) l (𝓝 ω)) :
    ∃ F, Solution c F ∧ F 0 = ω ∧ ∀ s, 0 ≤ s → Tendsto (fun i => T i s) l (𝓝 (F s)) := by
  have hh (p : Ultrafilter ι) (hp : (p : Filter ι) ≤ l) :
      ∃ F, Solution c F ∧ F 0 = ω ∧ ∀ s, 0 ≤ s → Tendsto (fun i => T i s) p (𝓝 (F s)) := by
    obtain ⟨F,hF,hf⟩ := subnet p (ht.filter_mono hp) (hc.filter_mono hp) hd (he.mono_left hp)
    exact ⟨F,hF,tendsto_nhds_unique (hf _ le_rfl) (hi.mono_left hp),hf⟩
  obtain ⟨F,hF,hf,_⟩ := hh (Ultrafilter.of l) (Ultrafilter.of_le _)
  refine ⟨F,hF,hf,fun s hs => (tendsto_iff_ultrafilter ..).mpr ?_⟩
  intro p hp
  obtain ⟨G,hG,hg,ht'⟩ := hh p hp
  rw [unique hF hG hl hd (hf.trans hg.symm) hs]
  exact ht' s hs

end Time

end XY.Square
