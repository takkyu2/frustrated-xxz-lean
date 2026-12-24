module

public import J1J2.BoxThird
public import J1J2.Slopes

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace FiniteSweep

open Neel TorusWindow

variable {X : Type} [Fintype X] {L : ℕ} {ψ φ : Wave (Site L)}
    {t K g a b : ℝ} {U : Op (Site L)} {i j : Site L}

def level (L : ℕ) (g K : ℝ) := boxMin (1/2) K g L

theorem exists_ground (he : Even (L+3)) (g K : ℝ) :
    ∃ ψ : Wave (Site L), TorusGround (1/2) K g ψ := by
  obtain ⟨ψ,hψ⟩ := ground_exists (1/2) K g L
  exact ⟨_,hψ.physical he⟩

theorem minimum (hw : TorusGround (1/2) K g ψ) (hφ : mass φ = 1) :
    physical (1/2) K g (averaged L ψ) ≤ physical (1/2) K g (averaged L φ) := by
  rw [average_physical hw.1,average_physical hφ]
  exact div_le_div_of_nonneg_right (hw.2 _ hφ) (volume_pos L).le

theorem support (he : Even (L+3)) (hw : TorusGround (1/2) K g ψ) (x : ℝ) :
    level L g x ≤ level L g K + (x-K)*zRate g (averaged L ψ) := by
  obtain ⟨φ,hφ⟩ := exists_ground he g x
  rw [level,level,← hφ.average he,← hw.average he,← physical_affine]
  exact minimum hφ hw.1

theorem averaged_cont (L : ℕ) : Continuous (averaged L) := by
  apply continuous_pi
  intro w
  simp only [averaged_eq,pureMoments]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_ev _)

theorem level_rate (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) :
    zRate g (averaged L ψ) = level L g 1 / 3 := by
  rw [zRate,level,← hw.average he,average_physical hw.1,average_physical hw.1,
      third_total he hg hu hw]
  ring

theorem near {P : ℝ → Prop} (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (ho : IsOpen {s | P s}) (hp : P (level L g 1 / 3)) :
    ∀ᶠ x in 𝓝 (1:ℝ), ∀ ψ : Wave (Site L), TorusGround (1/2) x g ψ →
      P (zRate g (averaged L ψ)) := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨x,hx,hb⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop] at hb
  choose v hv hbad using hb
  obtain ⟨ψ,hψ,j,hj,hw⟩ := (unit_compact (Site L)).tendsto_subseq
    (x:=v) (fun i => (hv i).1)
  have hs := (averaged_cont L).continuousAt.tendsto.comp hw
  have ht : TorusGround (1/2) 1 g ψ := by
    refine ⟨hψ,fun φ hφ => ?_⟩
    have hl := physical_limit (tendsto_const_nhds (x:=(1/2:ℝ))) (hx.comp hj.tendsto_atTop)
      (tendsto_const_nhds (x:=g)) hs
    have hr := physical_limit (tendsto_const_nhds (x:=(1/2:ℝ))) (hx.comp hj.tendsto_atTop)
      (tendsto_const_nhds (x:=g)) (tendsto_const_nhds (x:=averaged L φ))
    have hle := le_of_tendsto_of_tendsto hl hr
      (Eventually.of_forall fun i => minimum (hv (j i)) hφ)
    rw [average_physical hψ,average_physical hφ] at hle
    exact (div_le_div_iff_of_pos_right (volume_pos L)).mp hle
  rw [← level_rate he hg hu ht] at hp
  obtain ⟨i,hi⟩ := (((rate_cont g).continuousAt.tendsto.comp hs).eventually
    (ho.mem_nhds hp)).exists
  exact hbad (j i) hi

end FiniteSweep
end FrustratedXXZ
