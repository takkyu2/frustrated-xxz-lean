module

public import J1J2.Torus
public import J1J2.Slopes

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t s K g : ℝ} {ψ φ : Wave (Site L)}
  {z : ℂ} {q : Site L → ℂ} {ω : State}

/-- Local weak limits of normalized ground vectors along diverging sequences of even tori,
without applying translation or spin averaging. -/
def Periodic (t K g : ℝ) (ω : State) :=
  ∃ (N : ℕ → ℕ) (φ : ∀ n, Wave (Site (N n))), Tendsto N atTop atTop ∧
    (∀ n, Even (N n + 3) ∧ TorusGround t K g (φ n)) ∧
    Tendsto (fun n => inBox (N n) (φ n)) atTop (𝓝 ω)

theorem periodic_exists (t K g : ℝ) : ∃ ω, Periodic t K g ω := by
  let N (n : ℕ) := 2*n+1
  have he (n) : Even (N n + 3) := ⟨n+2,by unfold N; omega⟩
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (f:=id)
    (fun n => by unfold N; simp only [id]; omega) tendsto_id
  have hg (n) : ∃ φ : Wave (Site (N n)), TorusGround t K g φ := by
    obtain ⟨φ,hφ⟩ := ground_exists t K g (N n)
    exact ⟨_,hφ.physical (he n)⟩
  choose φ hφ using hg
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x := fun n => inBox (N n) (φ n)) (fun n => mem_bounded.mpr (inBox_bound (hφ n).1))
  exact ⟨ω,N ∘ u,fun i => φ (u i),hN.comp hu.tendsto_atTop,
    fun i => ⟨he _,hφ _⟩,hw⟩

theorem Periodic.ground (h : Periodic t K g ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) : Ground t K g ω := by
  obtain ⟨N,φ,hN,he,hw⟩ := h
  have ha : Tendsto (fun n => averaged (N n) (φ n)) atTop (𝓝 ω) :=
    hw.congr fun n => ((he n).2.average_eq (he n).1 ht hk hg hu).symm
  have hti := averaged_limit hN (fun n => (he n).2.1) ha
  have hlim := physical_limit (tendsto_const_nhds (x:=t)) (tendsto_const_nhds (x:=K))
    (tendsto_const_nhds (x:=g)) ha
  have hval : physical t K g ω = bulkEnergy t K g := by
    apply tendsto_nhds_unique hlim
    exact ((thermodynamic t K g).comp hN).congr fun n => ((he n).2.average (he n).1).symm
  obtain ⟨v,hv⟩ := physical_exists t K g
  have hh := hv.twist_min.value
  rw [density_twist] at hh
  exact ⟨hti,fun ξ hξ => hval.le.trans (hh.symm.le.trans (hv.2 ξ hξ))⟩

theorem Periodic.phase (h : Periodic t K g ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hz : ‖z‖ = 1) : XY.phase z ω = ω := by
  obtain ⟨N,φ,hN,he,hw⟩ := h
  have hc : Continuous (XY.phase z) := by
    apply continuous_pi
    intro w
    exact continuous_const.mul (continuous_apply w)
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hw)
  exact hw.congr fun n => ((he n).2.phase (he n).1 ht hk hg hu hz).symm

theorem Periodic.equal (h : Periodic t K g ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) : bX ω = bY ω := by
  change bX ω = bX (XY.phase Complex.I ω)
  rw [h.phase ht hk hg hu Complex.norm_I]

theorem Periodic.order (h : Periodic t K g ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) {β : ℝ}
    (hb : ∀ v, Ground t K g v → 2*β ≤ bX v + bY v) :
    bX ω = bY ω ∧ β ≤ bX ω := by
  have he := h.equal ht hk hg hu
  exact ⟨he,by linarith only [he,hb _ (h.ground ht hk hg hu)]⟩

end FrustratedXXZ
