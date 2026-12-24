module

public import J1J2.Gauges

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t s K g : ℝ} {ψ φ : Wave (Site L)}
  {z : ℂ} {q : Site L → ℂ} {ω : State}

theorem bare_move (hm : mass ψ = 1) (e : Equiv.Perm (Site L)) (t K : ℝ) (x y : Site L) :
    bare t K (move e ψ) (e x) (e y) = bare t K ψ x y := by
  simp only [bare,pair_eq ((move_mass _ _).trans hm),pair_eq hm,← pair_pure,move_pair,move_joint]

theorem cost_shift (hm : mass ψ = 1) (t s K g : ℝ) (u : Site L) :
    exchangeCost t s K g (translate L u ψ) = exchangeCost t s K g ψ := by
  have hs (a : ℝ) (x : Cell) :
      ∑ i, bare a K (translate L u ψ) i (i+project L x) = ∑ i, bare a K ψ i (i+project L x) := by
    rw [← Equiv.sum_comp (Equiv.addLeft u)
      (fun i => bare a K (translate L u ψ) i (i+project L x))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Equiv.coe_addLeft,add_assoc]
    exact bare_move hm (Equiv.addLeft u) _ _ _ _
  simp only [exchange_eq,hs]

theorem TorusGround.translate (h : TorusGround t K g ψ) (u : Site L) :
    TorusGround t K g (XY.translate L u ψ) := by
  refine ⟨(move_mass _ _).trans h.1,fun φ hφ => ?_⟩
  rw [torusEnergy,cost_shift h.1]
  exact h.2 _ hφ

theorem BoxGround.translate (h : BoxGround t K g ψ) (u : Site L) :
    BoxGround t K g (XY.translate L u ψ) := by
  refine ⟨(move_mass _ _).trans h.1,fun φ hφ => ?_⟩
  exact (cost_shift h.1 t (-t) K g u).le.trans (h.2 _ hφ)

theorem TorusGround.turn (h : TorusGround t K g ψ) (hz : ‖z‖ = 1) :
    TorusGround t K g (phased (fun _ => z) ψ) := by
  have hz' := (mul_comm _ _).trans (unit_mul_conj hz)
  have he := exchange_phase h.1 (q:=fun _ => z) (fun _ => hz) (e:=1)
    (fun i a => by simpa using hz') (fun i a => hz') (-t) (-t) K g
  rw [one_mul] at he
  exact ⟨(mass_phase _ (fun _ => hz)).trans h.1,fun φ hφ => he.le.trans (h.2 φ hφ)⟩

theorem phase_identical (h : ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ) : pureMoments φ = pureMoments ψ := by
  obtain ⟨c,hc,rfl⟩ := h
  funext w
  rw [pureMoments,ev_scale,hc,one_pow,one_smul]
  rfl

theorem TorusGround.average_eq (h : TorusGround t K g ψ) (he : Even (L+3))
    (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    averaged L ψ = inBox L ψ := by
  funext w
  have hs (x : Site L) : pureMoments ψ (relabel (shiftMap L x) w) = inBox L ψ w := by
    have h0 := move_moment (Equiv.addLeft x) ψ (relabel (project L) w)
    have hx : pureMoments (move (Equiv.addLeft x) ψ) = pureMoments ψ :=
      phase_identical ((h.translate x).unique h he ht hk hg hu)
    rw [relabel_comp,hx] at h0
    exact h0
  rw [averaged_eq]
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hv : (volume L : ℂ) ≠ 0 := by exact_mod_cast (volume_pos L).ne'
  rw [show (Fintype.card (Site L) : ℂ) = (volume L : ℂ) by simp [volume],inv_mul_cancel_left₀ hv]

theorem TorusGround.phase (h : TorusGround t K g ψ) (he : Even (L+3))
    (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hz : ‖z‖ = 1) :
    XY.phase z (inBox L ψ) = inBox L ψ := by
  have hh := phase_identical ((h.turn hz).unique h he ht hk hg hu)
  rw [← phase_moments _ (fun _ => hz)] at hh
  funext w
  have h' := congrFun hh (relabel (project L) w)
  rw [rotate,phase_relabel] at h'
  exact h'

theorem average_physical (hm : mass ψ = 1) (t K g : ℝ) :
    physical t K g (averaged L ψ) = torusEnergy t K g ψ / volume L := by
  have he (v : Bool → Cell) := average_layer hm v (-t) K
  simp only [layerH,ev_sum,Complex.re_sum,edgeH_ev] at he
  rw [torusEnergy,exchange_eq,he,he,physical,eq_div_iff (volume_pos _).ne']
  ring

theorem TorusGround.average (h : TorusGround t K g ψ) (he : Even (L+3)) :
    physical t K g (averaged L ψ) = boxMin t K g L := by
  rw [average_physical h.1,(h.gauged he).value]
  exact congrArg (· / volume L) (exchange_checker h.1 he t (-t) K g).symm

end FrustratedXXZ
