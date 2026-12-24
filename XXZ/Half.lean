module

public import XXZ.Plateau

/-!
# Particle–hole invariance of the full heat trace at the symmetry field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X : Type} [Fintype X] {t K μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem Ground.rho_bounds (h : Ground t K μ L ψ) (ht : 0 < t) :
    0 ≤ rho (inBox L ψ) ∧ rho (inBox L ψ) ≤ 1 := by
  have he := ensemble_pair (pure_ensemble h.1) (neighbor_ne L 0 false)
  rw [UniformWave.pair_self (h.invariant ht)] at he
  exact ⟨he.1,he.2.1⟩

theorem Ground.density_positive (h : Ground t K μ L ψ) (ht : 0 < t)
    (hp : 0 < boxPressure t K μ L) : 0 < rho (inBox L ψ) := by
  refine lt_of_le_of_ne (h.rho_bounds ht).1 fun he => ?_
  have hu (x : Site L) : pair (pureMoments ψ) x x = 0 :=
    (UniformWave.pair_self (h.invariant ht) x).trans he.symm
  have hv := empty_ensemble (pure_ensemble h.1) hu
  have hn (x y : Site L) : pair (pureMoments ψ) x y = 0 := by
    rw [pair,hv,hop_word]
    simp [hop,Matrix.mul_apply,ladder,vacant]
  have hj (x : Site L) (a : Bool) : joint (pureMoments ψ) x (x+project L (step a)) = 0 := by
    have hc := ensemble_joint_bounds (pure_ensemble h.1) (neighbor_ne L x a)
    exact le_antisymm (hc.2.1.trans_eq (hu _)) hc.1
  rw [h.pressure,← total_pure] at hp
  simp [total,XY.total,countPairs,hn,hj] at hp

theorem Ground.density_interior (h : Ground t K μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t K) :
    0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ) := by
  obtain ⟨hp,hq⟩ := trial_lower hμ (P := boxPressure t K μ L) (fun _ hs => box_trial _ _ _ _ hs)
  have hx := h.density_positive ht hp
  have hy := h.complement.density_positive ht (by rw [box_pressure_holes];linarith)
  have he : rho (inBox L (holeWave ψ)) = 1 - rho (inBox L ψ) := by
    simp only [rho,inBox,← hole_moments,relabel_cons,relabel_nil,project_zero]
    exact holes_number (pure_ensemble h.1) 0
  rw [he] at hy
  exact ⟨hx,by linarith,lt_min hx hy⟩

def flipMatrix (X : Type) : Op X :=
  Matrix.of fun σ τ => if flipC σ = τ then 1 else 0

theorem flip_action (v : Wave X) : flipMatrix X *ᵥ v = holeWave v := by
  funext σ
  simp [Matrix.mulVec,flipMatrix,dotProduct,holeWave,Function.comp]

theorem flip_square (X : Type) [Fintype X] : flipMatrix X * flipMatrix X = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,flip_action,flip_action,Matrix.one_mulVec]
  funext σ
  change v (fun x => !(!(σ x))) = v σ
  simp

theorem flip_word (w : Word X) :
    wordOp w * flipMatrix X = flipMatrix X * wordOp (flipW w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,flip_action,flip_action]
  exact funext (hole_action w v)

theorem flip_number (x : X) : SemiconjBy (flipMatrix X) (hop x x) (1 - hop x x) := by
  have he := flip_word [(x,false),(x,true)]
  rw [← eq_sub_of_add_eq (anti_commute x)]
  simp only [flipW,List.map_cons,List.map_nil,Bool.not_true,Bool.not_false,
    wordOp_cons,wordOp_nil,mul_one] at he
  exact he.symm

theorem flip_hopping {x y : X} (hne : x ≠ y) :
    SemiconjBy (flipMatrix X) (hop x y) (hop y x) := by
  have he := flip_word [(x,false),(y,true)]
  simp only [flipW,List.map_cons,List.map_nil,Bool.not_true,Bool.not_false,
    wordOp_cons,wordOp_nil,mul_one] at he
  rw [ladder_commute hne] at he
  exact he.symm

theorem flip_potential (L : ℕ) :
    SemiconjBy (flipMatrix (Site L)) (interaction L)
      ((2:ℂ) • (Fintype.card (Site L) • (1:Op (Site L))) -
        (4:ℂ) • numOp (Site L) + interaction L) := by
  let N (x : Site L) := hop x x
  have he : ∑ x, ∑ a, ((1-N x)*(1-N (x+project L (step a)))) =
      (2:ℂ) • (Fintype.card (Site L) • (1:Op (Site L))) -
        (4:ℂ) • numOp (Site L) + interaction L := by
    have hs (a : Bool) : ∑ x, N (x+project L (step a)) = ∑ x, N x :=
      Equiv.sum_comp (Equiv.addRight _) N
    rw [Finset.sum_comm]
    simp only [sub_mul,one_mul,mul_sub,mul_one,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,hs,Fintype.sum_bool,interaction,densityBond,numOp,N,Finset.sum_add_distrib]
    rw [show (4:ℂ) = 2+2 by norm_num,add_smul,two_smul,two_smul]
    simp only [Fintype.card_bool, two_smul]
    abel
  rw [← he]
  unfold SemiconjBy interaction
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  exact (flip_number x).mul_right (flip_number _)

theorem flip_center (t K : ℝ) (L : ℕ) :
    Commute (flipMatrix (Site L)) (hamiltonian t K (2*K) L) := by
  let P := flipMatrix (Site L)
  let T := ∑ x, ∑ a, (bond L x a + (bond L x a)ᴴ)
  have ht : Commute P T := by
    apply Commute.sum_right
    intro x _
    apply Commute.sum_right
    intro a _
    rw [bond,hop_adj]
    have he := (flip_hopping (neighbor_ne L x a)).add_right
      (flip_hopping (neighbor_ne L x a).symm)
    rwa [add_comm (hop _ x)] at he
  have hn : SemiconjBy P (numOp (Site L))
      (Fintype.card (Site L) • (1:Op (Site L)) - numOp (Site L)) := by
    have he : (∑ x : Site L, (1 - hop x x)) =
        Fintype.card (Site L) • (1:Op (Site L)) - numOp (Site L) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,numOp]
    rw [← he]
    unfold SemiconjBy numOp
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => flip_number x
  have he := ((ht.smul_right (-(t:ℂ))).semiconjBy.sub_right
    (hn.smul_right ((2*K:ℝ):ℂ))).add_right ((flip_potential L).smul_right (K:ℂ))
  have hi : hamiltonian t K (2*K) L =
      -(t:ℂ) • T - ((2*K:ℝ):ℂ) • numOp (Site L) + (K:ℂ) • interaction L := by
    rw [hamiltonian,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.smul_sum]
    rfl
  rw [hi]
  change SemiconjBy P (-(t:ℂ) • T - ((2*K:ℝ):ℂ) • numOp (Site L) + (K:ℂ) • interaction L)
    (-(t:ℂ) • T - ((2*K:ℝ):ℂ) • numOp (Site L) + (K:ℂ) • interaction L)
  convert he using 1
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,smul_sub,smul_add,smul_smul]
  ext σ τ : 1
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem gibbs_complement (t K β : ℝ) (L : ℕ) (w : Word Cell) :
    gibbs t K (2*K) β L (flipW w) = gibbs t K (2*K) β L w := by
  let P := flipMatrix (Site L)
  let R := thermalOp t K (2*K) β L
  have hc : Commute P R := ((flip_center t K L).smul_right _).exp_right
  have hs : P * P = 1 := flip_square _
  have ht (A : Op (Site L)) : (R * (P * A * P)).trace = (R * A).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc R P,hs,mul_one]
  have he (v : Word (Site L)) : wordOp (flipW v) = P * wordOp v * P := by
    rw [Matrix.mul_assoc,flip_word,← Matrix.mul_assoc]
    exact (one_mul _).symm.trans (by rw [← hs])
  change (R * wordOp (relabel (project L) (flipW w))).trace / R.trace =
    (R * wordOp (relabel (project L) w)).trace / R.trace
  rw [← flipW_relabel,he,ht]

theorem gibbs_half (t K β : ℝ) (L : ℕ) : rho (gibbs t K (2*K) β L) = 1/2 := by
  let m := gibbs t K (2*K) β L
  let f : Unit ↪ Cell := ⟨fun _ => 0,Function.injective_of_subsingleton _⟩
  have hm : (fun w => m (relabel f w)) ∈ ensembles Unit :=
    gibbs_restrict f (Function.injective_of_subsingleton _)
  have he := holes_number hm ()
  change (m (flipW [(0,true),(0,false)])).re = 1 - rho m at he
  have hv : m (flipW [(0,true),(0,false)]) = m [(0,true),(0,false)] :=
    gibbs_complement t K β L _
  rw [hv] at he
  change rho m = 1 - rho m at he
  change rho m = 1/2
  linarith

end XY.Square
