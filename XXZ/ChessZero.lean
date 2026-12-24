module

public import XXZ.ZChi

/-!
# Identifying the stationary component with the checkerboard Bragg weight
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}



theorem chess_edge (ht : 0 ≤ t) (hk : 0 < K) (h : Minimizes t K (2*K) ω)
    (x : Cell) (a : Bool) : Silent t K (2*K) ω (chess x - chess (x+step a)) := by
  rw [chess,chess,stagger_add,stagger_step,mul_neg_one,neg_smul,sub_neg_eq_add,← smul_add]
  apply Silent.real
  intro F hf
  refine small_of_sq (g := fun n => fare t K (2*K) ω (F n) / K) (fun n => ?_)
    (by simpa using hf.vanishes.div_const K)
  rw [dot_sym h ((fluct_patch x).plus (fluct_patch (x+step a))) (hf.patch n)]
  exact z_chi ht hk h x a (hf.patch n)

theorem chess_any (ht : 0 ≤ t) (hk : 0 < K) (h : Minimizes t K (2*K) ω)
    (x y : Cell) : Silent t K (2*K) ω (chess x - chess y) := by
  let f (i : Cell) := Silent t K (2*K) ω (chess i - chess 0)
  have he (a i) : f (i+step a) = f i := by
    apply propext
    have hh := chess_edge ht hk h i a
    exact ⟨fun hi => by
      unfold f at *
      simpa only [sub_add_sub_cancel] using hh.add hi,
      fun hi => by
        unfold f at *
        simpa only [sub_sub_sub_cancel_left] using hi.sub hh⟩
  have hu (i : Cell) : f i := by
    rw [constant_of_steps f he i]
    simp [f,Silent.zero]
  have hh := (hu x).sub (hu y)
  simpa only [sub_sub_sub_cancel_right] using hh


theorem chess_dot (h : Minimizes t K μ ω) (x y : Cell) :
    dot t K μ ω (chess x) (chess y) = checkerCorr ω x y := by
  have he (i) : dot t K μ ω 1 (occ i) = rho ω := by
    rw [dot,star_one,one_mul,occ,read_letters h]
    exact diag_pair h.1 _
  have hu : dot t K μ ω 1 1 = 1 := by
    rw [dot,star_one,one_mul,show (1:Spot) = atWord [] from rfl,read_chain h,h.1.1.valid.unit,
      Complex.one_re]
  simp only [chess,fluct,dot_real,dot_scaled,dot_sub,dot_diff,Iso.occ_dot h,
    dot_sym h (occ_drive x).patch PatchOp.one,he,hu,checker_formula h.1]
  ring

def checkerAvg (F : Finset Cell) := ((F.card : ℝ)⁻¹) • ∑ i : F, chess i

theorem checkerAvg_patch (F : Finset Cell) : PatchOp (checkerAvg F) :=
  (PatchOp.sum _ (fun _ _ => chess_patch _)).real _

theorem checkerAvg_size (h : Minimizes t K μ ω) (F : Finset Cell) :
    size t K μ ω (checkerAvg F) = checkerWindow ω F := by
  have he : dot t K μ ω (∑ i : F, chess i) (∑ i : F, chess i) =
      ∑ i : F, ∑ j : F, dot t K μ ω (chess i) (chess j) := by
    simp only [dot,star_sum,sum_mul,mul_sum,map_sum]
    exact sum_comm
  simp only [size,checkerAvg,dot_real,dot_scaled,he,chess_dot h,checkerWindow]
  rw [div_eq_inv_mul,← mul_assoc,← pow_two,inv_pow]

theorem chess_zero (ht : 0 ≤ t) (hk : 0 < K) (h : Minimizes t K (2*K) ω)
    (hz : bz ω = 0) (x : Cell) : Silent t K (2*K) ω (chess x) := by
  apply Silent.close h (chess_patch _)
  intro ε he
  obtain ⟨F,hf,hq⟩ : ∃ F : Finset Cell, F.Nonempty ∧ checkerWindow ω F < ε := by
    have hu : bz ω < ε := hz.trans_lt he
    obtain ⟨r,⟨F,hf,rfl⟩,hr⟩ := exists_lt_of_csInf_lt
      (show {q | ∃ F : Finset Cell, F.Nonempty ∧ q = checkerWindow ω F}.Nonempty from
        ⟨_,{0},singleton_nonempty _,rfl⟩) hu
    exact ⟨F,hf,hr⟩
  refine ⟨chess x - checkerAvg F,(chess_patch _).sub (checkerAvg_patch F),?_,
    by rw [sub_sub_cancel,checkerAvg_size h]; exact hq.le⟩
  have hh := (Silent.sum (F := fun i : F => chess x - chess i) univ
    (fun i _ => chess_any ht hk h x i)).real ((F.card : ℝ)⁻¹)
  have hp : (F.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hf).ne'
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hp,one_smul] at hh
  exact hh

theorem flat_bz (ht : 0 ≤ t) (hk : 0 < K) (h : Minimizes t K (2*K) ω) (hz : bz ω = 0) :
    Port.Zflat t K (2*K) ω := by
  have hs (x) : Silent t K (2*K) ω (fluct x) := by
    simpa only [chess,smul_smul,stagger_unit,one_smul] using (chess_zero ht hk h hz x).real (stagger x)
  intro x a
  have hh := (hs x).sub (hs (x+step a))
  rw [fluct,fluct,sub_sub_sub_cancel_right] at hh
  exact hh.residue_eq h (jump_drive ..)

end XY.Square.Pulse
