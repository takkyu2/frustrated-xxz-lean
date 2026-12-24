module

public import XXZ.Monodromy

/-!
# Growth of stable products from instantaneous rate inequalities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {M D Q : ℂ → Op X} {P a δ : ℝ}

def Start (M : ℂ → Op X) (a δ : ℝ) :=
  ∃ ψ, mass ψ = 1 ∧ a-δ ≤ val ψ (rate M 0)

def Ceiling (M : ℂ → Op X) (P a δ : ℝ) :=
  ∀ t ∈ Set.Icc 0 P, ∀ ψ, val ψ (rate M t) ≤ (a+δ)*mass ψ

def exactStep (D : ℂ → Op X) (P : ℝ) (n : ℕ) :=
  mesh (fun t : ℝ => D t) (increment P n) n

theorem period_lower (hp : 0 < P) (hq : Differentiable ℂ Q)
    (he : Endpoints Q P) (hD : Differentiable ℂ D) (hd : 0 < δ)
    (hn : Near (generator Q D) P a δ) (h₀ : Start (generator Q D) a δ) :
    ∀ᶠ n in atTop, P*(a - 4*δ*Real.exp P) ≤ Real.log ‖exactStep D P n‖ := by
  have hh : First (fun i : ℝ => sample Q (D i) i) (fun i : ℝ => generator Q D i) := by
    refine (sample_first hq continuous_id (hD.continuous.comp
      Complex.continuous_ofReal)).congr fun i => ?_
    rw [id_eq,frame_deriv hq]
    rfl
  have hc := cross_first hh (fun _ => sample_zero _ _ _) (generator_diff hq hD) hd hn
  filter_upwards [(inc_limit hp).eventually hc,eventually_gt_atTop 0] with n hi hn'
  have ht : 0 < increment P n := div_pos hp (by exact_mod_cast hn')
  suffices h : Real.exp (P*(a - 4*δ*Real.exp P)) ≤ ‖exactStep D P n‖ by
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
  refine mesh_lower he ht (times_inc hn' P) ?_ hi
  obtain ⟨ψ,hψ,h⟩ := h₀
  exact ⟨ψ,hψ,by rw [floor_initial,hψ,mul_one]; exact sub_nonneg.mpr h⟩

theorem period_upper {D : ℂ → ℂ → Op X}
    (hp : 0 < P) (hq : Differentiable ℂ Q)
    (he : Endpoints Q P) (hD : Continuous (Function.uncurry D)) (hd : 0 < δ)
    {S : Set ℂ} (hs : IsCompact S) {f : ℂ → ℝ} (hf : Continuous f)
    (hu : ∀ z ∈ S, Ceiling (generator Q (D z)) P (f z) δ) :
    ∀ᶠ n in atTop, ∀ z ∈ S, ‖exactStep (D z) P n‖ ≤ Real.exp (P*(f z + 2*δ)) := by
  have hh : First (fun i : ℂ × ℝ => sample Q (D i.1 i.2) i.2)
      (fun i : ℂ × ℝ => generator Q (D i.1) i.2) := by
    refine (sample_first hq continuous_snd (hD.comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)))).congr fun i => ?_
    rw [frame_deriv hq]
    rfl
  have hb : Continuous (fun i : ℂ × ℝ => f i.1 + 2*δ) := by fun_prop
  have hc := hh.upper (fun _ => sample_zero _ _ _) (hs.prod (isCompact_Icc (a := 0) (b := P)))
    hb hd (by
      rintro ⟨z,i⟩ ⟨hz,hi⟩ ψ
      have hn := hu z hz i hi ψ
      simpa only [rate,show f z + 2*δ - δ = f z+δ by ring] using hn)
  filter_upwards [(inc_limit hp).eventually hc,eventually_gt_atTop 0] with n hi hn z hz
  have ht : 0 < increment P n := div_pos hp (by exact_mod_cast hn)
  exact mesh_upper he ht (times_inc hn P) fun i hit => hi (z,i) ⟨hz,hit⟩

end XY.Square.Pulse
