module

public import XXZ.EnvelopeLimit

/-!
# Taking arbitrary real powers of a nonvanishing partition function
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

theorem sc_right : IsSimplyConnected right := by
  have hc : Convex ℝ right := convex_halfSpace_gt Complex.reLm.isLinear 0
  have : ContractibleSpace ↥right := hc.contractibleSpace ⟨1,by simp [right]⟩
  exact (inferInstance : SimplyConnectedSpace ↥right)

variable {f : ℂ → ℂ}
theorem local_log_on {S : Set ℂ} (hs : IsSimplyConnected S) (ho : IsOpen S)
    (hd : DifferentiableOn ℂ f S)
    (he : ∀ z ∈ S, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g S ∧ ∀ z ∈ S, Complex.exp (g z) = f z := by
  have hh : (0:ℂ) ∉ f '' S := by rintro ⟨z,hz,e⟩; exact he z hz e
  obtain ⟨g,hg,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho
    hd.continuousOn hh
  refine ⟨g,?_,fun _ hz => h hz⟩
  intro z hz
  have hn := ho.mem_nhds hz
  have hf := hd.differentiableAt hn
  have hc := hg.continuousAt hn
  have ha : ContinuousAt (fun w => (g w - g z).im) z :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have hb := ha.preimage_mem_nhds (Ioo_mem_nhds
    (show -Real.pi < (g z - g z).im by simpa using Real.pi_pos)
    (show (g z - g z).im < Real.pi by simpa using Real.pi_pos))
  have heq : (fun w => Complex.log (f w / f z) + g z) =ᶠ[𝓝 z] g := by
    filter_upwards [hn,hb] with w hw hw'
    change (g w - g z).im ∈ Set.Ioo _ _ at hw'
    rw [← show Complex.exp (g w) = f w from h hw,← show Complex.exp (g z) = f z from h hz,
      ← Complex.exp_sub,Complex.log_exp hw'.1 hw'.2.le,sub_add_cancel]
  have hs : f z / f z ∈ Complex.slitPlane := by
    rw [div_self (he _ hz)]; exact Complex.one_mem_slitPlane
  exact (((hf.div_const _).clog hs).add_const _).congr_of_eventuallyEq
    heq.symm |>.differentiableWithinAt

theorem exponential_power_on {S : Set ℂ} (hs : IsSimplyConnected S) (ho : IsOpen S)
    (hd : DifferentiableOn ℂ f S)
    (he : ∀ z ∈ S, f z ≠ 0) (a b : ℝ) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A S ∧
      ∀ z ∈ S, ‖A z‖ = Real.exp (a * Real.log ‖f z‖ + b) := by
  obtain ⟨g,hg,hh⟩ := local_log_on hs ho hd he
  refine ⟨fun z => Complex.exp (a*g z+b), by fun_prop,?_⟩
  intro z hz
  simp [← hh _ hz,Complex.norm_exp]

theorem local_log (hd : DifferentiableOn ℂ f right)
    (he : ∀ z ∈ right, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g right ∧ ∀ z ∈ right, Complex.exp (g z) = f z :=
  local_log_on sc_right open_right hd he

theorem exponential_power (hd : DifferentiableOn ℂ f right)
    (he : ∀ z ∈ right, f z ≠ 0) (a b : ℝ) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A right ∧
      ∀ z ∈ right, ‖A z‖ = Real.exp (a * Real.log ‖f z‖ + b) :=
  exponential_power_on sc_right open_right hd he a b

end XY.Square.Ray
