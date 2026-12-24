module

public import XXZ.Shadow

/-!
# The collective ladder acts as a scalar in a state attaining its own condensate bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}

def iter : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

instance iter_neBot : NeBot iter := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in iter, False := by rw [h]; simp
  obtain ⟨_,h'⟩ := (eventually_curry_iff.mp he).exists
  exact h'.exists.choose_spec

theorem iter_in {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in iter, P z) ↔ ∀ᶠ R in atTop, ∀ᶠ i in atTop, P (R,i) := eventually_curry_iff

theorem tendsto_iter {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ R, Tendsto (fun i => f (R,i)) atTop (𝓝 (g R))) (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto f iter (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply iter_in.mpr
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos he)] with R hr
  filter_upwards [Metric.tendsto_nhds.mp (hf R) _ (half_pos he)] with i hi
  exact lt_of_le_of_lt (dist_triangle _ (g R) _) ((add_lt_add hi hr).trans_eq (add_halves ε))

theorem iter_R : Tendsto Prod.fst iter atTop :=
  tendsto_atTop.2 (fun n => iter_in.mpr ((eventually_ge_atTop n).mono fun _ hn =>
    Eventually.of_forall fun _ => hn))

theorem iter_i : Tendsto Prod.snd iter atTop :=
  tendsto_atTop.2 (fun n => iter_in.mpr (Eventually.of_forall fun _ => eventually_ge_atTop n))

def wide (L R : ℕ) (b : Bool) : Op (Site L) :=
  (((volume R)⁻¹:ℝ) : ℂ) • collective (project L ∘ (liftSite R)) b

def shiftWide (L R : ℕ) (b : Bool) (z : ℝ) : Op (Site L) :=
  wide L R b - (z:ℂ) • 1

theorem Box.ampl (q : Box t K μ) (x : Site q.L) (b : Bool) :
    (ev q.v (ladder x b)).re = (amplitude q.state).re := by
  have hh : ev q.v (ladder x false) = amplitude q.state := by
    simpa [amplitude,atWord,atSite,relabel,shiftMap,wordOp_cons,project_zero] using q.word [(0,false)] x
  cases b
  · rw [hh]
  have he := ev_adjoint q.v (ladder x false)
  rw [ladder_adj,Bool.not_false,hh] at he
  rw [he,Complex.conj_re]

theorem Box.wide_mean (q : Box t K μ) (R : ℕ) (b : Bool) :
    (ev q.v (wide q.L R b)).re = (amplitude q.state).re := by
  rw [wide,ev_smul,Complex.re_ofReal_mul,collective,ev_sum,Complex.re_sum]
  simp only [q.ampl,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (volume_pos R).ne' _

theorem shifted_mass (A : Op X) (u : Wave X) (z : ℝ) :
    mass ((A-(z:ℂ) • 1) *ᵥ u) =
      mass (A *ᵥ u) - 2*z*(ev u A).re + z^2 * mass u := by
  rw [sub_mulVec,smul_mulVec,one_mulVec]
  have he := congrArg Complex.re (br_self (A *ᵥ u - (z:ℂ) • u))
  rw [sub_br,br_sub,br_sub] at he
  simp only [br_smul,smul_br,Complex.conj_ofReal,Complex.sub_re,
    Complex.re_ofReal_mul,br_self,Complex.ofReal_re,br_re_flip (A *ᵥ u) u,br_ev] at he
  rw [mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  linarith

theorem Box.wide_mass (q : Box t K μ) (R : ℕ) (b : Bool) (z : ℝ)
    (h : Function.Injective (project q.L ∘ (liftSite R))) :
    mass (shiftWide q.L R b z *ᵥ q.v) ≤ window q.state (univ.map (liftSite R)) + 1/volume R
      - 2*z*(amplitude q.state).re + z^2 := by
  rw [shiftWide,shifted_mass,q.wide_mean,q.unit,mul_one,wide,smul_mulVec,mass_smul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow]
  apply add_le_add_left
  apply sub_le_sub_right
  rw [inv_mul_le_iff₀ (pow_pos (volume_pos R) 2)]
  exact q.collective_le _ h b

theorem Series.scalar (a : Series t K μ η) (b : Bool)
    (hc : condensate η = z^2) (hz : (amplitude η).re = z) :
    Tendsto (fun j => XY.mass (shiftWide (a.p j.2).L j.1 b z *ᵥ (a.p j.2).v)) iter (𝓝 0) := by
  have hh : Tendsto (fun j => window (a.p j.2).state (univ.map (liftSite j.1)))
      iter (𝓝 (condensate η)) := by
    refine tendsto_iter ?_ (condensate_limit a.ti)
    exact fun R => ((continuous_window (univ.map (liftSite R))).tendsto η).comp a.tends
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (volume_atTop.comp iter_R)
  have he : Tendsto (fun j => (amplitude (a.p j.2).state).re) iter (𝓝 z) := by
    rw [← hz]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp a.tends [(0,false)]).comp iter_i)
  have hu := ((hh.add hv).sub (he.const_mul (2*z))).add_const (z^2)
  rw [hc,show z^2+0-2*z*z+z^2 = 0 by ring] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => mass_nonneg _) (iter_in.mpr ?_) hu
  refine Eventually.of_forall fun R => ?_
  filter_upwards [a.grows.eventually (project_eventually_injective (liftSite R))] with i hi
  exact (a.p i).wide_mass _ _ _ hi


end XY.Square.Selection
