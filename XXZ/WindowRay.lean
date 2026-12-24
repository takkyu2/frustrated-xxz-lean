module

public import XXZ.RaySphere

/-!
# Limits of negative finite-window tests in the presence of an ordering source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ : ℝ}

def cut (L : ℕ) := Finset.univ.map (liftSite L)
def ray (t K μ : ℝ) (L : ℕ) := cone t K μ (fun ω => -window ω (cut L))

theorem cut_nonempty (L : ℕ) : (cut L).Nonempty := Finset.univ_nonempty.map

theorem ray_le (t K μ : ℝ) (L : ℕ) {x : ℝ} (hx : 0 < x) :
    ray t K μ L x ≤ penalized t K μ x := by
  obtain ⟨w,hw,he,_⟩ := cone_max t K μ (continuous_window (cut L)).neg x
  have hle := condensate_le hw.1 (cut_nonempty L)
  exact he.le.trans ((sub_le_sub_left hle _).trans (test hw hx))

theorem ray_limit (t K μ : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => ray t K μ L x) atTop (𝓝 (penalized t K μ x)) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨v,hv⟩ := ti_exists t K μ
    unfold penalized cone value at hy
    obtain ⟨_,⟨ω,hw,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (by exact ⟨_,v,hv,rfl⟩) hy
    have h : Minimizes t K μ ω := hw
    have hc := (condensate_limit h.1).neg.const_add (x*transverse ω)
    filter_upwards [hc.eventually (lt_mem_nhds hh)] with L hL
    exact lt_of_lt_of_le hL (cone_le (continuous_window (cut L)).neg h x)
  exact fun y hy => Eventually.of_forall fun L => lt_of_le_of_lt (ray_le t K μ L hx) hy

theorem window_rigid (ht : 0 < t) (hk : |K| ≤ 2*t) (h : ∀ L, Envelope (ray t K μ L)) :
    Agree t K μ := by
  apply agreement ht hk
  refine Envelope.limit h (fun _ hx => ray_limit t K μ hx) ?_
  intro R _
  refine ⟨R*M t K μ,Eventually.of_forall ?_⟩
  intro L x hx hx'
  obtain ⟨w,hw,he,_⟩ := cone_max t K μ (continuous_window (cut L)).neg x
  have hn := (condensate_range hw.1).1.trans (condensate_le hw.1 (cut_nonempty L))
  exact he.le.trans ((add_le_of_nonpos_right (neg_nonpos.mpr hn)).trans
    ((mul_le_mul_of_nonneg_left hw.le_M hx.le).trans
      (mul_le_mul_of_nonneg_right hx' (M_nonneg t K μ))))

theorem uniform_windows (ht : 0 < t) (hk : |K| ≤ 2*t) :
    Agree t K μ ↔ ∀ L, Envelope (ray t K μ L) := by
  refine ⟨fun ha L => ?_,window_rigid ht hk⟩
  obtain ⟨u,hu,he,_⟩ := M_attained t K μ
  have hh (x : ℝ) (hx : 0 < x) :
      ray t K μ L x = x*M t K μ + -window u (cut L) := by
    have hv := (continuous_window (cut L)).neg
    have hl := cone_le hv hu.1 x
    obtain ⟨w,hw,hw',_⟩ := cone_max t K μ hv x
    have hn : window w (cut L) = window u (cut L) := by
      rw [window,window,ha.corr_eq hw hu.1]
    rw [he] at hl
    exact le_antisymm (hw'.le.trans (by
      simpa only [Pi.neg_apply,hn] using add_le_add_left
        (mul_le_mul_of_nonneg_left hw.le_M hx.le) (-window u (cut L)))) hl
  obtain ⟨A,hd,hc,hr⟩ := affine (M t K μ) (-window u (cut L))
  exact ⟨A,hd,fun z hz => by rw [hh z.re hz]; exact hc _ hz,
    fun x hx => by rw [hh x hx]; exact hr x hx⟩

end XY.Square.Ray
