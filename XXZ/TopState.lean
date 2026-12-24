module

public import XXZ.Reconstruct
public import XXZ.Optical

/-!
# Uniqueness at fixed maximal polarization and the neutral part at zero polarization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Set

variable {t K μ : ℝ} {ω η : State}

def Corner (S : Set State) (v : State) :=
  v ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, Mid v a b → a = b

theorem equal_on {S : Set State} (hs : IsCompact S) (h : ω ∈ S) (k : η ∈ S) (w : Word Cell)
    (hc : ∀ a b, Corner S a → Corner S b → a w = b w) : ω w = η w := by
  let z := ω w - η w
  let f := fun v : State => (conj z * v w).re
  have hf : Continuous f := by unfold f; fun_prop
  have ha (u v x : State) (hm : Mid x u v) : f x = (f u + f v)/2 := by
    unfold f
    rw [hm w,← mul_div_assoc,mul_add]
    simp
  obtain ⟨x,hx,h₁,hx'⟩ := peak hs h hf ha
  obtain ⟨y,hy,h₂,hy'⟩ := peak hs k hf.neg (fun u v x hm => by
    simp only [Pi.neg_apply,ha u v x hm]; ring)
  have he := hc x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
  have hl : f ω ≤ f η := by
    apply h₁.trans
    rw [show f x = f y by unfold f; rw [he]]
    exact neg_le_neg_iff.mp h₂
  have hu : (conj z * z).re ≤ 0 := by
    conv_lhs => arg 1; rhs; unfold z
    rw [mul_sub,Complex.sub_re]
    exact sub_nonpos.mpr hl
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hu,norm_nonneg z] : ‖z‖ = 0))

def top (t K μ : ℝ) := {ξ : State | Minimizes t K μ ξ ∧ transverse ξ = M t K μ}

theorem top_compact (t K μ : ℝ) : IsCompact (top t K μ) :=
  (min_compact t K μ).inter_right (isClosed_eq continuous_transverse continuous_const)

theorem top_extreme (h : Corner (top t K μ) ω) : Extremal t K μ ω := by
  refine ⟨h.1.1,?_⟩
  intro u v hu hv hm
  have hx : transverse ω = M t K μ := h.1.2
  have he := transverse_mid u v ω hm
  exact h.2 u ⟨hu,by linarith [hu.le_M,hv.le_M]⟩ v ⟨hv,by linarith [hu.le_M,hv.le_M]⟩ hm

theorem max_value (h : ω ∈ top t K μ) : amplitude ω = ((M t K μ / 2:ℝ):ℂ) := by
  have hk := h.1.amplitude_le_M
  have he := h.2
  rw [transverse_eq h.1.1.1] at he
  have hv : ‖amplitude ω‖ = (amplitude ω).re :=
    le_antisymm (by linarith) (Complex.re_le_norm _)
  rw [Switch.on_real hv]
  exact congrArg Complex.ofReal (by linarith)

theorem positive_unique (ht : 0 < t) (hk : |K| ≤ 2*t) (hp : 0 < M t K μ)
    (h : ω ∈ top t K μ) (k : η ∈ top t K μ) : ω = η := by
  funext w
  apply equal_on (top_compact t K μ) h k w
  intro a b ha hb
  have hn : amplitude a ≠ 0 := by rw [max_value ha.1]; exact_mod_cast (half_pos hp).ne'
  have he := Extremal.match_phase
    (maximal_neutral ht hk ha.1.1 ha.1.2 hb.1.1 hb.1.2) (top_extreme ha) (top_extreme hb)
    hn ((max_value ha.1).trans (max_value hb.1).symm)
  rw [he]

end XY.Square.Upper
