module

public import XXZ.FullMoment

/-!
# Identification of the odd commutator moments with the physical energy functional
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

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

theorem act_even (t K μ : ℝ) (A : Spot) (p : P) :
    actP t K μ (p.comp (X^2)) A = onPatch (base t K μ) p A := by
  induction p using poly_ind with
  | hc a => rw [C_comp,act_const,onPatch_C]
  | ha p q ih ik => rw [add_comp,act_sum,onPatch_add,ih,ik]
  | hx p ih =>
    rw [mul_comp,X_comp,act_mul,ih,pow_two,act_mul,act_X,onPatch_mul,onPatch_X,heat_eq]
    simp

theorem onPatch_adj (hs : star G = G) (A : Spot) (p : P) :
    star (onPatch G p A) = onPatch G p (star A) := by
  induction p using poly_ind with
  | hc a => rw [onPatch_C,onPatch_C,star_smul,star_trivial a]
  | ha p q ih ik => rw [onPatch_add,onPatch_add,star_add,ih,ik]
  | hx p ih =>
    simp only [onPatch_mul,onPatch_X,d_star hs,map_neg,neg_neg,ih]

theorem Drive.link (ha : Drive d A) (h : Minimizes t K μ ω) (p : P) :
    full t K μ ω A (odd p) = spectrum t K μ A ω p := by
  let B := onPatch (base t K μ) p A
  let Y := heat t K μ B
  have hb : PatchOp Y := (ha.patch.poly _ _ _ _).heat _ _ _
  have he : reader (base t K μ) A p = star A * Y - Y * star A := by
    unfold Y B
    rw [reader,heat_eq,LinearMap.neg_apply,coupled,mul_neg,neg_mul,neg_sub_neg]
  have hh : star (star A * Y) = -(Y*star A) := by
    rw [star_mul,star_star]
    unfold Y B
    rw [heat_adj,onPatch_adj (base_self _ _ _),ha.adj]
    split <;> simp [onPatch]
  have hs := patch_sym h (ha.patch.adj.times hb)
  rw [hh,map_neg] at hs
  rw [full_eq,odd,act_mul,act_X,act_even,spectrum,patchLines_eq,he,map_sub]
  change measureAt t K μ ω (star A * Y) =
    (measureAt t K μ ω (star A * Y) - measureAt t K μ ω (Y*star A))/2
  linarith

def integral (t K μ : ℝ) (ω : State) (A : Spot) : Average :=
  if h : Positive (full t K μ ω A) then h.extend.choose else 0

theorem integral_spec (ha : PatchOp A) (h : Minimizes t K μ ω) :
    Extends (full t K μ ω A) (integral t K μ ω A) := by
  rw [integral,dite_eq_left (full_positive h ha)]
  exact (full_positive h ha).extend.choose_spec

theorem Drive.realizes (ha : Drive d A) (h : Minimizes t K μ ω) :
    Realizes (full t K μ ω A) (spectrum t K μ A ω) (integral t K μ ω A) := by
  obtain ⟨M,R,hM,hR,hc⟩ := spectrum_class ha.patch t K μ
  exact ⟨integral_spec ha.patch h,ha.link h,M,R,hM,hR,hc ω h⟩

def energyScore (t K μ : ℝ) (A : Spot) (d : Bool) (f : Curve) (ω : State) :=
  (if d then 1 else (-1:ℝ)) * integral t K μ ω A f

theorem Score.equal {F H : State → ℝ} (h : Score t K μ F)
    (he : ∀ ω, Minimizes t K μ ω → F ω = H ω) : Score t K μ H :=
  ⟨h.cont.congr (fun x hx => (he x hx).symm),h.plays.congr he⟩

theorem Drive.bank (ha : Drive d A) (t K μ : ℝ) {f : Curve} (hf : Bank f) :
    Score t K μ (energyScore t K μ A d f) := by
  induction hf with
  | single hv =>
    apply (ha.score t K μ hv).equal
    intro ω h
    rw [energyScore,(ha.realizes h).pole_eq hv,reply]
  | scale _ a ha ih =>
    apply (ih.scale ha).equal
    intro ω _
    rw [energyScore,energyScore,map_smul,smul_eq_mul]
    ring
  | add _ _ ih ik =>
    apply (ih.add ik).equal
    intro ω _
    rw [energyScore,energyScore,energyScore,map_add,mul_add]

end XY.Square.Pulse
