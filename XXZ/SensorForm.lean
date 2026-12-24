module

public import XXZ.RealSpot

/-!
# Linear identities for responses to self-adjoint and skew-adjoint probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

variable {N L H Q : Form} {T S : Average} {f : Curve}

theorem scale_form (h : Realizes N L T) (ha : 0 ≤ a) : Realizes (a • N) (a • L) (a • T) := by
  constructor
  · exact ⟨fun p => by simp only [LinearMap.smul_apply,h.ext.agrees],
      fun g hg hp => mul_nonneg ha (h.ext.nonneg g hg hp)⟩
  · intro p
    rw [LinearMap.smul_apply,h.link]; rfl
  obtain ⟨m,r,hm,hr,hl⟩ := h.cls
  refine ⟨a*m,r,by positivity,hr,fun p => mul_nonneg ha (hl.square p),
    fun p => mul_nonneg ha (hl.shift p),fun k => ?_⟩
  simp only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hl.moments k) ha

theorem same_form (h : Realizes N L T) (k : Realizes Q H S) (he : N = Q) (hf : Bank f) :
    T f = S f := by
  have hh : L = H := by
    apply LinearMap.ext
    intro p
    rw [← h.link,← k.link,he]
  subst H
  exact h.agree k hf

structure Probe (d : Bool) (A : Spot) : Prop where
  patch : PatchOp A
  adj : star A = if d then A else -A

theorem of_drive (ha : Drive d A) : Probe d A := ⟨ha.patch,ha.adj⟩

theorem Probe.add (ha : Probe d A) (hb : Probe d B) : Probe d (A+B) :=
  ⟨ha.patch.plus hb.patch,by rw [star_add,ha.adj,hb.adj]; split <;> abel⟩

theorem Probe.sub (ha : Probe d A) (hb : Probe d B) : Probe d (A-B) :=
  ⟨ha.patch.sub hb.patch,by rw [star_sub,ha.adj,hb.adj]; split <;> abel⟩

theorem Probe.scale (ha : Probe d A) (a : ℝ) : Probe d (a • A) :=
  ⟨ha.patch.real a,by rw [star_smul,star_trivial a,ha.adj]; split <;> simp⟩

open Polynomial in
theorem Probe.link (ha : Probe d A) (h : Minimizes t K μ ω) (p : P) :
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

theorem Probe.realizes (ha : Probe d A) (h : Minimizes t K μ ω) :
    Realizes (full t K μ ω A) (spectrum t K μ A ω) (integral t K μ ω A) := by
  obtain ⟨M,R,hM,hR,hc⟩ := spectrum_class ha.patch t K μ
  exact ⟨integral_spec ha.patch h,ha.link h,M,R,hM,hR,hc ω h⟩

def readBank (t K μ : ℝ) (A : Spot) (f : Curve) (ω : State) :=
  integral t K μ ω A f

theorem bank_mid (ha : Probe d A) (hf : Bank f) (t K μ : ℝ) :
    Midpoint t K μ (readBank t K μ A f) := by
  intro ω η ξ hw he hx hm
  have hh : full t K μ ω A + full t K μ ω A = full t K μ η A + full t K μ ξ A :=
    LinearMap.ext fun p => measure_mid hw he hx hm (ha.patch.adj.times (ha.patch.act _ _ _ p))
  have hu := same_form ((ha.realizes hw).add (ha.realizes hw))
    ((ha.realizes he).add (ha.realizes hx)) hh hf
  simp only [LinearMap.add_apply] at hu
  unfold readBank
  linarith only [hu]

theorem read_high (ha : PatchOp A) (hw : Minimizes t K μ ω) (n : ℕ) :
    readBank t K μ A (high n) ω = size t K μ ω A - rest t K μ A n ω := by
  rw [readBank,rest,low,map_sub,(integral_spec ha hw).one,size_full,sub_sub_cancel]

theorem read_limit (ha : PatchOp A) (hw : Minimizes t K μ ω) :
    Tendsto (fun n => readBank t K μ A (high n) ω) atTop (𝓝 (live t K μ A ω)) :=
  ((residue_limit hw ha).const_sub _).congr fun n => (read_high ha hw n).symm


end Iso

end XY.Square.Pulse
