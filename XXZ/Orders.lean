module

public import XXZ.ArcBound

/-!
# Orders of smallness for interactions and their commutators on changing periodic boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

structure Scale (ι : Type) where
  L : ι → ℕ
  s : ι → ℝ
  l : Filter ι
  small : Tendsto s l (𝓝[>] 0)

abbrev Scale.Family {ι : Type} (v : Scale ι) := ∀ i, Op (Site (v.L i))

def Tight {ι : Type} (v : Scale ι) (n : ℕ) (A : v.Family) :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in v.l, Budget d (C * v.s i ^ n) (A i)

def Soft {ι : Type} (v : Scale ι) (n : ℕ) (A : v.Family) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in v.l, Tame (C * v.s i ^ n) (A i)

def Sized {ι : Type} (v : Scale ι) (n : ℕ) (A : v.Family) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in v.l, ‖A i‖ ≤ C * v.s i ^ n * volume (v.L i)

variable {ι : Type} {v : Scale ι} {A B : v.Family} {n m : ℕ}

theorem Scale.range (v : Scale ι) : ∀ᶠ i in v.l, v.s i ∈ Set.Ioc 0 1 :=
  v.small.eventually (Ioc_mem_nhdsGT zero_lt_one)

theorem Scale.vanish (v : Scale ι) : Tendsto v.s v.l (𝓝 0) :=
  v.small.mono_right nhdsWithin_le_nhds

namespace Tight

theorem at_zero {d a} (ha : 0 ≤ a) (h : ∀ i, Budget d a (A i)) : Tight v 0 A :=
  ⟨d,a,ha,Eventually.of_forall fun i => by simpa using h i⟩

theorem soften (h : Tight v n A) : Soft v n A := by
  obtain ⟨d,C,hc,h⟩ := h
  refine ⟨(d+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [mul_assoc]
  exact hi.tame

theorem relax (h : Tight v n A) (hn : m ≤ n) : Tight v m A := by
  obtain ⟨d,C,hc,h⟩ := h
  refine ⟨d,C,hc,?_⟩
  filter_upwards [h,v.range] with i hi hr
  exact hi.mono le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.1.le hr.2 hn) hc)

theorem add (h : Tight v n A) (k : Tight v n B) : Tight v n (fun i => A i + B i) := by
  obtain ⟨d,C,hc,h⟩ := h
  obtain ⟨e,D,hd,k⟩ := k
  refine ⟨max d e,C+D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  rw [add_mul]
  exact hi.plus ki

theorem neg (h : Tight v n A) : Tight v n (fun i => -A i) := by
  obtain ⟨d,C,hc,h⟩ := h
  exact ⟨d,C,hc,h.mono fun _ hi => hi.neg⟩

theorem sub (h : Tight v n A) (k : Tight v n B) : Tight v n (fun i => A i - B i) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

theorem adj (h : Tight v n A) : Tight v n (fun i => (A i)ᴴ) := by
  obtain ⟨d,C,hc,h⟩ := h
  exact ⟨d,C,hc,h.mono fun _ hi => hi.adj⟩

theorem real (h : Tight v n A) (c : ℝ) : Tight v n (fun i => c • A i) := by
  obtain ⟨d,C,hc,h⟩ := h
  refine ⟨d,|c| * C,by positivity,?_⟩
  filter_upwards [h] with i hi
  simpa [Complex.coe_smul,mul_assoc] using hi.scale (c:ℂ)

theorem up (h : Tight v n A) (k : ℕ) : Tight v (k+n) (fun i => v.s i ^ k • A i) := by
  obtain ⟨d,C,hc,h⟩ := h
  refine ⟨d,C,hc,?_⟩
  filter_upwards [h,v.range] with i hi hr
  have he := hi.scale ((v.s i ^ k : ℝ):ℂ)
  rw [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hr.1 _)] at he
  rw [pow_add,mul_left_comm]
  exact he

theorem inc (h : Tight v n A) : Tight v (1+n) (fun i => v.s i • A i) := by
  simpa only [pow_one] using h.up 1

theorem ad (h : Tight v n A) (k : Tight v m B) :
    Tight v (n+m) (fun i => adOp (A i) (B i)) := by
  obtain ⟨d,C,hc,h⟩ := h
  obtain ⟨e,D,hd,k⟩ := k
  refine ⟨d+e,2*((d:ℝ)+e)*C*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  exact (hi.ad ki).mono le_rfl (le_of_eq (by rw [pow_add]; ring))

end Tight

end XY.Square.Pulse
