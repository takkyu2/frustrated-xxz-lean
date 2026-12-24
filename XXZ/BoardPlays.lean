module

public import XXZ.BoardRuns

/-!
# Negative spectral probes from diagonal spin differences
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


open Iso Spectral

variable {μ : ℝ} {F H : State → ℝ} {n : Note}

structure Admits (n : Note) : Prop where
  sine : SineNote n
  allowed : Permitted n.op

theorem Admits.adjust (h : Admits n) (a : ℝ) : Admits (n.adjust a) := by
  refine ⟨⟨h.sine.1,h.sine.2.1.real _,h.sine.2.2.1,?_⟩,h.allowed.real _⟩
  change star (Real.sqrt a • n.op) = -(Real.sqrt a • n.op)
  rw [star_smul,star_trivial,h.sine.2.2.2,smul_neg]

def Listens (t K μ : ℝ) (V : State → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note),
    (∀ i, Admits (N i)) ∧
    ∀ w, Arises (base t K μ) w → ∀ ω, Minimizes t K μ ω → Tracks w ω →
      |tune (base t K μ) N w - V ω| ≤ ε

namespace Listens

theorem zero (t K μ : ℝ) : Listens t K μ (fun _ => 0) := by
  intro ε he
  exact ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun _ _ _ _ _ =>
    by simpa [tune] using he.le⟩

theorem add (h : Listens t K μ F) (k : Listens t K μ H) :
    Listens t K μ (fun ω => F ω + H ω) := by
  intro ε he
  obtain ⟨ι,hi,N,hn,hN⟩ := h (ε/2) (half_pos he)
  obtain ⟨κ,hj,U,hu,hU⟩ := k (ε/2) (half_pos he)
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim N U,fun i => ?_,?_⟩
  · cases i with
    | inl i => exact hn i
    | inr j => exact hu j
  intro w hw ω ho ht
  rw [tune,Fintype.sum_sum_type]
  change |tune _ N _ + tune _ U _ - _| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hN w hw ω ho ht)
    (hU w hw ω ho ht)).trans_eq (add_halves ε))

theorem scale (h : Listens t K μ F) (ha : 0 ≤ a) :
    Listens t K μ (fun ω => a * F ω) := by
  intro ε he
  obtain ⟨ι,hi,N,hn,hN⟩ := h (ε/(a+1)) (by positivity)
  refine ⟨ι,hi,fun i => (N i).adjust a,fun i => (hn i).adjust a,?_⟩
  intro w hw ω ho ht
  simp only [tune,Note.adjust_term _ ha,← mul_sum,← mul_sub,abs_mul,abs_of_nonneg ha]
  have hh := (le_div_iff₀' (show 0 < a+1 by positivity)).mp (hN w hw ω ho ht)
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)) hh

theorem sum {ι : Type} {V : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Listens t K μ (V i)) : Listens t K μ (fun ω => ∑ i ∈ s, V i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero t K μ
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem congr (h : Listens t K μ F) (he : ∀ ω, Minimizes t K μ ω → F ω = H ω) :
    Listens t K μ H := by
  intro ε hε
  obtain ⟨ι,hi,N,hn,hN⟩ := h ε hε
  exact ⟨ι,hi,N,hn,fun w hw ω ho ht => by rw [← he ω ho]; exact hN w hw ω ho ht⟩

end Listens

structure Sensor (A : Spot) : Prop where
  probe : Iso.Probe true A
  ok : ∀ f, Permitted (spread f (Complex.I • A))

theorem Sensor.real (h : Sensor A) (r : ℝ) : Sensor (r • A) := by
  refine ⟨h.probe.scale r,fun f => ?_⟩
  rw [smul_comm,← Complex.coe_smul r,map_smul,Complex.coe_smul]
  exact (h.ok _).real _

theorem Sensor.add (h : Sensor A) (k : Sensor B) : Sensor (A+B) := by
  refine ⟨h.probe.add k.probe,fun f => ?_⟩
  rw [smul_add,map_add]
  exact (h.ok f).add (k.ok f)

theorem Sensor.sub (h : Sensor A) (k : Sensor B) : Sensor (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.real (-1))

theorem sensor_chess (x : Cell) : Sensor (chess x) :=
  (show Sensor (fluct x) from
    ⟨⟨fluct_patch x,fluct_self x⟩,fun f => permit f x⟩).real _

theorem Sensor.skew (h : Sensor A) : Iso.Probe false (Complex.I • A) := by
  refine ⟨h.probe.patch.scale _,?_⟩
  change star (Complex.I • A) = -(Complex.I • A)
  rw [star_smul,Complex.star_def,Complex.conj_I,h.probe.adj,ite_eq_left rfl,neg_smul]

theorem Sensor.term (h : Sensor A) (hw : Minimizes t K μ ω) :
    spectrum t K μ (Complex.I • A) ω = spectrum t K μ A ω := by
  apply LinearMap.ext
  intro p
  rw [← h.skew.link hw,← h.probe.link hw,full_eq,full_eq,act_i,star_smul,
    Complex.star_def,Complex.conj_I,smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul,
    Complex.I_mul_I,neg_neg,one_smul]

set_option maxHeartbeats 600000 in
theorem Sensor.listen (h : Sensor A) (t K μ : ℝ) (hv : 0 < r) :
    Listens t K μ (fun ω => -reply t K μ A r ω) := by
  intro ε he
  obtain ⟨ι,hi,f,hp,hf,hh⟩ := patch_average h.skew.patch t K μ (pow_pos hv 2) he
  refine ⟨ι,hi,fun i => (Drive.note false (Complex.I • A) (f i) r).adjust (2/(Fintype.card ι:ℝ)),
    fun i => Admits.adjust (n := Drive.note false (Complex.I • A) (f i) r)
      ⟨⟨hv,h.skew.patch.withMask (hf i),rfl,?_⟩,h.ok (f i)⟩ _,?_⟩
  · change star (spread _ (Complex.I • A)) = -spread _ _
    rw [spread_adj,h.skew.adj]
    simp
  intro w hw ω ho ht
  rw [Drive.assemble f false (Complex.I • A) r hp,ite_eq_right (by decide : ¬false = true),neg_one_mul,
    neg_sub_neg,abs_sub_comm,reply,← h.term ho,← lines_agree h.skew.patch ho ht]
  exact hh _ (hw.passive (base_local _ _ _) (base_self _ _ _))

end Axis

end XY.Square.Pulse
