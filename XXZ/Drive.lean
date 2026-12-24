module

public import XXZ.Sensor

/-!
# Real symmetric and skew transverse pulses realize opposite spectral signs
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

def exciter (d : Bool) (u : Cell) : Spot :=
  if d then letter u false + letter u true else letter u false - letter u true

structure Drive (d : Bool) (A : Spot) : Prop where
  patch : PatchOp A
  allowed : ∀ f, Allowed (spread f A)
  adj : star A = if d then A else -A

theorem letter_adj (u : Cell) (d : Bool) : star (letter u d) = letter u (!d) := by
  funext L i
  exact ladder_adj _ _

theorem letter_allowed (u : Cell) (b : Bool) (f : Mask) : Allowed (spread f (letter u b)) := by
  intro L r
  rw [spread_real,smul_sum,Disk.basis_sum]
  apply Disk.Generates.sum
  intro i _
  rw [smul_smul,← Complex.coe_smul]
  cases b
  · exact Disk.destroy_gen _ (by simp)
  exact Disk.create_gen _ (by simp)

theorem allowed_neg {T : BulkOp} (h : Allowed T) : Allowed (-T) := by simpa using h.real (-1)

theorem drive (d : Bool) (u : Cell) : Drive d (exciter d u) := by
  constructor
  · unfold exciter
    split
    · exact (PatchOp.single _ _).plus (PatchOp.single _ _)
    exact (PatchOp.single _ _).sub (PatchOp.single _ _)
  · intro f
    unfold exciter
    split
    · rw [map_add]; exact (letter_allowed _ _ _).add (letter_allowed _ _ _)
    rw [map_sub,sub_eq_add_neg]
    exact (letter_allowed _ _ _).add (allowed_neg (letter_allowed _ _ _))
  cases d <;> simp [exciter,letter_adj,add_comm]

namespace Drive

theorem add (h : Drive d A) (k : Drive d B) : Drive d (A+B) := by
  refine ⟨h.patch.plus k.patch,fun f => ?_,?_⟩
  · rw [map_add]; exact (h.allowed f).add (k.allowed f)
  rw [star_add,h.adj,k.adj]
  split <;> simp [add_comm]

theorem real (h : Drive d A) (s : ℝ) : Drive d (s • A) := by
  refine ⟨h.patch.real _,fun f => ?_,?_⟩
  · rw [← Complex.coe_smul,map_smul,Complex.coe_smul]; exact (h.allowed f).real _
  rw [star_smul,star_trivial,h.adj]
  split <;> simp

theorem sub (h : Drive d A) (k : Drive d B) : Drive d (A-B) := by
  simpa [sub_eq_add_neg] using h.add (k.real (-1))

def note (d : Bool) (A : Spot) (f : Mask) (v : ℝ) : Note := ⟨v,spread f A,d⟩

theorem valid (h : Drive d A) {f : Mask} (hf : SmallMask f) (hv : 0 < r) :
    (note d A f r).Works := by
  refine ⟨hv,h.patch.withMask hf,h.allowed f,?_⟩
  change star (spread f A) = if d then spread f A else -spread f A
  rw [spread_adj,h.adj]
  split <;> simp

theorem assemble {ι : Type} [Fintype ι] (f : ι → Mask) (d : Bool) (A : Spot) (r : ℝ)
    (h : 0 < (Fintype.card ι:ℝ)) (G : BulkOp) (w : Observer) :
    tune G (fun i => (note d A (f i) r).adjust (2 / (Fintype.card ι:ℝ))) w =
    (if d then 1 else (-1:ℝ)) *
      ((∑ i, response (lines G w (spread (f i) A)) (r^2)) / (Fintype.card ι:ℝ)) := by
  have hh : (0:ℝ) ≤ 2 / (Fintype.card ι:ℝ) := by positivity
  simp only [tune,Note.adjust_term _ hh,← mul_sum]
  cases d <;>
    simp only [note,Note.term,symSign,ite_true,Bool.false_eq_true,
      ite_false,← sum_div,sum_neg_distrib] <;> ring

theorem plays (h : Drive d A) (t K μ : ℝ) (hv : 0 < r) :
    Plays t K μ (fun ω => (if d then 1 else (-1:ℝ)) * reply t K μ A r ω) := by
  intro ε he
  obtain ⟨ι,hi,f,hp,hf,hh⟩ := patch_average h.patch t K μ (pow_pos hv 2) he
  refine ⟨ι,hi,fun i => (note d A (f i) r).adjust (2/(Fintype.card ι:ℝ)),
    fun i => (h.valid (hf i) hv).adjust _,?_⟩
  intro w hw ω ho ht
  rw [assemble _ _ _ _ hp,← mul_sub,abs_mul,reply,← lines_agree h.patch ho ht]
  have hu : |if d then 1 else (-1:ℝ)| = 1 := by split <;> simp
  rw [hu,one_mul]
  exact hh _ (hw.passive (base_local _ _ _) (base_self _ _ _))

end Drive

end XY.Square.Pulse
