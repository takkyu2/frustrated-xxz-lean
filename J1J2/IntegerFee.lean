module

public import J1J2.BinTail

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Real

def bottom : ℕ → ℕ
  | 0 => 100000000
  | 1 => 63661900
  | n+2 => (n+1)*bottom n/(n+2)

theorem bottom_le (n : ℕ) : (bottom n:ℝ) ≤ wallis n*100000000 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [bottom,wallis_zero]; norm_num
  | one =>
    rw [bottom,wallis_one,div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    norm_num
    linarith [pi_lt_d6]
  | more n h _ =>
    rw [bottom,wallis_recur,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self ((n+1)*bottom n) (n+2)

def rounded (w : ℕ → ℕ) (s : Slot) (j : ℕ) : ℕ :=
  let q := shifts s j
  w (2*j) * (w q.i*w q.j + w q.k*w q.l)

def prefixSum (w : ℕ → ℕ) (s : Slot) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixSum w s j + rounded w s j

def ticket (w : ℕ → ℕ) (s : Slot) (N k : ℕ) :=
  prefixSum w s N + 4*100000000*w 1*w (2*k)

def scale : ℝ := 4*100000000^3

theorem scale_pos : 0 < scale := by unfold scale; norm_num

def factor3 (f : ℕ → ℝ) (s : Slot) (j : ℕ) : ℝ :=
  let q := shifts s j
  f (2*j)*(f q.i*f q.j + f q.k*f q.l)

theorem factor3_mono {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (he : ∀ j, f j ≤ g j)
    (s : Slot) (j : ℕ) : factor3 f s j ≤ factor3 g s j := by
  have hg (i) := (hf i).trans (he i)
  unfold factor3
  dsimp only
  have hi := hg (2*j)
  have hj := hg (shifts s j).i
  have hk := hg (shifts s j).k
  have hl := hf (shifts s j).l
  have hm := hf (shifts s j).j
  have hm' := hf (shifts s j).i
  have hl' := hf (shifts s j).k
  gcongr <;> apply he

theorem factor3_eq (s : Slot) (j : ℕ) :
    bin j*unit s j * scale = factor3 (fun i => wallis i*100000000) s j := by
  unfold factor3 unit bin scale
  dsimp only
  ring

theorem factor3_nat (s : Slot) (j : ℕ) (w : ℕ → ℕ) :
    (rounded w s j : ℝ) = factor3 (fun i => (w i:ℝ)) s j := by
  unfold rounded factor3
  dsimp only
  push_cast
  rfl

theorem both (s : Slot) (n : ℕ) :
    (prefixSum bottom s n:ℝ) ≤ amount s n * scale ∧
    amount s n * scale ≤ (prefixSum roundW s n:ℝ) := by
  induction n with
  | zero => simp [prefixSum,amount,value]
  | succ n h =>
    rw [show amount s (n+1) = amount s n + bin n*unit s n from sum_range_succ _ _,
      prefixSum,prefixSum,add_mul,Nat.cast_add,Nat.cast_add,factor3_nat,factor3_nat,factor3_eq]
    exact ⟨add_le_add h.1 (factor3_mono (fun _ => Nat.cast_nonneg _) bottom_le s n),
      add_le_add h.2 (factor3_mono (fun j => mul_nonneg (wallis_pos j).le
        (by norm_num)) round_bound s n)⟩

theorem tickets (s : Slot) (n k : ℕ) :
    (ticket bottom s n k:ℝ) ≤ (amount s n + (2/π)*bin k)*scale ∧
    (amount s n + (2/π)*bin k)*scale ≤ (ticket roundW s n k:ℝ) := by
  rw [ticket,ticket,Nat.cast_add,Nat.cast_add,add_mul,← wallis_one,bin]
  have he : wallis 1 * wallis (2*k) * scale =
      4*100000000 * (wallis 1*100000000)*(wallis (2*k)*100000000) := by
    unfold scale
    ring
  rw [he]
  constructor
  · apply add_le_add (both s n).1
    push_cast
    have h1 := wallis_pos 1
    have hi := wallis_pos (2*k)
    gcongr <;> first | exact bottom_le _ | norm_num
  apply add_le_add (both s n).2
  push_cast
  have h1 := wallis_pos 1
  have hi := wallis_pos (2*k)
  gcongr <;> first | exact round_bound _ | norm_num

end TorusFee
end FrustratedXXZ
