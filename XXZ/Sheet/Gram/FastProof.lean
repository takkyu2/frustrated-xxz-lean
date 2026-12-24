module

public import XXZ.Sheet.Gram.Reverse
public import XXZ.Sheet.Gram.Checked

/-!
# Soundness of parallel Gram arithmetic

For each payload we construct a mathematical row whose ordinary unpacking
agrees with the faster masked representation. It follows that every
central product recovers its exact signed dot product. This argument
applies to any input and does not assume that the encoder is correct.
-/

@[expose] public section
noncomputable section

namespace SquareBand.Gram

open Polynomial Finset

theorem digit_bit (b x i j : ℕ) :
    (digit b x i).testBit j = (decide (j < b) && x.testBit (i*b+j)) := by
  rw [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mul_comm b i]

theorem fwd_bound {b w k i : ℕ} (h : w ≤ b) (hi : i < k) (d z : ℕ) :
    digit b (packedLanes w b k d z).forward i < 2^w := by
  have h' : digit b (packedLanes w b k d z).forward i ≤ 2^w - 1 := by
    refine Nat.le_of_testBit ?_
    intro j hj
    rw [digit_bit, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hj, hf⟩ := hj
    simp only [packedLanes, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow,
      Nat.testBit_and, mask_test h hi hj, Bool.and_eq_true] at hf
    rw [Nat.testBit_two_pow_sub_one]
    exact hf.2.2
  have hn : 0 < 2^w := by positivity
  omega

theorem bwd_digit {b w k d i : ℕ} (hd : k ≤ 2^d) (hi : i < k) (z : ℕ) :
    digit b (packedLanes w b k d z).backward i =
      digit b (packedLanes w b k d z).forward (k-1-i) := by
  let f := (packedLanes w b k d z).forward
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, digit_bit]
  by_cases hj : j < b
  · have hv : i*b+j < b*k := by
      have hv := Nat.mul_le_mul_right b hi
      rw [Nat.succ_mul, mul_comm k b] at hv
      omega
    let u := 2^d-k+i
    have hu : u < 2^d := by unfold u; omega
    have hr := reverse_test (by decide : 0 < 1) hu hj f
    rw [zero_mul, zero_add, zero_add,
      show 2^d-1-u = k-1-i by unfold u; omega] at hr
    change (decide (j<b) && (((reverseLanes b d 1 f) >>> ((2^d-k)*b)) %
      (1 <<< (b*k))).testBit (i*b+j)) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and,
      Nat.testBit_shiftRight, ← add_assoc, ← add_mul, hr]
  · simp [hj]

theorem ascending_coeff (b x k d : ℕ) :
    (ascending b x k).coeff d = if d < k then digit b x d else 0 := by
  rw [ascending, finsetSum_coeff]
  simp [coeff_monomial, Finsupp.single_apply]

def project (w b k f : ℕ) : ℕ := (ascending b f k).eval (2^w)

theorem project_digit {w b k f : ℕ} (h : ∀ i < k, digit b f i < 2^w) {i : ℕ} (hi : i < k) :
    digit w (project w b k f) i = digit b f i := by
  rw [digit, project, Nat.shiftRight_eq_div_pow, pow_mul, recover _ (by positivity),
    ascending_coeff, ite_eq_left hi]
  intro t
  rw [ascending_coeff]
  split
  · exact h _ (by assumption)
  · positivity

theorem digit_ext {b k x y : ℕ} (hx : x < 2^(b*k)) (hy : y < 2^(b*k))
    (h : ∀ i < k, digit b x i = digit b y i) : x = y := by
  have hm (n : ℕ) (hn : n ≤ k) : x % 2^(b*n) = y % 2^(b*n) := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      have hh := h n hn
      simp only [digit, Nat.shiftRight_eq_div_pow] at hh
      rw [Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mod_mul (x:=y), ih (by omega), hh]
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm k le_rfl

theorem packed_bound {w b : ℕ} (h : w ≤ b) (x k : ℕ) :
    (unpack w b x k).forward < 2^(b*k) ∧ (unpack w b x k).backward < 2^(b*k) := by
  induction k with
  | zero => simp [unpack]
  | succ k ih =>
    let v := (x >>> (w*k)) % (2^w)
    have hv : v < 2^b := (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) h)
    simp only [unpack, Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
    constructor
    · have ht := Nat.mul_le_mul_right (2^(b*k)) hv
      rw [Nat.succ_mul, mul_comm (2^b)] at ht
      change (unpack w b x k).forward + v * 2^(b*k) < _
      omega
    · have ht := Nat.mul_le_mul_right (2^b) ih.2
      rw [Nat.succ_mul] at ht
      change v + (unpack w b x k).backward * 2^b < _
      omega

theorem ordinary_fwd {w b k f x : ℕ} (hw : w ≤ b)
    (hf : f < 2^(b*k)) (h : ∀ i < k, digit w x i = digit b f i) :
    (unpack w b x k).forward = f := by
  refine digit_ext (packed_bound hw x k).1 hf (fun i hi => ?_)
  rw [unpack_forward, digit, Nat.shiftRight_eq_div_pow, pow_mul,
    recover _ (by positivity), ascending_coeff, ite_eq_left hi, h _ hi]
  intro d
  rw [ascending_coeff]
  split
  · exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hw)
  · positivity

theorem ordinary_bwd {w b k r x : ℕ} (hw : w ≤ b)
    (hr : r < 2^(b*k)) (h : ∀ i < k, digit w x (k-1-i) = digit b r i) :
    (unpack w b x k).backward = r := by
  refine digit_ext (packed_bound hw x k).2 hr (fun i hi => ?_)
  rw [unpack_backward, digit, Nat.shiftRight_eq_div_pow, pow_mul, recover _ (by positivity),
    desc_coeff, ite_eq_left hi, h _ hi]
  intro d
  rw [desc_coeff]
  split
  · exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hw)
  · positivity

theorem fwd_mod (w b x k : ℕ) :
    (unpack w b x k).forward ≡ (unpack w b x k).total [MOD 2^b-1] := by
  have hb : 2^b ≡ 1 [MOD 2^b-1] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow b 2 (by decide)) (dvd_refl _)).symm
  induction k with
  | zero => exact Nat.ModEq.refl 0
  | succ k ih =>
    simp only [unpack, Nat.shiftLeft_eq, pow_mul]
    have ht := ih.add ((hb.pow k).mul_left ((x >>> (w*k)) % (2^w)))
    rw [one_pow, mul_one, add_comm (unpack w b x k).total] at ht
    exact ht

theorem ordinary_total {w b k : ℕ} (h : k * 2^w < 2^b-1) (x : ℕ) :
    (unpack w b x k).forward % (2^b-1) = (unpack w b x k).total := by
  have ht : (unpack w b x k).total < 2^b-1 := by
    rw [unpack_total]
    refine lt_of_le_of_lt ?_ h
    simpa only [Finset.card_range, smul_eq_mul] using
      sum_le_card_nsmul (range k) (digit w x) (2^w)
        (fun _ _ => (Nat.mod_lt _ (by positivity : 0 < 2^w)).le)
  exact Eq.trans (fwd_mod w b x k) (Nat.mod_eq_of_lt ht)

def Format.raw (g : Format) (d x : ℕ) : ℕ :=
  project g.width g.lane g.rank (g.fast d x).forward

theorem Format.unpack_eq {g : Format} {d : ℕ} (h : g.ready d = true) (x : ℕ) :
    unpack g.width g.lane (g.raw d x) g.rank = g.fast d x := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hw⟩, hd⟩,_⟩,hs⟩ := h
  let w := g.width
  let b := g.lane
  let k := g.rank
  have hf : (g.fast d x).forward < 2^(b*k) := by
    simp only [fast, packedLanes, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hr : (g.fast d x).backward < 2^(b*k) := by
    simp only [fast, packedLanes, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hx (i : ℕ) (hi : i < k) :
      digit w (g.raw d x) i = digit b (g.fast d x).forward i :=
    project_digit (fun _ hi' => fwd_bound hw hi' d _) hi
  have he := ordinary_fwd hw hf hx
  have hb := ordinary_bwd (x:=g.raw d x) hw hr (by
    intro i hi
    rw [hx _ (by omega)]
    exact (bwd_digit hd hi _).symm)
  have ht : (unpack w b (g.raw d x) k).total = (g.fast d x).total := by
    rw [← ordinary_total hs, he]
    simp only [fast, packedLanes, Nat.shiftLeft_eq, one_mul]
  let p := unpack w b (g.raw d x) k
  let q := g.fast d x
  change Packed.mk p.forward p.backward p.total = Packed.mk q.forward q.backward q.total
  exact congrArg₂ (fun f t => Packed.mk f p.backward t) he ht |>.trans
    (congrArg (fun u => Packed.mk q.forward u q.total) hb)

theorem Format.dot_eq {g : Format} {d : ℕ} (h : g.ready d = true) (x y : ℕ) :
    dot g.width g.lane g.rank (g.fast d x) (g.fast d y) =
      ∑ i ∈ range g.rank, entry g.width (g.raw d x) i * entry g.width (g.raw d y) i := by
  rw [← unpack_eq h x, ← unpack_eq h y]
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Gram.dot_eq h.1.2 _ _

def Format.gram {ι : Type} (g : Format) (d : ℕ) (x : ι → ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    (dot g.width g.lane g.rank (g.fast d (x i)) (g.fast d (x j)) : ℝ)

theorem Format.gram_eq {ι : Type} {g : Format} {d : ℕ} (h : g.ready d = true) (x : ι → ℕ) :
    g.gram d x = Gram.gram g.width g.lane g.rank (g.raw d ∘ x) := by
  ext i j
  simp only [gram, Gram.gram, Matrix.of_apply, Function.comp_apply, unpack_eq h]

theorem Format.positive {ι : Type} {g : Format} {d : ℕ} (h : g.ready d = true) (x : ι → ℕ) :
    (g.gram d x).PosSemidef := by
  rw [gram_eq h]
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Gram.positive h.1.2 _

theorem Format.pairing {ι : Type} [Fintype ι] {g : Format} {d : ℕ} (h : g.ready d = true)
    (x : ι → ℕ) (M : Matrix ι ι ℝ) (hm : M.PosSemidef) :
    0 ≤ ∑ i, ∑ j, g.gram d x i j * M i j := by
  rw [gram_eq h]
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Gram.pairing h.1.2 (g.raw d ∘ x) M ?_
  intro c
  have hv := hm.dotProduct_mulVec_nonneg (fun j => factor g.width g.rank (g.raw d ∘ x) j c)
  simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc] using hv

theorem Format.frobenius_eq {g : Format} {d : ℕ} (h : g.ready d = true) (xs : List ℕ) :
    frobenius g.width g.lane g.rank (xs.map (g.fast d)) =
      (xs.map fun x => (xs.map (fun y => squareDot g.width g.rank
        (g.raw d x) (g.raw d y))).sum).sum := by
  have hc := h
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := score_eq hc.1.2 (xs.map (g.raw d))
  simpa only [score, List.map_map, Function.comp_def, unpack_eq h] using he

end SquareBand.Gram
