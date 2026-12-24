module

public import J1J2.Model

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset


namespace TorusWindow

open Gram

variable {L m n : ℕ} {k : Cell → ℝ} {C : ℝ} {F : Finset Cell} {z : Cell}

theorem section_eq (i : Site L) : project L (liftSite L i) = i := by simp [project,liftSite]

theorem section_inside (hi : Inside F m n) (hm : m ≤ L+3) (hn : n ≤ L+3) (x : F) :
    liftSite L (project L x.val) = x.val := by
  have hr (r : ℤ) (hl : 0 ≤ r) (hu : r < (L:ℤ)+3) :
      (((r : Coord L).val : ℕ) : ℤ) = r := by
    have ha : (r : Coord L) = (r.toNat : Coord L) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hl]
    rw [ha,ZMod.val_natCast_of_lt (by omega),Int.toNat_of_nonneg hl]
  have := hi x
  exact Prod.ext (hr _ (by omega) (by omega)) (hr _ (by omega) (by omega))

theorem embeds (hi : Inside F m n) (hm : m ≤ L+3) (hn : n ≤ L+3) :
    Function.Injective fun x : F => project L x.val := by
  intro i j hij
  dsimp only at hij
  apply Subtype.ext
  rw [← section_inside hi hm hn i,← section_inside hi hm hn j,hij]

structure Control (L : ℕ) (k : Cell → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  reflect : ∀ u, k (-u) = k u
  period : ∀ x, k x = k (liftSite L (project L x))
  peak : ∀ S u, Instrument.shifted k S u ≤ Gram.square k S
  stepCost : ∀ (S : Finset Cell), S.Nonempty →
    Function.Injective (fun i : S => project L i.val) →
    ∀ a u, Instrument.shifted k S u - Instrument.shifted k S (u + step a) ≤ C / S.card

def mean (L : ℕ) (k : Cell → ℝ) := (∑ i, k (liftSite L i)) / volume L

theorem Control.uniform (h : Control L k C) (s : Cell) :
    ∑ i, k (liftSite L i + s) = ∑ i, k (liftSite L i) := by
  rw [← Equiv.sum_comp (Equiv.addRight (project L s)) (fun i => k (liftSite L i))]
  exact sum_congr rfl fun i _ => by rw [h.period (liftSite L i+s),project_add,section_eq]; rfl

theorem Control.average (h : Control L k C) (hf : F.Nonempty) :
    (∑ i, Instrument.shifted k F (liftSite L i)) / volume L = mean L k := by
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  change (∑ i, (∑ x : F, ∑ y : F, k (liftSite L i+y.val-x.val))/(F.card:ℝ)^2) /
    volume L = _
  rw [← sum_div]
  rw [sum_comm]
  have he (x : F) : ∑ i, ∑ y : F, k (liftSite L i+y.val-x.val) =
      F.card * (∑ i, k (liftSite L i)) := by
    rw [sum_comm]
    simp only [sub_eq_add_neg,add_assoc,h.uniform,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  simp only [he,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mean]
  field_simp

theorem Control.lower (h : Control L k C) (hf : F.Nonempty) :
    mean L k ≤ Gram.square k F := by
  rw [← h.average hf,div_le_iff₀ (volume_pos _),mul_comm]
  simpa [volume] using sum_le_sum (s:=univ) (fun i _ => h.peak F (liftSite L i))

theorem reflect_square (h : ∀ u, k (-u) = k u) (hd : Apart F z) :
    Gram.square k (doubleSet hd) = (Gram.square k F + Instrument.shifted k F z)/2 := by
  have ha : cross k (twoCopies hd) (twoCopies hd) =
      cross k (inPatch F) (inPatch F) + cross k (translated z F) (inPatch F) +
        (cross k (inPatch F) (translated z F) + cross k (translated z F) (translated z F)) := by
    simp only [cross,Fintype.sum_sum_type,Finset.sum_add_distrib]
    rfl
  have hh : cross k (translated z F) (translated z F) = cross k (inPatch F) (inPatch F) := by
    simp [cross,translated]
  have flip : cross k (translated z F) (inPatch F) = cross k (inPatch F) (translated z F) := by
    unfold cross
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← h,neg_sub]
  rw [doubleSet,square_mapped,ha,flip,hh,
    Fintype.card_sum,Fintype.card_coe,Nat.cast_add,Instrument.shifted]
  change _ = (cross k (inPatch F) (inPatch F) / (F.card : ℝ)^2 + _)/2
  rw [← two_mul,mul_pow,div_mul_eq_div_div]
  ring


theorem Control.travel (h : Control L k C) (hf : F.Nonempty)
    (hi : Function.Injective fun x : F => project L x.val) (a : Bool) (z : Cell) (n : ℕ) :
    Instrument.shifted k F z - Instrument.shifted k F (z+n • step a) ≤ n*(C/F.card) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith only [ih,h.stepCost F hf hi a (z+n • step a)]

theorem Control.duplicate (h : Control L k C) (hf : F.Nonempty)
    (hi : Function.Injective fun x : F => project L x.val) (a : Bool) (n : ℕ)
    (hd : Apart F (n • step a)) :
    Gram.square k F ≤ Gram.square k (doubleSet hd) + n*(C/F.card)/2 := by
  have he := h.travel hf hi a 0 n
  rw [shifted_zero,zero_add] at he
  rw [reflect_square h.reflect hd]
  linarith only [he]

theorem Control.last (h : Control L k C) (hm : 0 < m) (hL : m ≤ L+3)
    (hi : Inside F m m) (hc : F.card = m^2) (hstop : L+3 ≤ 2*m) :
    Gram.square k F - mean L k ≤ 4*C/m := by
  have hf : F.Nonempty := card_pos.mp (by rw [hc]; positivity)
  have hf' := embeds hi hL hL
  have hC := h.nonneg
  have ha (i : Site L) : Gram.square k F - 4*C/m ≤ Instrument.shifted k F (liftSite L i) := by
    have hx := h.travel hf hf' false 0 i.1.val
    rw [shifted_zero,zero_add] at hx
    have hy := h.travel hf hf' true (i.1.val • step false) i.2.val
    have he : liftSite L i = i.1.val • step false + i.2.val • step true := by
      simp [liftSite,step]
    have hn : (i.1.val:ℝ) + i.2.val ≤ 4*m := by
      exact_mod_cast (show i.1.val + i.2.val ≤ 4*m from by
        have := i.1.val_lt
        have := i.2.val_lt
        omega)
    have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ C/(F.card:ℝ) by positivity)
    rw [show 4*(m:ℝ)*(C/(F.card:ℝ)) = 4*C/m by rw [hc,Nat.cast_pow]; field_simp] at hh
    rw [he]
    linarith only [hx,hy,hh]
  rw [sub_le_comm,← h.average hf,le_div_iff₀ (volume_pos _),mul_comm]
  simpa only [volume,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => ha i)


/-- Double along each axis while the window still embeds in the torus.
Once its side fills at least half the period, translate it over the whole torus. -/
theorem Control.upper (h : Control L k C) (hm : 0 < m) (hL : m ≤ L+3)
    (hi : Inside F m m) (hc : F.card = m^2) :
    Gram.square k F - mean L k ≤ 4*C/m := by
  suffices aux : ∀ d : ℕ, ∀ (m : ℕ) (F : Finset Cell), L+3 ≤ m+d →
      0 < m → m ≤ L+3 → Inside F m m → F.card = m^2 →
      Gram.square k F - mean L k ≤ 4*C/m from aux (L+3) m F (by omega) hm hL hi hc
  intro d
  induction d with
  | zero =>
    intro m F hd hm hL hi hc
    exact h.last hm hL hi hc (by omega)
  | succ d ih =>
    intro m F hd hm hL hi hc
    by_cases hstop : L+3 ≤ 2*m
    · exact h.last hm hL hi hc hstop
    obtain ⟨hx,hi'⟩ := hi.east
    obtain ⟨hy,hi''⟩ := hi'.north
    have he := h.duplicate (card_pos.mp (by rw [hc]; positivity)) (embeds hi hL hL) false m hx
    have hn := h.duplicate (card_pos.mp (by rw [double_card,hc]; positivity))
      (embeds hi' (by omega) hL) true m hy
    have ha := ih (2*m) _ (by omega) (by omega) (by omega) hi''
      (by rw [double_card,double_card,hc]; ring)
    rw [double_card,hc] at hn
    rw [hc] at he
    push_cast at hn he ha
    have hs : (m:ℝ) * (C / (m:ℝ)^2) / 2 + m * (C / (2*(m:ℝ)^2)) / 2 +
        4*C/(2*m) ≤ 4*C/m := by
      have := h.nonneg
      field_simp
      linarith
    linarith only [he,hn,ha,hs]

theorem Control.full (h : Control L k C) :
    Gram.square k (Square.square L) = mean L k := by
  rw [square_eq,← Gram.sample_window,Gram.sample_eq]
  have ha (i : Site L) :
      ∑ j, k (liftSite L j - liftSite L i) = ∑ j, k (liftSite L j) := by
    simpa [sub_eq_add_neg] using h.uniform (-liftSite L i)
  rw [cross]
  simp only [ha,sum_const,card_univ,nsmul_eq_mul,mean]
  rw [show (Fintype.card (Site L):ℝ) = volume L by rfl]
  have := volume_pos L
  field_simp


end TorusWindow
end FrustratedXXZ
