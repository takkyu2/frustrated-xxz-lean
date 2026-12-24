module

public import XXZ.TileTrace

/-!
# Rectangular tiling of a common periodic multiple without parity restrictions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

abbrev Multiple (N L M : ℕ) := N+3 = (L+3)*(M+3)

def location (N : ℕ) (p : Site M × Site L) :=
  project N ((L+3) • (liftSite M p.1) + liftSite L p.2)

theorem digit_lt (h : Multiple N L M) (x : Coord M) (i : Coord L) :
    (L+3)*x.val+i.val < N+3 := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left i.val_lt _) ?_
  rw [h,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ x.val_lt

theorem digit (h : Multiple N L M) (x y : Coord M) (i j : Coord L)
    (he : (((L+3)*x.val+i.val:ℕ) : Coord N) = (((L+3)*y.val+j.val:ℕ) : Coord N)) :
    x = y ∧ i = j := by
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (digit_lt h x i),ZMod.val_natCast_of_lt (digit_lt h y j)] at hv
  have hi := i.val_lt
  have hj := j.val_lt
  have hh : x.val = y.val := by
    rcases lt_trichotomy x.val y.val with hh|hh|hh
    · have hl := Nat.mul_le_mul_left (L+3) (Nat.succ_le_of_lt hh)
      rw [Nat.mul_succ] at hl
      omega
    · exact hh
    have hl := Nat.mul_le_mul_left (L+3) (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at hl
    omega
  rw [hh] at hv
  exact ⟨ZMod.val_injective _ hh,ZMod.val_injective _ (Nat.add_left_cancel hv)⟩

theorem location_inj (h : Multiple N L M) :
    Function.Injective (location (L := L) (M := M) N) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [location,project,liftSite,Function.Embedding.coeFn_mk,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd] at hx hy
  simp only [nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hx hy
  obtain ⟨h₁,h₂⟩ := digit h x.1 y.1 i.1 j.1 (by simpa only [Nat.cast_add,Nat.cast_mul] using hx)
  obtain ⟨h₃,h₄⟩ := digit h x.2 y.2 i.2 j.2 (by simpa only [Nat.cast_add,Nat.cast_mul] using hy)
  exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)

def tile (h : Multiple N L M) (x : Site M) : Site L ↪ Site N :=
  ⟨fun i => location N (x,i),fun _ _ he => congrArg Prod.snd (location_inj h he)⟩

theorem apart (h : Multiple N L M) : Apart (tile h) :=
  fun _ _ hn _ _ he => hn (congrArg Prod.fst (location_inj h he))

theorem card (h : Multiple N L M) :
    Fintype.card (Site N) = Fintype.card (Site M) * Fintype.card (Site L) := by
  simp only [Site,Coord,Fintype.card_prod,ZMod.card,h]
  ring

theorem vols (h : Multiple N L M) : volume N = volume M * volume L := by
  simp only [volume,card h,Nat.cast_mul]

theorem reindex (h : Multiple N L M) {V : Type} [AddCommMonoid V] (f : Site N → V) :
    ∑ i, f i = ∑ x : Site M, ∑ i : Site L, f (tile h x i) := by
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨location_inj h,by rw [Fintype.card_prod,card h]⟩)
  simpa only [Fintype.sum_prod_type] using! (Equiv.sum_comp e f).symm

theorem adjacent (h : Multiple N L M) (x : Site M) (i : Site L) (a : Bool)
    (hi : ¬seam L i a) :
    tile h x (i + project L (step a)) = tile h x i + project N (step a) := by
  simp only [tile,Function.Embedding.coeFn_mk,location,off_seam i a hi,
    ← add_assoc,project_add]

end Heat

end XY.Square
