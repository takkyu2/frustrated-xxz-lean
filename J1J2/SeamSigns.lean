module

public import J1J2.SeamWord

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter


variable {X : Type} [Fintype X]

def flipAt (u : X) (b : Letter) (σ : Config X) :=
  match b with
  | z => σ
  | x => XY.toggle u σ
  | y => XY.toggle u σ

def sign (b : Letter) (v : Bool) : ℤ :=
  match b with
  | x => 1
  | y => if v then 1 else -1
  | z => if v then -1 else 1

theorem z_ket (u : X) (σ : Config X) :
    pauliZ u *ᵥ Trial.Double.ket σ = (sign z (σ u):ℂ) • Trial.Double.ket σ := by
  funext τ
  rw [pauliZ,sub_mulVec,one_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    number_action,Pi.smul_apply]
  by_cases h : τ=σ
  · subst τ
    cases h : σ u <;> norm_num [Trial.Double.ket,sign,h]
  simp [Trial.Double.ket,h]

theorem pulse_ket (u : X) (b : Letter) (σ : Config X) :
    pulse u b *ᵥ Trial.Double.ket σ =
      (sign b (σ u):ℂ) • Trial.Double.ket (flipAt u b σ) := by
  cases b
  · simp [pulse,x_ket,sign,flipAt]
  · rw [pulse,show skewY u = pauliZ u * pauliX u by rw [← yx,mul_assoc,x_square,mul_one],
      ← mulVec_mulVec,x_ket,z_ket,flipAt,show XY.toggle u σ u = !(σ u) by simp [XY.toggle]]
    cases σ u <;> rfl
  · exact z_ket _ _

def flipped : Signal X → Config X → Config X
  | [], σ => σ
  | (u,b)::w, σ => flipAt u b (flipped w σ)

def factor : Signal X → Config X → ℤ
  | [], _ => 1
  | (u,b)::w, σ => sign b (flipped w σ u) * factor w σ

theorem action (w : Signal X) (σ : Config X) : transmit w *ᵥ Trial.Double.ket σ =
    (factor w σ : ℂ) • Trial.Double.ket (flipped w σ) := by
  induction w with
  | nil => simp [transmit,factor,flipped]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [transmit,← mulVec_mulVec,ih,mulVec_smul,pulse_ket,smul_smul,factor,flipped,
      Int.cast_mul,mul_comm]

theorem entry (w : Signal X) (σ τ : Config X) :
    transmit w τ σ = if τ = flipped w σ then (factor w σ : ℂ) else 0 := by
  have he := congrFun (action w σ) τ
  simpa [Matrix.mulVec,dotProduct,Trial.Double.ket] using he

abbrev Strand := Signal Row

def restrictCol (k : Fin 2) (w : Signal Panel) : Strand :=
  w.filterMap fun p => if p.1.1 = k then some (p.1.2,p.2) else none

def reshape (w : Signal Panel) (σ : Labels Row 2) : Labels Row 2 :=
  fun i => flipped (restrictCol i w) (σ i)

theorem reshape_ok (w : Signal Panel) (σ : Labels Row 2) :
    flipped w (coords σ) = coords (reshape w σ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨⟨k,i⟩,b⟩ := a
    rw [flipped,ih]
    funext p
    obtain ⟨l,j⟩ := p
    change flipAt (k,i) b (coords (reshape w σ)) (l,j) =
      flipped (restrictCol l (((k,i),b)::w)) (σ l) j
    by_cases h : k = l
    · subst l
      cases b <;> simp [flipAt,XY.toggle,Function.update_apply,restrictCol,flipped,coords,reshape]
    cases b <;> simp [flipAt,XY.toggle,Ne.symm h,h,restrictCol,coords,reshape]

theorem factors (w : Signal Panel) (σ : Labels Row 2) :
    factor w (coords σ) =
      factor (restrictCol 0 w) (σ 0) * factor (restrictCol 1 w) (σ 1) := by
  induction w with
  | nil => simp [factor,restrictCol]
  | cons a w ih =>
    obtain ⟨⟨k,i⟩,b⟩ := a
    rw [factor,ih,reshape_ok]
    fin_cases k <;> simp [coords,reshape,restrictCol,factor] <;> ring


end Seam

end FrustratedXXZ
