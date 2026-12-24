module

public import J1J2.SeamPressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel


variable {X : Type} [Fintype X] {m v : Table X}

theorem tensor_rep (hm : Rep m) (hv : Rep v) : Rep (productState m v) := by
  obtain ⟨ψ,rfl⟩ := hm
  obtain ⟨φ,rfl⟩ := hv
  have he : productState (family ψ) (family φ) =
      family (fun p : Config X × Config X => tensorWave (ψ p.1) (φ p.2)) := by
    funext w
    simp only [family,Fintype.sum_prod_type,Finset.sum_apply,tensor_moments,productState,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  exact rep_family _

theorem missing (hm : Rep m) (hv : Rep v) (hr : Rep (m-v)) :
    Rep (productState m m - productState v v) := by
  have he : productState m m - productState v v =
      productState (m-v) m + productState v (m-v) := by
    funext w
    simp only [productState,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  exact (tensor_rep hr hm).add (tensor_rep hv hr)

theorem sub_value (m v : Table X) (A : Op X) :
    moment (m-v) A = moment m A - moment v A := by
  simp only [moment,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem rep_bound (hm : Rep m) {A : Op X} (ha : IsGate A) :
    |(moment m A).re| ≤ (m []).re := by
  obtain ⟨ψ,rfl⟩ := hm
  rw [moment_family,family_empty,Complex.ofReal_re]
  exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => (ev_bound _ _).trans (by rw [act_norm ha]; linarith)))

theorem missing_bound (hm : Rep m) (hv : Rep v) (hr : Rep (m-v))
    {Y : Type} [Fintype Y] (f : Y ↪ X × Bool) {B A : Op Y} (hb : IsGate B)
    (ha : IsGate A) : |(moment (basisChange (pull f (productState m m)) B) A).re -
      (moment (basisChange (pull f (productState v v)) B) A).re| ≤
      ((productState m m - productState v v) []).re := by
  have hd : Rep (pull f (productState m m) - pull f (productState v v)) :=
    (missing hm hv hr).restrict f
  rw [basisChange_moment,basisChange_moment,← Complex.sub_re,← sub_value]
  exact rep_bound hd ((hb.adj.mul ha).mul hb)

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
variable {T : k → Config Row → Strip.Mat d} {ρ : Strip.Mat d} {a : ℝ} {q : k}

attribute [-instance] XY.Square.Selection.outcomeFintype

def live (T : k → Config Row → Strip.Mat d) (ρ : Strip.Mat d) (q : k) : Table Panel :=
  table coords (Strip.density (Strip.chain T 2 (fun _ => q)) ρ)

set_option maxHeartbeats 600000 in
theorem protected_bound (h : Strip.Protected T ρ ρ q a) (hd : ρ.PosSemidef)
    (ht : ρ.trace = 1) {U : Op Bool} (hu : IsGate U) {A : Op Patch} (ha : IsGate A) :
    |(moment (joined (finite T ρ 2) U) A).re - (moment (joined (live T ρ q) U) A).re| ≤
      1-a^4 := by
  have hm := finite_state h.toFlow hd ht 2
  have hv : Rep (live T ρ q) := represented _ (Strip.density_positive _ hd)
  have hr : Rep (finite T ρ 2-live T ρ q) := by
    have he := represented (coords (r:=Row) (n:=2))
      (Strip.remainder_positive (Strip.chain T 2) hd (fun _ => q))
    convert he using 1
    funext w
    simp only [finite, live, table, value, Pi.sub_apply, Matrix.sub_apply,
      Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  apply (missing_bound (ensemble_family hm) hv hr includePatch (coat_unit hu) ha).trans
  change ((finite T ρ 2 [] * finite T ρ 2 [] - live T ρ q [] * live T ρ q []) : ℂ).re ≤ _
  have hl := (h.chain 2).probability hd
  rw [ht,mul_one,← Strip.density_trace] at hl
  rw [ensemble_empty hm,live,empty,one_mul,Complex.sub_re,Complex.one_re,← Complex.ofReal_mul,
    Complex.ofReal_re,sub_le_sub_iff_left]
  exact (show a^4=a^2*a^2 by ring).le.trans (mul_self_le_mul_self (sq_nonneg a) hl)

variable {A B : Table Patch} {K g δ : ℝ}

def Loss (A B : Table Patch) (δ : ℝ) : Prop :=
  ∀ {S : Op Patch}, IsGate S → |(moment A S).re - (moment B S).re| ≤ δ

theorem Loss.link_le (h : Loss A B δ) (hk : 0 ≤ K)
    (i j : Patch) (t : ℝ) (he : t = 1/2 ∨ t = -(1/2)) :
    link A t K i j ≤ link B t K i j + (2+K)*δ := by
  have hx (x : Patch) : IsGate (pauliX x) := by rw [IsGate,x_adj,x_square]
  have hy (x : Patch) : IsGate (skewY x) := by rw [IsGate,y_adj,neg_mul,y_square,neg_neg]
  have hz (x : Patch) : IsGate (pauliZ x) := by rw [IsGate,z_adj,z_square]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (h ((hx i).mul (hx j)))).2 hk
  obtain ⟨hyl,hyu⟩ := abs_le.mp (h ((hy i).mul (hy j)))
  obtain ⟨hzl,hzu⟩ := abs_le.mp (h ((hz i).mul (hz j)))
  unfold link
  rcases he with rfl|rfl <;> linarith only [h₁,hyl,hyu,hzl,hzu]

theorem Loss.row_le (h : Loss A B δ) (hk : 0 ≤ K) (hg : 0 ≤ g) (i : Row) :
    row A K g i ≤ row B K g i + 2*(1+g)*(2+K)*δ := by
  have h₁ a b := h.link_le hk (face i a) (face i b) _ (Or.inl rfl)
  have h₂ a b := mul_le_mul_of_nonneg_left (h.link_le hk (face i a) (face i b) _ (Or.inr rfl)) hg
  unfold row
  linarith only [h₁ (0,0) (1,0),h₁ (0,0) (0,1),h₂ (0,0) (1,1),h₂ (0,1) (1,0)]

theorem safe {ω : State} (hw : Minimizer (1/2) K g ω) (hk : 0 ≤ K) (hg : 0 ≤ g)
    (h : Strip.Protected T ρ ρ q a) (hd : ρ.PosSemidef) (ht : ρ.trace = 1)
    {U : Op Bool} (hu : IsGate U) :
    -(∑ i, row (joined (live T ρ q) U) K g i)/32 - (1+g)*(2+K)*(1-a^4)/4 ≤
      2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  have hl : Loss (joined (finite T ρ 2) U) (joined (live T ρ q) U) (1-a^4) :=
    fun ha => protected_bound h hd ht hu ha
  have hs := sum_le_sum (s:=univ) (fun i _ => hl.row_le hk hg i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  apply le_trans _ (lower hw h.toFlow hd ht hu)
  linarith only [hs]

end Seam

end FrustratedXXZ
