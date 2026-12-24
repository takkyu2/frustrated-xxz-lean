module

public import XXZ.Commutators

/-!
# Local oscillator strength, including all repulsive couplings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {X E : Type} [Fintype X] [Fintype E] {ω : State} {t K : ℝ} {f : X ↪ Cell}
  {G : Graph X E}

theorem readout_one (h : TI ω) (f : X ↪ Cell) : readout ω f 1 = 1 := by
  rw [readout,← wordOp_nil,(h.1.valid.rep f).word,pull_apply,relabel_nil,h.1.valid.unit,
    Complex.one_re]

theorem readout_hop (h : TI ω) (f : X ↪ Cell) (i j : X) :
    readout ω f (hop i j) = (corr ω (f i) (f j)).re := by
  rw [readout,← hop_word,(h.1.valid.rep f).word]
  rfl

theorem skew_square (i : X) : (skewY i)ᴴ * skewY i = ((1/4:ℝ):ℂ) • (1:Op X) := by
  simp only [skewY,conjTranspose_smul,conjTranspose_sub,Complex.star_def,Complex.conj_ofReal,
    ladder_adj,Bool.not_true,Bool.not_false,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,ladder_nilpotent,
    eq_sub_of_add_eq (anti_commute i)]
  unfold hop
  push_cast
  module

theorem skew_bound (h : TI ω) (f : X ↪ Cell) (i j : X) :
    |readout ω f (skewY i * skewY j)| ≤ 1/4 := by
  have he (u : ℝ) := Gram.compare_op (h.1.valid.rep f) (skewY i) (skewY j) 1 u
  have ha : (skewY i)ᴴ = -skewY i := by simp [skewY,conjTranspose_smul,ladder_adj,← smul_neg]
  have hv : moment (pull f ω) 1 = 1 := by
    rw [← wordOp_nil,(h.1.valid.rep f).word,pull_apply,relabel_nil,h.1.valid.unit]
  have hm (A : Op X) : moment (pull f ω) (-A) = -moment (pull f ω) A := by
    rw [← neg_one_smul ℂ A,moment_smul,neg_one_mul]
  simp only [skew_square] at he
  simp only [ha,neg_mul,hm,Complex.neg_re,moment_smul,hv,
    mul_one,Complex.ofReal_re] at he
  rw [readout,abs_le]
  constructor <;> linarith [he 1,he (-1)]

theorem z_bound (h : TI ω) (f : X ↪ Cell) (i j : X) :
    |readout ω f (spinZ i * spinZ j)| ≤ 1/4 := by
  have he := checker_bound h (f i) (f j)
  rw [checker_formula h,abs_mul,abs_mul,stagger_abs,stagger_abs,one_mul,one_mul] at he
  rwa [readout,spinZ_pair h]

theorem angle_bound (t K a b x y : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    (-2*t*(a^2+b^2)-2*K*a*b)*x + (-K*(a^2+b^2)-4*t*a*b)*y ≤ (2*t+K)/2*(a^2+b^2) := by
  have hp (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      |-(r*(a^2+b^2)) - 2*s*a*b| ≤ (r+s)*(a^2+b^2) := by
    rw [abs_le]
    constructor <;> linarith only [mul_nonneg hs (sq_nonneg (a-b)),
      mul_nonneg hs (sq_nonneg (a+b)),mul_nonneg hr (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have h1 := mul_le_mul (hp (2*t) K (by positivity) hk) hx (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (hp K (2*t) hk (by positivity)) hy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1 h2
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]

theorem x_osc_bound (h : TI ω) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (u : X → ℝ) {i j : X} (hne : i ≠ j) :
    readout ω f (osc (mode spinX u) (piece t K (2*K) i j)) ≤
      (2*t+K)/2*((u i)^2+(u j)^2) := by
  rw [osc_x _ _ _ hne,readout,moment_add,Complex.add_re,moment_smul,moment_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact angle_bound _ _ _ _ _ _ ht hk (skew_bound h f i j) (z_bound h f i j)

theorem z_osc_bound (h : TI ω) (ht : 0 ≤ t) (K μ : ℝ) (u : X → ℝ) (i j : X) :
    readout ω f (osc (mode spinZ u) (piece t K μ i j)) ≤ 4*t*((u i)^2+(u j)^2) := by
  have hh (a b : X) : (moment (pull f ω) (hop a b)).re ≤ 1 := by
    rw [← hop_word,(h.1.valid.rep f).word,pull_apply]
    exact (Complex.re_le_norm _).trans (h.1.bound _)
  rw [osc_z,readout,moment_smul,Complex.re_ofReal_mul,moment_add,Complex.add_re]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (hh _ _) (hh _ _)) (by positivity)) ?_
  linarith only [mul_nonneg ht (sq_nonneg (u i + u j))]

theorem ends (z : E ↪ X × Bool) (u : X → ℝ) :
    ∑ e, (u (z e).1)^2 ≤ 2*∑ i, (u i)^2 := by
  let val (p : X × Bool) := (u p.1)^2
  have he : ∑ p, val p = 2*∑ i, (u i)^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_bool,two_mul]
  rw [← he]
  exact le_trans (le_of_eq (Finset.sum_map (Finset.univ : Finset E) z val).symm)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

theorem graph_bound {A : Op X} (u : X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : G.Lattice f)
    (h : ∀ (i j : X), i ≠ j → readout ω f (osc A (piece t K (2*K) i j)) ≤
      c*((u i)^2+(u j)^2)) :
    readout ω f (osc A (localH G t K (2*K))) ≤ 4*c*∑ i, (u i)^2 := by
  let s : E ↪ X × Bool := ⟨_,G.inj⟩
  let e : E ↪ X × Bool := ⟨fun i => (G.tip i,G.axis i),by
    intro i j h
    have ha : G.axis i = G.axis j := congrArg Prod.snd h
    have hb : G.tip i = G.tip j := congrArg Prod.fst h
    have he := congrArg f hb
    rw [hg,hg,ha] at he
    exact G.inj (Prod.ext (f.injective (add_right_cancel he)) ha)⟩
  have hn (i : E) : G.site i ≠ G.tip i := by
    intro hj
    have hx := hg i
    rw [hj] at hx
    exact step_ne _ (left_eq_add.mp hx).symm
  rw [osc_local,readout,moment_sum,Complex.re_sum]
  refine le_trans (Finset.sum_le_sum (fun i _ => h _ _ (hn i))) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hs : ∑ i, (u (G.site i))^2 ≤ 2*∑ j, (u j)^2 := ends s u
  have he : ∑ i, (u (G.tip i))^2 ≤ 2*∑ j, (u j)^2 := ends e u
  linarith [mul_le_mul_of_nonneg_left (add_le_add hs he) hc]

end XY.Square.Instrument
