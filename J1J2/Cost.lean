module

public import J1J2.Patch

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : U ↪ X}

theorem diagonal_ne (a : Bool) : diagStep a ≠ 0 := by
  cases a <;> simp [diagStep,step,Prod.ext_iff]

theorem x_negative (h : TI ω) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (u : X → ℝ) {i j : X} (hne : i ≠ j) :
    readout ω f (osc (mode spinX u) (piece (-t) K (2*K) i j)) ≤
      (2*t+K)/2*((u i)^2+(u j)^2) := by
  have hs := angle_bound t K (u i) (-u j) (-readout ω f (skewY i * skewY j))
    _ ht hk (by rw [abs_neg]; exact skew_bound h f i j) (z_bound h f i j)
  rw [osc_x _ _ _ hne,readout,moment_add,Complex.add_re,moment_smul,moment_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold readout at hs
  linarith only [hs]

theorem z_negative (h : TI ω) (ht : 0 ≤ t) (K μ : ℝ) (u : X → ℝ) (i j : X) :
    readout ω f (osc (mode spinZ u) (piece (-t) K μ i j)) ≤ 4*t*((u i)^2+(u j)^2) := by
  have hh (a b : X) : -1 ≤ (moment (pull f ω) (hop a b)).re := by
    rw [← hop_word,(h.1.valid.rep f).word,pull_apply]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.1.bound _))).1
  rw [osc_z,readout,moment_smul,Complex.re_ofReal_mul,moment_add,Complex.add_re]
  have hm := mul_le_mul_of_nonpos_left (add_le_add (hh i j) (hh j i))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg (u i - u j)))
  linarith only [hm,mul_nonneg ht (sq_nonneg (u i + u j))]

theorem diagonal_bound {A : Op X} (u : X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : Located diagStep G f)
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
    exact diagonal_ne _ (left_eq_add.mp hx)
  rw [osc_local,readout,moment_sum,Complex.re_sum]
  refine le_trans (Finset.sum_le_sum (fun i _ => h _ _ (hn i))) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hs : ∑ i, (u (G.site i))^2 ≤ 2*∑ j, (u j)^2 := ends s u
  have he : ∑ i, (u (G.tip i))^2 ≤ 2*∑ j, (u j)^2 := ends e u
  linarith [mul_le_mul_of_nonneg_left (add_le_add hs he) hc]

theorem diagonal_budget (q : Bool) (hg : Located diagStep G f) (h : TI ω) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (r : X → ℝ) :
    readout ω f (osc (mode (spin q f) r) (localH G (-t) K (2*K))) ≤
      strength q t K * ∑ i, (r i)^2 := by
  cases q
  · have he := diagonal_bound r (c := (2*t+K)/2) (by positivity) hg
      (fun _ _ hne => x_negative h ht hk r hne)
    rwa [show 4*((2*t+K)/2) = strength false t K by simp only [strength,ite_false,Bool.false_eq_true]; ring] at he
  · let w i := r i * stagger (f i)
    have he : mode (spin true f) r = mode spinZ w := by
      simp only [Instrument.mode,Instrument.spin,ite_true,smul_smul,w,Complex.ofReal_mul]
    have hw (i) : w i ^ 2 = (r i)^2 := by unfold w; rw [mul_pow, sq (stagger _),stagger_unit, mul_one]
    rw [he]
    have hx := diagonal_bound w (c := 4*t) (by positivity) hg
      (fun i j _ => z_negative h ht K (2*K) w i j)
    simp only [hw,show 4*(4*t) = strength true t K by simp only [strength,ite_true]; ring] at hx
    exact hx

theorem osc_both (A H J : Op X) (g : ℝ) :
    osc A (H + (g:ℂ) • J) = osc A H + (g:ℂ) • osc A J := by
  simp only [osc,ad_linear,ad_smul,neg_add,smul_neg]

omit [Fintype U] in
theorem cost (q : Bool) (h : Patch G D f v) (hw : TI ω) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (r : X → ℝ) :
    readout ω f (osc (mode (spin q f) r) (patchH G D t K g)) ≤
      (1+g)*strength q t K * ∑ i, (r i)^2 := by
  have ha := graph_budget q h.nearest hw ht hk r
  have hb := mul_le_mul_of_nonneg_left (diagonal_budget q h.diagonal hw ht hk r) hg
  unfold readout at ha hb ⊢
  rw [patchH,osc_both,moment_add,moment_smul,Complex.add_re,Complex.re_ofReal_mul]
  linarith only [ha,hb]

theorem patch_response [Nonempty X] (q : Bool) (h : Patch G D f v)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2) (hw : Minimizer t K g ω)
    (u : U → ℝ) (w : E → ℝ) :
    4 * readout ω f (mode (spin q f) (spread v u) *
        response q G f ((1-2*g)*t) ((1-2*g)*K) w) ≤
      (1+g)*strength q t K * (∑ i, (u i)^2) +
        weight q ((1-2*g)*t) ((1-2*g)*K) * (∑ e, (w e)^2) := by
  have he := patch_variation ht hk hg hu hw h (mode (spin q (v.trans f)) u)
    (horizontal q w) (vertical q G f w)
  rw [response_eq q h.nearest,bill_eq,extend_mode _ _ _ _ (extend_spin _ _ _)] at he
  have ho := observe hw.1 (response_adj ..) (mode_adj (spin_adj q f) _) he
  have hh := cost q h hw.1 ht hk hg (spread v u)
  rw [spread_square] at hh
  linarith only [ho,hh]

end FrustratedXXZ
