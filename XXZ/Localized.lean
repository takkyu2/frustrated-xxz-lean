module

public import XXZ.BulkTrial

/-!
# Localization of arbitrary transverse and longitudinal bond sources
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix Mirror
variable {L : ℕ} {X Y U E : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype E]
  {t K μ : ℝ} {ω : State} {f : X ↪ Cell} {G : Graph X E} {v : U ↪ X}

def spinX (x : X) : Op X := ((1/2:ℝ):ℂ) • (ladder x true + ladder x false)

theorem spinX_re (ψ : Wave X) (x : X) : (ev ψ (spinX x)).re = px ψ x := by
  have he := ev_adjoint ψ (ladder x true)
  rw [ladder_adj,Bool.not_true] at he
  rw [spinX,ev_smul,ev_add,he,Complex.re_ofReal_mul,Complex.add_re,Complex.conj_re,px]
  ring

theorem extend_ladder (g : X ↪ Y) (i : X) (b : Bool) :
    extendOp g (ladder i b) = ladder (g i) b := by
  simpa only [wordOp_cons,wordOp_nil,mul_one,relabel_cons,relabel_nil] using
    extend_word g [(i,b)]

theorem extend_x (g : X ↪ Y) (i : X) : extendOp g (spinX i) = spinX (g i) := by
  simp only [spinX,extend_smul,extend_add,extend_ladder]

theorem extend_z (g : X ↪ Y) (i : X) : extendOp g (spinZ i) = spinZ (g i) := by
  simp only [spinZ,extend_sub,extend_hop,extend_smul,extend_one]

def drive (t K a b : ℝ) (i j : X) : Op X :=
  ((t*a^2 + K/2*b^2:ℝ):ℂ) • (1 : Op X) -
    (((2*t*a:ℝ):ℂ) • (spinX i - spinX j) + ((K*b:ℝ):ℂ) • (spinZ i + spinZ j))

theorem drive_extend (g : X ↪ Y) (t K a b : ℝ) (i j : X) :
    extendOp g (drive t K a b i j) = drive t K a b (g i) (g j) := by
  simp only [drive,extend_sub,extend_add,extend_smul,extend_one,extend_x,extend_z]

theorem drive_le (ht : 0 ≤ t) (hk : 0 ≤ K) (a b : ℝ) (i j : X)
    (ψ : Wave X) (hm : mass ψ = 1) :
    -(ev ψ (drive t K a b i j)).re ≤ fee t K ψ i j := by
  simp only [drive,ev_add,ev_sub,ev_smul,ev_one,hm,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,spinX_re,fee,qz]
  linarith only [mul_nonneg ht (sq_nonneg (a - (px ψ i - px ψ j))),
    mul_nonneg hk (sq_nonneg (b - ((ev ψ (spinZ i)).re + (ev ψ (spinZ j)).re)))]

def forcing (G : Graph X E) (t K : ℝ) (a b : E → ℝ) :=
  ∑ e, drive t K (a e) (b e) (G.site e) (G.tip e)

omit [Fintype X] [Fintype E] in
theorem placed (G : Graph X E) (g : X ↪ Site L) {s : Finset (Site L)}
    (hs : Separated g s) :
    Function.Injective (fun p : s × E => G.onBox (tr g p.1.val) p.2) := by
  rintro ⟨⟨i,hi⟩,e⟩ ⟨⟨j,hj⟩,w⟩ h
  by_cases hn : i = j
  · subst j
    have : e = w := (G.onBox (tr g i)).injective h
    subst w
    rfl
  exact (hs i hi j hj hn (G.site e) (G.site w) (congrArg Prod.fst h)).elim

theorem expense (ht : 0 ≤ t) (hk : 0 ≤ K) (G : Graph X E) (g : X ↪ Site L)
    (a b : E → ℝ) {s : Finset (Site L)} (hs : Separated g s)
    (hg : ∀ i, G.Periodic (tr g i)) (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    -(ev ψ (∑ i ∈ s, extendOp (tr g i) (forcing G t K a b))).re ≤
      Mirror.total (fee t K) ψ := by
  let z : s × E ↪ Site L × Bool := ⟨_,placed G g hs⟩
  let val (e : Site L × Bool) := fee t K ψ e.1 (e.1 + project L (step e.2))
  have hu : ∑ e, val e = Mirror.total (fee t K) ψ := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl
  rw [← hu]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map z)) (fun e _ _ => by unfold val fee; positivity))
  rw [Finset.sum_map,Fintype.sum_prod_type,ev_sum,Complex.re_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro i _
  rw [forcing,extend_sum,ev_sum,Complex.re_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [drive_extend]
  have he := drive_le ht hk (a e) (b e) (tr g i.val (G.site e)) (tr g i.val (G.tip e)) ψ hm
  rw [hg i.val e] at he
  rw [hg i.val e]
  exact he

theorem allowed (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : G.Lattice f) (a b : E → ℝ) :
    Allowed t K (2*K) f (forcing G t K a b) := by
  intro L hL hi s hs
  apply Lower.normalize
  intro ψ hm
  have he := expense ht hk G _ a b hs (G.copy f hg hi) ψ hm
  have h := gaussian ht hk hL hm
  rw [ev_add,Complex.add_re,surplus,ev_add,Complex.add_re,ev_smul,ev_one,hm,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  unfold energy at h
  linarith

end XY.Square.Instrument
