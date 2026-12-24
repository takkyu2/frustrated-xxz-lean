module

public import J1J2.Thermodynamic

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : U ↪ X}

/-- Predicate asserting that a finite graph embeds into the lattice along the two displacement vectors d. -/
def Located (d : Bool → Cell) (G : Instrument.Graph X E) (f : X ↪ Cell) :=
  ∀ e, f (G.tip e) = f (G.site e) + d (G.axis e)

structure Patch (G : Instrument.Graph X E) (D : Instrument.Graph X F) (f : X ↪ Cell) (v : U ↪ X) : Prop where
  nearest : G.Lattice f
  diagonal : Located diagStep D f
  full : G.Interior v
  corners : D.Interior v

def patchH (G : Instrument.Graph X E) (D : Instrument.Graph X F) (t K g : ℝ) :=
  localH G t K (2*K) + (g:ℂ) • localH D (-t) K (2*K)

theorem split_layer (d : Bool → Cell) (G : Instrument.Graph X E) (v : U ↪ X)
    (j : X ↪ Site L) (hv : G.Interior v)
    (hj : ∀ e, j (G.tip e) = j (G.site e) + project L (d (G.axis e)))
    (t K : ℝ) (A : Op U) :
    Commute (layerH L d t K - extendOp j (localH G t K (2*K)))
      (extendOp j (extendOp v A)) := by
  let S := Finset.univ.map (G.onBox j)
  let b (e : Site L × Bool) := piece t K (2*K) e.1 (e.1 + project L (d e.2))
  let c (_ : Site L × Bool) := ((K/4:ℝ):ℂ) • (1 : Op (Site L))
  have hs : extendOp j (localH G t K (2*K)) = ∑ e ∈ S, b e := by
    rw [localH,extend_sum,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e _
    rw [extend_piece,hj]
    rfl
  have he : layerH L d t K = (∑ e ∈ S, b e) + (∑ e ∈ Sᶜ, b e) + ∑ e, c e := by
    rw [Finset.sum_add_sum_compl,← Finset.sum_add_distrib,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [hs,he,extend_comp,add_assoc,add_sub_cancel_left]
  refine Commute.add_left ?_ (Commute.sum_left _ c _ (fun _ _ => (Commute.one_left _).smul_left _))
  apply Commute.sum_left
  rintro ⟨x,a⟩ hx
  have hn := Finset.mem_compl.mp hx
  apply outside
  · intro u hu
    obtain ⟨e,he',ha⟩ := (hv u a).1
    exact hn (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,Prod.ext
      ((congrArg j he').trans hu) ha⟩)
  · intro u hu
    obtain ⟨e,he',ha⟩ := (hv u a).2
    have hm := hj e
    rw [he',ha,show j (v u) = x + project L (d a) from hu] at hm
    exact hn (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,Prod.ext
      (add_right_cancel hm.symm) ha⟩)

theorem split_patch (h : Patch G D f v) (hi : Function.Injective (project L ∘ f))
    (z : Site L) (t K g : ℝ) (A : Op U) :
    Commute (residual t K g L - extendOp (tr (reduction L f hi) z) (patchH G D t K g))
      (extendOp (tr (reduction L f hi) z) (extendOp v A)) := by
  let j := tr (reduction L f hi) z
  have hs := split_layer step G v j h.full (G.copy f h.nearest hi z) t K A
  have hd : ∀ e, j (D.tip e) = j (D.site e) + project L (diagStep (D.axis e)) := by
    intro e
    change z + project L (f (D.tip e)) = z + project L (f (D.site e)) + _
    rw [h.diagonal e,project_add,add_assoc]
  have hc := split_layer diagStep D v j h.corners hd (-t) K A
  rw [residual,boxH,patchH,extend_add,extend_smul,sub_right_comm,add_sub_add_comm,← smul_sub]
  exact (hs.add_left (hc.smul_left _)).sub_left ((Commute.one_left _).smul_left _)

def Admissible (t K g : ℝ) (f : X ↪ Cell) (B : Op X) : Prop :=
  ∀ L, Even (L+3) → ∀ hi : Function.Injective (project L ∘ f),
    ∀ s, Separated (reduction L f hi) s →
      Lower (residual t K g L + ∑ i ∈ s, extendOp (tr (reduction L f hi) i) B)

theorem patch_test [Nonempty X] (hw : Minimizer t K g ω) (h : Patch G D f v)
    (B : Op U) {P : Op X} (ha : Admissible t K g f P) :
    0 ≤ readout ω f (dissipate (patchH G D t K g) (extendOp v B) P) := by
  obtain ⟨C,c,hc,he⟩ := complete B
  apply extract (C := extendOp v C) hc
  intro r hr
  apply FrustratedXXZ.packed_limit hw
  intro L hL hi s hs
  apply many (f := tr (reduction L f hi)) (F := P) _ hs
  · intro w hw'
    exact ha L hL hi w (fun i h' j k => hs _ (hw' h') _ (hw' k))
  intro i _
  exact enable _ _ _ _ _ _ _ hc hr he (split_patch h hi i _ _ _)

theorem allow_sources (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2)
    (hl : G.Lattice f) (a b : E → ℝ) :
    Admissible t K g f (forcing G ((1-2*g)*t) ((1-2*g)*K) a b) := by
  intro L hL hi s hs
  apply Lower.normalize
  intro ψ hm
  have hc : 0 ≤ 1-2*g := by linarith
  have he := expense (mul_nonneg hc ht) (mul_nonneg hc hk) G _ a b hs (G.copy f hl hi) ψ hm
  obtain ⟨φ,hφ,hh⟩ := gaussian hL ht hk hg hu hm
  rw [ev_add,Complex.add_re,residual,ev_sub,Complex.sub_re,ev_smul,ev_one,hm,
    Complex.ofReal_one,mul_one,Complex.ofReal_re,boxH_ev]
  linarith only [he,hh,box_lower hφ t K g]

theorem patch_variation [Nonempty X] (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hu : g ≤ 1/2) (hw : Minimizer t K g ω) (h : Patch G D f v)
    (B : Op U) (a b : E → ℝ) :
    0 ≤ readout ω f (variation (patchH G D t K g) (extendOp v B)
      (probe G ((1-2*g)*t) ((1-2*g)*K) a b) (bill ((1-2*g)*t) ((1-2*g)*K) a b)) := by
  apply infinitesimal
  intro r
  have he := patch_test hw h (wiggle B r)
    (allow_sources ht hk hg hu h.nearest (fun e => r*a e) (fun e => r*b e))
  rw [forcing_scale,wiggle,extend_add,extend_one,extend_smul] at he
  exact he

end FrustratedXXZ
