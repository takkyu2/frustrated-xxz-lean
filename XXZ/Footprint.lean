module

public import XXZ.Packing

/-!
# The full local Hamiltonian around a patch and its restriction to a torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix

variable {L : ℕ} {X Y U E : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype E]

structure Graph (X E : Type) where
  site : E → X
  tip : E → X
  axis : E → Bool
  inj : Function.Injective fun e => (site e,axis e)

namespace Graph
variable (G : Graph X E)

def Interior (v : U ↪ X) : Prop :=
  ∀ u a, (∃ e, G.site e = v u ∧ G.axis e = a) ∧
    (∃ e, G.tip e = v u ∧ G.axis e = a)

def Lattice (f : X ↪ Cell) : Prop :=
  ∀ e, f (G.tip e) = f (G.site e) + step (G.axis e)

def Periodic (g : X ↪ Site L) : Prop :=
  ∀ e, g (G.tip e) = g (G.site e) + project L (step (G.axis e))

def onBox (g : X ↪ Site L) : E ↪ Site L × Bool where
  toFun e := (g (G.site e),G.axis e)
  inj' := fun _ _ h => G.inj (Prod.ext (g.injective (congrArg Prod.fst h)) (congrArg (@Prod.snd (Site L) Bool) h))

omit [Fintype X] [Fintype E] in
theorem copy (f : X ↪ Cell) (hf : G.Lattice f)
    (hi : Function.Injective (project L ∘ f)) (i : Site L) :
    G.Periodic (tr (reduction L f hi) i) := by
  intro e
  change i + project L (f (G.tip e)) = i + project L (f (G.site e)) + _
  rw [hf,project_add,add_assoc]

end Graph

def piece (t K μ : ℝ) (x y : X) : Op X :=
  (- (t:ℂ)) • (hop x y + hop y x) + (K:ℂ) • (hop x x * hop y y) -
    ((μ:ℂ)/4) • (hop x x + hop y y)

def localH (G : Graph X E) (t K μ : ℝ) : Op X :=
  ∑ e, piece t K μ (G.site e) (G.tip e)

def indexed (L : ℕ) (F : Site L → Site L → Op (Site L)) (e : Site L × Bool) :=
  F e.1 (e.1 + project L (step e.2))

theorem box_eq (L : ℕ) (t K μ : ℝ) :
    hamiltonian t K μ L = ∑ e, indexed L (piece t K μ) e := by
  have he (a : Bool) : ∑ x, hop (x + project L (step a)) (x + project L (step a)) =
      ∑ x : Site L, hop x x := Equiv.sum_comp (Equiv.addRight _) (fun x => hop x x)
  have hs : (∑ x : Site L, ∑ a, (hop x x + hop (x + project L (step a))
      (x + project L (step a)))) = (4:ℂ) • ∑ x : Site L, hop x x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib,he,Fintype.sum_bool]
    rw [show (4:ℂ) = 1+1+(1+1) by norm_num,add_smul,add_smul,one_smul]
  rw [Fintype.sum_prod_type]
  simp only [hamiltonian,interaction,densityBond,bond,hop_adj,indexed,piece,
    Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [hs,smul_smul,div_mul_cancel₀ _ (by norm_num)]
  simp only [Finset.sum_add_distrib,← Finset.smul_sum]
  abel

theorem extend_hop (g : X ↪ Y) (x y : X) :
    extendOp g (hop x y) = hop (g x) (g y) := by
  rw [← hop_word,extend_word,relabel_cons,relabel_cons,relabel_nil,hop_word]

theorem extend_piece (g : X ↪ Y) (t K μ : ℝ) (x y : X) :
    extendOp g (piece t K μ x y) = piece t K μ (g x) (g y) := by
  simp only [piece,extend_sub,extend_add,extend_smul,extend_mul,extend_hop]

theorem outside (v : U ↪ Y) (A : Op U) (t K μ : ℝ) (x y : Y)
    (hx : ∀ u, v u ≠ x) (hy : ∀ u, v u ≠ y) :
    Commute (piece t K μ x y) (extendOp v A) := by
  have he (i j : Y) (hi : ∀ u, v u ≠ i) (hj : ∀ u, v u ≠ j) :
      Commute (hop i j) (extendOp v A) := by
    rw [← hop_word]
    exact (extend_commutes _ _ _ (by intro u; simp [sites,hi u,hj u])).symm
  exact (((he _ _ hx hy).add_left (he _ _ hy hx)).smul_left _ |>.add_left
    (((he _ _ hx hx).mul_left (he _ _ hy hy)).smul_left _)).sub_left
      (((he _ _ hx hx).add_left (he _ _ hy hy)).smul_left _)

theorem split (G : Graph X E) (v : U ↪ X) (g : X ↪ Site L) (hv : G.Interior v)
    (hg : G.Periodic g) (t K μ : ℝ) (A : Op U) :
    Commute (surplus t K μ L - extendOp g (localH G t K μ)) (extendOp g (extendOp v A)) := by
  let S := Finset.univ.map (G.onBox g)
  let b := indexed L (piece t K μ)
  have hs : extendOp g (localH G t K μ) = ∑ e ∈ S, b e := by
    rw [localH,extend_sum,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e _
    rw [extend_piece,hg]
    rfl
  have hj : hamiltonian t K μ L = ∑ e ∈ S, b e + ∑ e ∈ Sᶜ, b e := by
    rw [box_eq,Finset.sum_add_sum_compl]
  rw [surplus,hs,hj,extend_comp,add_assoc,add_sub_cancel_left]
  apply Commute.add_left _ ((Commute.one_left _).smul_left _)
  apply Commute.sum_left
  rintro ⟨x,a⟩ he
  have hn := Finset.mem_compl.mp he
  apply outside
  · intro u hu
    obtain ⟨e,he,ha⟩ := (hv u a).1
    exact hn (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,Prod.ext
      ((congrArg g he).trans hu) ha⟩)
  · intro u hu
    obtain ⟨e,he,ha⟩ := (hv u a).2
    have hm := hg e
    rw [he,ha,show g (v u) = x + project L (step a) from hu] at hm
    exact hn (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,Prod.ext
      (add_right_cancel hm.symm) ha⟩)

end XY.Square.Instrument
