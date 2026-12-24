module

public import XXZ.NoSingle
public import XXZ.Residue

/-!
# Simultaneous local approximations to all translates on a fixed patch
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}

abbrev Waves (a : Series t K μ η) := ∀ i, Wave (Site (a.p i).L)

def located (q : Box t K μ) (A : Spot) (x : Cell) := act q A (project q.L x)

structure LocalSeq (a : Series t K μ η) (x : Cell) (v : Waves a) : Prop where
  near : ∀ ε : ℝ, 0 < ε → ∃ B : Spot, Pulse.PatchOp B ∧
    ∀ᶠ i in atTop, mass (v i - located (a.p i) B x) < ε

structure Shadow (a : Series t K μ η) (A : Spot) (x : Cell) (C : ℝ) (v : Waves a)
    : Prop extends LocalSeq a x v where
  bound : ∀ i, mass (v i) ≤ C
  zero : Tendsto (fun i => (ev (v i) (a.p i).H).re) atTop (𝓝 0)
  reads : Tendsto (fun i => (br (located (a.p i) A x) (v i)).re)
    atTop (𝓝 (residue t K μ A η))

theorem located_sub (q : Box t K μ) (A B : Spot) (x : Cell) :
    located q (A-B) x = located q A x - located q B x := sub_mulVec _ _ _

theorem shadow_fit (a : Series t K μ η) (hw : Minimizes t K μ η) (ha : Pulse.PatchOp A)
    (hf : Approaches t K μ η A F) (hc : 2 * residue t K μ A η < C) (x : κ → Cell) :
    ∃ b : Series t K μ η, ∃ v : κ → Waves b, ∀ j, Shadow b A (x j) C (v j) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hf.bound C hc)
  let s (n : ℕ) := n+k
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  let u (j : κ) (n i : ℕ) := located (a.p i) (F (s n)) (x j)
  have hp (n) : ∀ᶠ i in atTop, ∀ j, mass (u j n i) ≤ C ∧ ∀ l ≤ n,
      mass (u j n i - located (a.p i) (F l) (x j)) <
        Pulse.size t K μ η (F (s n) - F l) + 1/((n:ℝ)+1) := by
    refine eventually_all.mpr fun j => Eventually.and ?_ ?_
    · exact (a.mass hw (hf.patch (s n)) (fun i => project (a.p i).L (x j))).eventually
        (ge_mem_nhds (hk (s n) (Nat.le_add_left _ _)))
    have hv (l) : ∀ᶠ i in atTop, mass (u j n i - located (a.p i) (F l) (x j)) <
        Pulse.size t K μ η (F (s n) - F l) + 1/((n:ℝ)+1) := by
      have he := a.mass hw ((hf.patch (s n)).sub (hf.patch l))
        (fun i => project (a.p i).L (x j))
      have hz : 0 < 1/((n:ℝ)+1) := by positivity
      filter_upwards [he.eventually (gt_mem_nhds (lt_add_of_pos_right _ hz))] with i hi
      rw [show u j n i = located (a.p i) (F (s n)) (x j) from rfl,← located_sub]
      exact hi
    filter_upwards [eventually_all_finite (Set.finite_Iic n) |>.mpr (fun l _ => hv l)] with i hi
    exact fun l hl => hi l hl
  obtain ⟨g,hg,hu,he,hb⟩ := diag_choice hp
    (fun j n => a.charge hw (hf.patch (s n)) (fun i => project (a.p i).L (x j)))
    (fun j n => a.overlap hw ha (hf.patch (s n)) (fun i => project (a.p i).L (x j)))
  refine ⟨a.along hg,fun j n => u j n (g n),fun j => ⟨⟨?_⟩,fun n => (hu n j).1,
    tendsto_diag (he j) (hf.zero.comp hs),tendsto_diag (hb j) (hf.reads.comp hs)⟩⟩
  intro ε hε
  obtain ⟨l,hl⟩ := hf.near _ (half_pos hε)
  refine ⟨F l,hf.patch l,?_⟩
  filter_upwards [eventually_ge_atTop l,hs.eventually hl,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with n hn h1 h2
  exact ((hu n j).2 l hn).trans ((add_lt_add h1 h2).trans_eq (add_halves _))


end XY.Square.Selection
