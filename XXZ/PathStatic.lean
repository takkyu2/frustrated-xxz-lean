module

public import XXZ.Balance

/-!
# Arbitrary static hopping and density offsets in the open plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}


variable {V U : State → ℝ}

theorem diff_size (h : Minimizes t K μ ω) (d : Bool) (x y : Cell) :
    size t K μ ω (diff d x y) = 2 - 2 * dot t K μ ω (exciter d x) (exciter d y) := by
  have hx := size_exciter h d x
  have hy := size_exciter h d y
  unfold size at *
  rw [diff,dot_sub,dot_diff,dot_diff,hx,hy,dot_sym h (drive d y).patch (drive d x).patch]
  ring

theorem pairCost_eq (h : Minimizes t K μ ω) {x y : Cell} (hxy : x ≠ y) :
    pairCost t K μ ω x y = 4 - 8 * pair ω x y := by
  have he : ω [(x,false),(y,true)] = conj (ω [(x,true),(y,false)]) := by
    have hd : Disjoint (sites [(x,false)]) (sites [(y,true)]) := by simp [sites,hxy]
    exact (h.1.1.valid.swap hd).trans (h.1.1.valid.conj [(x,true),(y,false)])
  rw [pairCost,diff_size h,diff_size h,excite_dot h]
  have ha : star (exciter false x) = -exciter false x := (drive false x).adj
  rw [dot,ha,neg_mul,map_neg]
  simp only [exciter,Bool.false_eq_true,ite_false,sub_mul,mul_sub,map_sub,read_letters h,
    he,Complex.add_re,Complex.conj_re,pair]
  ring

def Testable (t K μ : ℝ) (V : State → ℝ) :=
  ∃ a c : ℝ, Ready t K μ (fun ω => V ω + densityEnergy a 0 c ω)

namespace Testable

theorem of_ready (h : Ready t K μ V) : Testable t K μ V :=
  ⟨0,0,h.equal fun _ _ => by simp [densityEnergy]⟩

theorem equal (h : Testable t K μ V) (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) :
    Testable t K μ U := by
  obtain ⟨a,c,h⟩ := h
  exact ⟨a,c,h.equal fun ω hω => by rw [he _ hω]⟩

theorem add (h : Testable t K μ V) (k : Testable t K μ U) :
    Testable t K μ (fun ω => V ω + U ω) := by
  obtain ⟨a,c,h⟩ := h
  obtain ⟨b,d,k⟩ := k
  exact ⟨a+b,c+d,(h.add k).equal fun _ _ => by simp only [densityEnergy]; ring⟩

theorem scale (h : Testable t K μ V) (ha : 0 ≤ a) :
    Testable t K μ (fun ω => a * V ω) := by
  obtain ⟨b,c,h⟩ := h
  exact ⟨a*b,a*c,(h.scale ha).equal fun _ _ => by simp only [densityEnergy]; ring⟩

theorem sum {ι : Type} {F : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Testable t K μ (F i)) : Testable t K μ (fun ω => ∑ i ∈ s, F i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using of_ready (Ready.constant t K μ 0)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem hopping (t K μ : ℝ) : Testable t K μ (fun ω => -8 * coherence ω) :=
  ⟨-4,0,(Ready.constant _ _ _ 0).equal fun _ _ => by rw [energy_formula]; ring⟩

theorem density (t K μ : ℝ) : Testable t K μ (fun ω => -rho ω) :=
  ⟨0,-1,(Ready.constant _ _ _ 0).equal fun _ _ => by rw [energy_formula]; ring⟩

end Testable

end XY.Square.Pulse
