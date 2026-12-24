module

public import J1J2.SeamInfinite

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

variable {X r : Type}

def track (j : ℤ) : X ↪ X × ℤ := ⟨fun x => (x,j), fun _ _ h => congrArg Prod.fst h⟩

def reserve (j : ℤ) : Line r × ℤ ↪ Line r × Bool where
  toFun p := if p.2 = j then (p.1,false)
    else (((Encodable.encode (p.1.1,p.2):ℕ),p.1.2),true)
  inj' := by
    rintro ⟨⟨a,b⟩,t⟩ ⟨⟨c,d⟩,s⟩ h
    by_cases ht : t = j <;> by_cases hs : s = j <;>
      simp [ht,hs, Encodable.encode_injective.eq_iff] at h ⊢
    · exact h
    · exact ⟨⟨h.1.1,h.2⟩,h.1.2⟩

theorem seed {m : Table (Line r)} (hm : Valid m) (j : ℤ) :
    ∃ u : Table (Line r × ℤ), Valid u ∧ pull (track j) u = m := by
  refine ⟨pull (reserve j) (productState m m),(hm.product hm).restrict _,?_⟩
  rw [pull_comp,show (track (X:=Line r) j).trans (reserve j) = layer _ false by
    apply Function.Embedding.ext
    intro x
    exact ite_eq_left (rfl : (x,j).2 = j),product_layer hm hm]
  rfl

def toggle (j : ℤ) : X × ℤ ↪ (X × ℤ) × Bool :=
  ⟨fun p => (p,decide (p.2 = j)),fun _ _ h => congrArg Prod.fst h⟩

theorem garden {m : Table (Line r)} (hm : Valid m) (s : Finset ℤ) :
    ∃ u : Table (Line r × ℤ), Valid u ∧ ∀ j ∈ s, pull (track j) u = m := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu,_⟩ := seed hm 0
    exact ⟨u,hu,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨v,hv,hv'⟩ := seed hm j
    refine ⟨pull (toggle j) (productState u v),(hu.product hv).restrict _,?_⟩
    intro t ht
    rw [pull_comp,show (track (X:=Line r) t).trans (toggle j) =
        (track t).trans (layer _ (decide (t=j))) by rfl,
        ← pull_comp,product_layer hu hv]
    rcases mem_insert.mp ht with h'|h'
    · simpa [h'] using hv'
    have hn : t ≠ j := fun e => hj (e ▸ h')
    simpa [hn] using h t h'

theorem parallel [Fintype r] {m : Table (Line r)} (hm : Valid m) :
    ∃ u : Table (Line r × ℤ), Valid u ∧ ∀ j, pull (track j) u = m := by
  choose u hu hh using fun n : ℕ => garden hm (Icc (-(n:ℤ)) n)
  obtain ⟨v,_,p,hp,hlim⟩ := (table_compact _).tendsto_subseq (x:=u) (fun n => (hu n).mem)
  refine ⟨v,valid_closed.mem_of_tendsto hlim (Eventually.of_forall fun _ => hu _),?_⟩
  intro j
  have lim : Tendsto (fun n => pull (track j) (u (p n))) atTop (𝓝 (pull (track j) v)) :=
    (continuous_relabel (track j)).continuousAt.tendsto.comp hlim
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.tendsto_atTop.eventually (eventually_ge_atTop j.natAbs)] with n hn
  exact (hh _ j (mem_Icc.mpr (by omega))).symm

variable {Y : Type}

theorem pair_pull (g : X × Bool ↪ Y × Bool) (f : Bool → X ↪ Y) (d : Bool)
    (hs : ∀ x b, g (x,b) = (f b x,b != d))
    (m : Table X) (u : Table Y) (h : ∀ b, pull (f b) u = m) :
    pull g (productState u u) = productState m m := by
  have he (b : Bool) (w : Word (X × Bool)) :
      selectW (b != d) (relabel g w) = relabel (f b) (selectW b w) := by
    induction w with
    | nil => rfl
    | cons z w ih =>
      obtain ⟨⟨x,c⟩,a⟩ := z
      unfold selectW at *
      cases b <;> cases c <;> cases d <;> simpa [hs] using ih
  have hv (b : Bool) (w : Word (X × Bool)) :
      u (selectW (b != d) (relabel g w)) = m (selectW b w) := by
    rw [he]
    exact congrFun (h b) _
  funext w
  have hf := hv false w
  have ht := hv true w
  cases d <;> simp [productState] at hf ht ⊢ <;> rw [hf,ht]
  exact mul_comm _ _

end Seam

end FrustratedXXZ
