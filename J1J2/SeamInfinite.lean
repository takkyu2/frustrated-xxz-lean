module

public import J1J2.SeamSection

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

variable {r : Type}

abbrev Line (r : Type) := ℤ × r

def place (x : ℤ) (n : ℕ) : Slice r n ↪ Line r where
  toFun a := (x+a.1.val,a.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp at h
    exact Prod.ext (Fin.ext h.1) h.2

def clip (N : ℕ) (p : Line r) : Slice r (2*N+1) :=
  (⟨min (p.1+N).toNat (2*N),by omega⟩,p.2)

theorem clip_place (x : ℤ) (n N : ℕ) (h : x.natAbs+n ≤ N) :
    ∃ i : Bath.Starts (2*N+1) n, clip (r:=r) N ∘ place x n = sectionAt i := by
  refine ⟨⟨(x+N).toNat,by omega⟩,?_⟩
  funext a
  refine Prod.ext (Fin.ext ?_) rfl
  change min (x+a.1.val+N).toNat (2*N) = (x+N).toNat + a.1.val
  omega

theorem cover {X : Type} [Fintype X] (f : X ↪ Line r) :
    ∃ (N : ℕ) (q : X ↪ Slice r (2*N+1)), q.trans (place (-(N:ℤ)) (2*N+1)) = f := by
  let N := ∑ x, (f x).1.natAbs
  have e (x) : place (-(N:ℤ)) _ (clip N (f x)) = f x := by
    have h : (f x).1.natAbs ≤ N := single_le_sum (f:=fun a => (f a).1.natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    refine Prod.ext ?_ rfl
    change -(N:ℤ) + ↑(min ((f x).1+N).toNat (2*N)) = (f x).1
    omega
  have inj : Function.Injective (clip N ∘ f) := by
    intro a b h
    exact f.injective ((e a).symm.trans ((congrArg (place (-(N:ℤ)) _) h).trans (e b)))
  exact ⟨N,⟨_,inj⟩,Function.Embedding.ext e⟩

variable {d k : Type}
variable [Fintype r] [Fintype k] [Fintype d] [DecidableEq d]
variable {K : k → Config r → Strip.Mat d} {ρ : Strip.Mat d}

theorem infinite_strip (h : Strip.Flow K ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ m : Table (Line r), Valid m ∧ ∀ x n, pull (place x n) m = finite K ρ n := by
  let u (N : ℕ) : Table (Line r) := fun w => finite K ρ (2*N+1) (relabel (clip N) w)
  have hu (N) : u N ∈ unitTables _ := by
    intro w _
    simpa [u] using ensemble_bound (finite_state h hd ht (2*N+1)) (relabel (clip N) w)
  obtain ⟨m,_,p,hp,hlim⟩ := (table_compact _).tendsto_subseq hu
  have hwin (x n) : pull (place x n) m = finite K ρ n := by
    have lim : Tendsto (fun t => pull (place x n) (u (p t))) atTop (𝓝 (pull (place x n) m)) :=
      (continuous_relabel (place x n)).continuousAt.tendsto.comp hlim
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [hp.tendsto_atTop.eventually (eventually_ge_atTop (x.natAbs+n))] with t ht
    obtain ⟨i,hi⟩ := clip_place (r:=r) x n (p t) ht
    funext w
    simp only [pull_apply,u,relabel_comp,hi]
    exact (congrFun (finite_pull h i) w).symm
  refine ⟨m,?_,hwin⟩
  intro X _ f
  obtain ⟨N,q,hq⟩ := cover f
  change pull f m ∈ ensembles _
  rw [← hq,← pull_comp,hwin]
  have he := finite_state h hd ht (2*N+1)
  exact ((show Rep _ from ensemble_family he).restrict q).normal (by
    simpa only [relabel_nil] using ensemble_empty he)

end Seam

end FrustratedXXZ
