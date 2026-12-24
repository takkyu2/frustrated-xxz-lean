module

public import J1J2.SeamCoat

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder


abbrev Face := Fin 2 × Fin 2

def root : Face ↪ Cell where
  toFun p := (p.1.val,p.2.val)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def face (i : Row) : Face ↪ Patch where
  toFun p := (p.1,⟨i.val+p.2.val,by omega⟩)
  inj' := by decide +revert

def shift (x y : ℤ) (w : Word Face) := plane.word (x,y) (relabel root w)

theorem reading {ω : State} {A : Table Patch} (h : ∀ x j, pull (patch x j) ω = A)
    (w : Word Face) (x j : ℤ) (i : Row) :
    ω (shift x (4*j+1+i.val) w) = pull (face i) A w := by
  rw [← h x j,shift,Shifts.word,pull_apply,pull_apply,relabel_comp,relabel_comp]
  have he : plane.τ (x,4*j+1+i.val) ∘ root = patch x j ∘ face i := by
    funext p
    refine Prod.ext rfl ?_
    change 4*j+1+i.val+p.2.val = 4*j+1+↑(i.val+p.2.val)
    omega
  rw [he]

theorem four_sum {ω : State} {A : Table Patch} (h : ∀ x j, pull (patch x j) ω = A)
    (w : Word Face) (x y : ℤ) :
    ∑ i : Row, ω (shift x (y+1+i.val) w) = ∑ i : Row, pull (face i) A w := by
  let f (t : ℤ) := ω (shift x (t+1) w)
  have he (t : ℤ) : f (t+4) = f t := by
    let i : Row := ⟨(t%4).toNat,by omega⟩
    unfold f
    rw [show t+4+1=4*(t/4+1)+1+i.val by unfold i; dsimp; omega,
      show t+1=4*(t/4)+1+i.val by unfold i; dsimp; omega,reading h,reading h]
  have ht (t : ℤ) : (∑ i : Row, f (t+1+i.val)) = ∑ i : Row, f (t+i.val) := by
    simp only [Row,Fin.sum_univ_four]
    norm_num
    rw [show t+1+1=t+2 by ring,show t+1+2=t+3 by ring,show t+1+3=t+4 by ring,he]
    ac_rfl
  suffices (∑ i : Row, f (y+i.val)) = ∑ i : Row, f (0+i.val) by
    simp only [f,show ∀ i : Row, y+i.val+1 = y+1+i.val by intro i; ring] at this
    rw [this]
    exact sum_congr rfl fun i _ => by simpa [add_comm (1:ℤ)] using reading h w x 0 i
  exact int_slide (fun t => ∑ i : Row, f (t+i.val)) ht y

theorem sample_row (L : ℕ) (f : Row → Cell → ℂ) :
    ∑ i, sample L (f i) = sample L (fun x => ∑ i, f i x) := by
  simp only [Row,Fin.sum_univ_four,sample_add]

theorem average {ω : State} {A : Table Patch} (hω : Valid ω)
    (h : ∀ x j, pull (patch x j) ω = A) :
    ∃ v, TI v ∧ ∀ w, (4:ℂ)*pull root v w = ∑ i : Row, pull (face i) A w := by
  obtain ⟨v,p,hv,_,hlim⟩ := cesaro_subseq hω plane tendsto_id
  refine ⟨v,hv,fun w => ?_⟩
  let z (i : Row) := shift 0 (1+i.val) w
  have hl : Tendsto (fun n => ∑ i, cesaro plane ω (p n) (z i))
      atTop (𝓝 (∑ i, v (z i))) :=
    tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hlim _
  have hb (i : Row) : v (z i) = pull root v w := hv.2 _ _
  have eq (L : ℕ) : ∑ i, cesaro plane ω L (z i) = ∑ i, pull (face i) A w := by
    simp only [cesaro_apply]
    rw [sample_row]
    apply Eq.trans _ (sample_const L _)
    congr 1
    funext a
    rw [← four_sum h w a.1 a.2]
    apply sum_congr rfl
    intro i _
    unfold z
    rw [shift,plane.comp,shift,show a+(0,1+(i.val:ℤ)) = (a.1,a.2+1+i.val) by
      ext <;> simp [add_assoc]]
  simp only [hb,sum_const,card_univ,Fintype.card_fin,Row,nsmul_eq_mul,Nat.cast_ofNat] at hl
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (eq _).symm))

end Seam

end FrustratedXXZ
