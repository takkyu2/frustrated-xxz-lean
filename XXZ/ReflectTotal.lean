module

public import XXZ.ReflectLoss

/-!
# Gaussian domination from the two-stage minimum on the full sphere
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


variable {L : ℕ} {t K : ℝ}

abbrev EdgeValue (L : ℕ) := Wave (Site L) → Site L → Site L → ℝ

def total (F : EdgeValue L) (ψ : Wave (Site L)) :=
  ∑ b, ∑ x, F ψ x (x + project L (step b))

theorem sum_ref (a b : Bool) (u : Site L) (f : Site L → Site L → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ x, f (flip a u x) (flip a u (x + project L (step b))) =
    ∑ x, f x (x + project L (step b)) := by
  let e := (flip_sq a u).toPerm
  by_cases h : a = b
  · simp only [flip_step,ite_eq_left h]
    let p := project L (step b)
    let g (x : Site L) := f x (x+p)
    convert Equiv.sum_comp (e.trans (Equiv.subRight p)) g using 1
    apply Finset.sum_congr rfl
    intro x _
    change f _ _ = f (flip a u x - p) (flip a u x - p + p)
    rw [sub_add_cancel,hf]
  · simp only [flip_step,ite_eq_right h]
    exact Equiv.sum_comp e (fun x => f x (x + project L (step b)))

theorem sum_change (h : Even (L+3)) (a : Bool) (u : Site L) (F : EdgeValue L)
    (hf : ∀ ψ i j, F ψ i j = F ψ j i) (ψ : Wave (Site L)) :
    let d := line h a u
    (∑ b, ∑ x, changePair d F ψ (flip a u) x (x + project L (step b))) =
      2*(total F (d.first ψ) + total F (d.second ψ) - 2*total F ψ) := by
  simp only [changePair,Finset.sum_add_distrib,fun b ψ => sum_ref a b u _ (hf ψ),
    loss,Finset.sum_sub_distrib,← Finset.mul_sum,total]
  ring

theorem change_total {z : ℂ} (hz : z * conj z = 1) (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (a : Bool) (u : Site L) (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    let d := line h a u
    total (cost z t K) (d.first ψ) + total (cost z t K) (d.second ψ) ≤
      2*total (cost z t K) ψ ∧
    total (bare t K) (d.first ψ) + total (bare t K) (d.second ψ) ≤
      2*total (bare t K) ψ := by
  have hn (F : EdgeValue L) (hf : ∀ ψ i j, F ψ i j = F ψ j i)
      (he : ∀ b x, changePair (line h a u) F ψ (flip a u) x (x + project L (step b)) ≤ 0) :
      total F ((line h a u).first ψ) + total F ((line h a u).second ψ) ≤ 2*total F ψ := by
    have he' := Finset.sum_nonpos (s := Finset.univ) (fun b _ =>
      Finset.sum_nonpos (s := Finset.univ) (fun x _ => he b x))
    rw [sum_change _ _ _ _ hf] at he'
    linarith
  exact ⟨hn _ (cost_comm _ _ _) (fun b x => (change_le hz h a b u x ht hk ψ hm).1),
    hn _ (bare_comm _ _) (fun b x => (change_le hz h a b u x ht hk ψ hm).2)⟩

theorem cross_exact {z : ℂ} (hz : z * conj z = 1) (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (a : Bool) (x : Site L) (ψ : Wave (Site L)) (hm : mass ψ = 1)
    (he : let d := line h a (x + project L (step a))
          total (bare t K) (d.first ψ) + total (bare t K) (d.second ψ) =
            2*total (bare t K) ψ) :
    levy z t K ψ x (x + project L (step a)) = 0 := by
  let u := x + project L (step a)
  let d := line h a u
  let R b y := changePair d (bare t K) ψ (flip a u) y (y + project L (step b))
  have hn (b y) : R b y ≤ 0 := (change_le hz h a b u y ht hk ψ hm).2
  have hzero : (∑ b, ∑ y, R b y) = 0 := by
    unfold R d
    rw [sum_change _ _ _ _ (bare_comm _ _)]
    rw [he,sub_self,mul_zero]
  have hb := (Finset.sum_eq_zero_iff_of_nonpos (fun b _ =>
    Finset.sum_nonpos (fun y _ => hn b y))).mp hzero a (Finset.mem_univ _)
  have hba := (Finset.sum_eq_zero_iff_of_nonpos (fun y _ => hn a y)).mp hb x (Finset.mem_univ _)
  have hr (i) : flip a u (d.l i) = d.r i := rfl
  have hg := (across hz d _ hr (flip_sq _ _) ht hk ψ hm x).2
  rw [show flip a u x = u from start_cross a x] at hg
  change changePair d (bare t K) ψ (flip a u) x u = 0 at hba
  rw [hba] at hg
  exact le_antisymm (by change levy z t K ψ x u ≤ 0; linarith) (by unfold levy; positivity)

theorem best (z : ℂ) (t K : ℝ) (L : ℕ) {F : Wave (Site L) → ℝ} (hF : Continuous F) :
    ∃ ψ : Wave (Site L), mass ψ = 1 ∧
      (∀ φ : Wave (Site L), mass φ = 1 →
        total (cost z t K) ψ - F ψ ≤ total (cost z t K) φ - F φ) ∧
      (∀ φ : Wave (Site L), mass φ = 1 → total (cost z t K) φ - F φ = total (cost z t K) ψ - F ψ →
        total (bare t K) ψ - F ψ ≤ total (bare t K) φ - F φ) := by
  have hc : Continuous (fun φ : Wave (Site L) => total (cost z t K) φ - F φ) := by
    unfold total cost bare levy phase qz
    have hv := @continuous_ev (Site L) inferInstance
    fun_prop
  have hb : Continuous (fun φ : Wave (Site L) => total (bare t K) φ - F φ) := by
    unfold total bare
    have hv := @continuous_ev (Site L) inferInstance
    fun_prop
  obtain ⟨ψ,hψ,hmin⟩ := (unit_compact (Site L)).exists_isMinOn (unit_nonempty _) hc.continuousOn
  let S := {φ : Wave (Site L) | total (cost z t K) φ - F φ = total (cost z t K) ψ - F ψ}
  have hs : IsClosed S := isClosed_eq hc continuous_const
  obtain ⟨φ,⟨hφ,hcφ⟩,hbφ⟩ := ((unit_compact _).inter_right hs).exists_isMinOn
    ⟨ψ,hψ,rfl⟩ hb.continuousOn
  change total (cost z t K) φ - F φ = _ at hcφ
  exact ⟨φ,hφ,fun _ hx => hcφ.le.trans (hmin hx),fun _ hy he => hbφ ⟨hy,he.trans hcφ⟩⟩

theorem dominate_with {z : ℂ} (hz : z * conj z = 1)
    (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    {F : Wave (Site L) → ℝ} (hF : Continuous F)
    (hf : ∀ a u ψ, let d := line h a u
                   F (d.first ψ) + F (d.second ψ) = 2 * F ψ)
    {ψ : Wave (Site L)} (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧ total (bare t K) φ - F φ ≤ total (cost z t K) ψ - F ψ := by
  obtain ⟨φ,hφ,hc,hb⟩ := best z t K L hF
  have hx (a : Bool) (x : Site L) : levy z t K φ x (x + project L (step a)) = 0 := by
    apply cross_exact hz h ht hk a x φ hφ
    let u := x + project L (step a)
    let d := line h a u
    have h1 := (d.first_mass φ).trans hφ
    have h2 := (d.second_mass φ).trans hφ
    have hc1 := hc _ h1
    have hc2 := hc _ h2
    have he : F (d.first φ) + F (d.second φ) = 2 * F φ := hf a u φ
    obtain ⟨hm1,hm2⟩ := change_total hz h ht hk a u φ hφ
    change total _ (d.first φ) + total _ (d.second φ) ≤ _ at hm1 hm2
    have hb1 := hb _ h1 (by linarith)
    have hb2 := hb _ h2 (by linarith)
    exact le_antisymm hm2 (by linarith)
  refine ⟨φ,hφ,le_trans (le_of_eq ?_) (hc ψ hm)⟩
  simp only [total,cost,hx,sub_zero]

theorem dominate (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    {ψ : Wave (Site L)} (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧ total (bare t K) φ ≤ total (cost 1 t K) ψ := by
  simpa using dominate_with (z := 1) (by simp) h ht hk
    (F := fun _ => 0) continuous_const (by simp) hm

end XY.Square.Mirror
