module

public import J1J2.FullFee
public import J1J2.Incident

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Sharp

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {ψ : Wave (Site L)} {f : X ↪ Cell} {G : Instrument.Graph X E}
  {D : Instrument.Graph X F} {v : U ↪ X} {d : Bool → Cell}

open Mirror

def form (d : Bool → Cell) (u v : Site L → ℝ) :=
  ∑ a, ∑ x, (u x-u (x+project L (d a))) * (v x-v (x+project L (d a)))

def axialNorm (r : ℝ) (u : Site L → ℝ) :=
  ∑ a, ∑ x, (u x-r*u (x+shift L a))^2

theorem diag_le {r : ℝ} (hr : r*r = 1) (u : Site L → ℝ) :
    form diagStep u u ≤ 2 * axialNorm r u := by
  let H (a : Bool) (x : Site L) := (u x - r*u (x+shift L a))^2
  let p := shift L false
  let q := shift L true
  have he (a) (w : Site L) : ∑ x, H a (x+w) = ∑ x, H a x :=
    Equiv.sum_comp (Equiv.addRight w) (H a)
  have hv (x) :
      (u x-u (x+p+q))*(u x-u (x+p+q)) + (u (x+q)-u (x+p))*(u (x+q)-u (x+p)) ≤
        H false x + H false (x+q) + H true x + H true (x+p) := by
    change _ ≤ (u x-r*u (x+p))^2 + (u (x+q)-r*u (x+q+p))^2 +
      (u x-r*u (x+q))^2 + (u (x+p)-r*u (x+p+q))^2
    rw [add_right_comm x q p]
    rcases mul_self_eq_one_iff.mp hr with h|h <;> subst r
    · linarith only [sq_nonneg (u x - u (x+p) - u (x+q) + u (x+p+q))]
    · linarith only [sq_nonneg (u x + u (x+p) + u (x+q) + u (x+p+q))]
  have hs := sum_le_sum (s:=univ) fun x _ => hv x
  conv_rhs at hs => rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,he,he]
  rw [form,sum_diagonals (fun x y => (u x-u y)*(u x-u y)),axialNorm,Fintype.sum_bool]
  exact hs.trans_eq (by unfold H; ring)

theorem positive (hg : 0 ≤ g) (hu : g ≤ 1/2) {r : ℝ} (hr : r*r = 1) (u : Site L → ℝ) :
    0 ≤ axialNorm r u - g*form diagStep u u := by
  have hh : 0 ≤ axialNorm r u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (diag_le hr u) hg,mul_le_mul_of_nonneg_right hu hh]

def dirichletForm (g : ℝ) (u v : Site L → ℝ) :=
  form step u v - g*form diagStep u v

theorem diag_form (u : Site L → ℝ) :
    form diagStep u u = diagonals (fun x y => (u x-u y)^2) false := by
  simp only [sq]
  exact sum_diagonals (fun x y => (u x-u y)*(u x-u y))

theorem axial_form (u : Site L → ℝ) : form step u u = axialNorm 1 u := by
  simp only [form,axialNorm,shift,sq,one_mul]

theorem full_split (t K g : ℝ) (ψ : Wave (Site L)) :
    fullFee t K g ψ =
      t*dirichletForm g (px ψ) (px ψ) +
      K/2*(axialNorm (-1) (qz ψ) - g*form diagStep (qz ψ) (qz ψ)) := by
  rw [dirichletForm,axial_form,diag_form,diag_form]
  simp only [fullFee,Mirror.total,Mirror.fee,diagonals,sameFee,axialNorm,shift,one_mul,neg_mul,sub_neg_eq_add,
    sum_add_distrib,← mul_sum]
  ring

theorem variational (hg : 0 ≤ g) (hu : g ≤ 1/2) (u v : Site L → ℝ) (a : ℝ) :
    2*a*dirichletForm g u v - a^2*dirichletForm g u u ≤ dirichletForm g v v := by
  let w x := v x - a*u x
  have hv := positive hg hu (r:=1) (by norm_num) w
  have he (d : Bool → Cell) :
      form d w w = form d v v - 2*a*form d u v + a^2*form d u u := by
    simp only [form,w,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← axial_form,he,he] at hv
  unfold dirichletForm
  linarith only [hv]

theorem sharp_le (hg : 0 ≤ g) (hu : g ≤ 1/2) (hk : 0 ≤ K)
    (u : Site L → ℝ) (ψ : Wave (Site L)) (a : ℝ) :
    a*dirichletForm g u (px ψ) - a^2/2 * dirichletForm g u u ≤ fullFee (1/2) K g ψ := by
  rw [full_split]
  linarith only [variational hg hu u (px ψ) a,
    mul_nonneg hk (positive hg hu (r:=-1) (by norm_num) (qz ψ))]

end Sharp
end FrustratedXXZ
