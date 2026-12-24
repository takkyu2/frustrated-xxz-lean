module

public import XXZ.BoundaryDensity

/-!
# Reality of polynomial response at a real aligned state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

structure RealSpot (A : Spot) : Prop where
  patch : PatchOp A
  fix : ∀ L i, Upper.Fixed (A L i)

namespace RealSpot

theorem plus (h : RealSpot A) (k : RealSpot B) : RealSpot (A+B) :=
  ⟨h.patch.plus k.patch,fun _ _ => (h.fix ..).add (k.fix ..)⟩

theorem sub (h : RealSpot A) (k : RealSpot B) : RealSpot (A-B) :=
  ⟨h.patch.sub k.patch,fun _ _ => (h.fix ..).sub (k.fix ..)⟩

theorem prod (h : RealSpot A) (k : RealSpot B) : RealSpot (A*B) :=
  ⟨h.patch.times k.patch,fun _ _ => (h.fix ..).mul (k.fix ..)⟩

theorem scale (h : RealSpot A) (r : ℝ) : RealSpot (r • A) := by
  refine ⟨h.patch.real r,fun L i => ?_⟩
  simpa using (h.fix L i).smul (c := (r:ℂ)) (by simp)

theorem adj (h : RealSpot A) : RealSpot (star A) := by
  refine ⟨h.patch.adj,fun L i => ?_⟩
  ext σ τ
  have hh : conj (A L i τ σ) = A L i τ σ := congrArg (fun B => B τ σ) (h.fix L i)
  change conj (conj (A L i τ σ)) = conj (A L i τ σ)
  exact congrArg conj hh

theorem step (h : RealSpot A) (t K μ : ℝ) : RealSpot (heat t K μ A) := by
  refine ⟨h.patch.heat _ _ _,fun L i => ?_⟩
  have hh : Upper.Fixed (hamiltonian t K μ L) := by
    simpa [gapOp,fieldOp] using Upper.fixed_gap t K μ 0 0 L
  exact (hh.mul (h.fix L i)).sub ((h.fix L i).mul hh)

theorem act (h : RealSpot A) (t K μ : ℝ) (p : P) : RealSpot (actP t K μ p A) := by
  induction p using poly_ind with
  | hc a => rw [act_const]; exact h.scale _
  | ha _ _ ih ik => rw [act_sum]; exact ih.plus ik
  | hx _ ih => rw [act_mul,act_X]; exact ih.step _ _ _

theorem single (i : Cell) (d : Bool) : RealSpot (letter i d) :=
  ⟨PatchOp.single ..,fun _ _ => Upper.fixed_ladder ..⟩

theorem ex (d : Bool) (i : Cell) : RealSpot (exciter d i) := by
  cases d
  · exact (single i false).sub (single i true)
  exact (single i false).plus (single i true)

theorem vanish (h : RealSpot A) (hw : AlignedState t K μ ω) :
    measureAt t K μ ω (Complex.I • A) = 0 := by
  obtain ⟨s⟩ := hw.series
  have he := s.evaluate hw.minimum (h.patch.scale Complex.I) (fun _ => 0)
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr
  intro i
  simp only [Pi.smul_apply,ev_smul,Complex.mul_re,Complex.I_re,Complex.I_im,
    (h.fix (s.p i).L 0).real (s.p i).real]
  ring

end RealSpot

theorem act_i (t K μ : ℝ) (p : P) (A : Spot) :
    actP t K μ p (Complex.I • A) = Complex.I • actP t K μ p A := by
  induction p using poly_ind with
  | hc a => rw [act_const,act_const,smul_comm]
  | ha _ _ ih ik => rw [act_sum,act_sum,ih,ik,smul_add]
  | hx _ ih =>
    rw [act_mul,act_mul,act_X,ih]
    exact d_smul _ _ _

theorem full_split (hw : AlignedState t K μ ω) (ha : RealSpot A) (hb : RealSpot B)
    (r s : ℝ) :
    full t K μ ω (r • A + s • (Complex.I • B)) =
    r^2 • full t K μ ω A + s^2 • full t K μ ω B := by
  apply LinearMap.ext
  intro p
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  have he (U V : Spot) : Complex.I • ((-Complex.I) • (U * V)) = U * V := by
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,full_eq,star_add,
    star_smul,star_trivial r,star_trivial s,hi,map_add,map_smul,act_i,add_mul,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,show ∀ (r : ℝ) (A : Spot), Complex.I • (r • A) =
    r • (Complex.I • A) from fun _ _ => smul_comm ..,he]
  simp only [neg_smul,map_smul,map_neg,(ha.adj.prod (hb.act t K μ p)).vanish hw,
    (hb.adj.prod (ha.act t K μ p)).vanish hw,smul_eq_mul]
  ring


end Iso

end XY.Square.Pulse
