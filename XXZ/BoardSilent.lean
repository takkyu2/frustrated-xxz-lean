module

public import XXZ.BoardLimit

/-!
# Eliminating the zero frequency from a staggered difference
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

variable {F H : State → ℝ}


open Spectral

theorem drive_unit : Drive true (1:Spot) := by
  refine ⟨PatchOp.one,?_,star_one _⟩
  intro f L r
  rw [spread_real,smul_sum,basis_sum]
  apply Generates.sum
  intro i _
  rw [smul_smul,← Complex.coe_smul,basis_smul]
  simp only [Pi.one_apply,basis_one]
  exact scalar_gen _

theorem drive_chess (x : Cell) : Drive true (chess x) :=
  ((occ_drive x).sub (drive_unit.real _)).real _

theorem Sensor.bank (ha : Sensor A) (t K : ℝ) {f : Curve} (hf : Bank f) :
    Listens t K (2*K) (fun ω => -Iso.readBank t K (2*K) A f ω) := by
  induction hf with
  | single hv =>
    exact (ha.listen _ _ _ hv).congr (fun ω hw => by
      rw [Iso.readBank,reply,(ha.probe.realizes hw).pole_eq hv])
  | scale _ r hr ih =>
    exact (ih.scale hr).congr fun ω _ => by
      rw [Iso.readBank,Iso.readBank,map_smul,smul_eq_mul,mul_neg]
  | add _ _ ih ik =>
    exact (ih.add ik).congr fun ω _ => by
      rw [Iso.readBank,Iso.readBank,Iso.readBank,map_add,neg_add]

structure Difference (t K : ℝ) (A : Spot) : Prop where
  sensor : Sensor A
  drive : Drive true A
  silent : ∀ ω, Minimizes t K (2*K) ω → Silent t K (2*K) ω A

theorem Difference.sub (ha : Difference t K A) (hb : Difference t K B) :
    Difference t K (A-B) :=
  ⟨ha.sensor.sub hb.sensor,ha.drive.sub hb.drive,fun _ h => (ha.silent _ h).sub (hb.silent _ h)⟩

theorem difference (ht : 0 ≤ t) (hk : 0 < K) (x y : Cell) :
    Difference t K (chess x - chess y) :=
  ⟨(sensor_chess x).sub (sensor_chess y),(drive_chess x).sub (drive_chess y),
    fun _ h => chess_any ht hk h x y⟩

theorem Difference.neg (ha : Difference t K A) :
    Test t K (fun ω => -size t K (2*K) ω A) := by
  have hd : TendstoUniformlyOn (rest t K (2*K) A) (fun _ => 0) atTop {ω | Minimizes t K (2*K) ω} :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto (min_compact _ _ _)
      (rest_cont ha.drive _ _ _) (fun _ h => rest_mono h ha.drive.patch)
      continuousOn_const (fun ω h => Silent.limit h ha.drive (ha.silent ω h))
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hd ε he).exists
  let F (ω : State) := -(size t K (2*K) ω A - rest t K (2*K) A n ω)
  have hc : OnFace t K F := by
    simpa only [F,OnFace,ite_true,one_mul] using! (sign_score ha.drive t K (2*K) n).cont.neg
  refine ⟨F,0,0,hc,(ha.sensor.bank _ _ (high_bank n)).congr
    (fun ω hw => by rw [Iso.read_high ha.drive.patch hw]),fun ω hw => ?_⟩
  have hv := hn ω hw
  simp only [Real.dist_eq,zero_sub,abs_neg] at hv
  simpa [F,densityEnergy,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hv.le

end Axis

end XY.Square.Pulse
