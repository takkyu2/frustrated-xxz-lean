module

public import J1J2.Atoms

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {t K g : ℝ} {z : ℂ}

/-- Physical per-site antiferromagnetic energy in the original unrotated spin basis. -/
def physical (t K g : ℝ) (ω : State) :=
  (∑ a, bondMean (-t) K ω (step a)) + g * ∑ a, bondMean (-t) K ω (diagStep a)

def Ground (t K g : ℝ) (ω : State) :=
  TI ω ∧ ∀ v, TI v → physical t K g ω ≤ physical t K g v

def energyDensity (g η : ℝ) :=
  sInf {r | ∃ ω, TI ω ∧ r = physical (1/2) η g ω}

def subPhase (x : Cell) := (stagger x : ℂ)

/-- Averaging the two equivalent choices of odd sublattice keeps full translations,
including in the presence of one-point functions. -/
def twist (ω : State) : State :=
  (1/2:ℝ) • rotate subPhase ω + (1/2:ℝ) • rotate (-subPhase) ω

theorem twist_ti (h : TI ω) : TI (twist ω) := by
  have hu : ∀ x, ‖subPhase x‖ = 1 := by simp [subPhase,stagger_abs]
  have hn : ∀ x, ‖(-subPhase) x‖ = 1 := by simp [hu]
  refine ⟨valid_convex (h.1.valid.rotate hu) (h.1.valid.rotate hn)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_⟩
  intro x w
  simp only [twist,Pi.add_apply,Pi.smul_apply,rotate,phase_relabel,h.2]
  rcases mul_self_eq_one_iff.mp (stagger_unit x) with he|he
  · have hs : subPhase ∘ (x + ·) = subPhase := by funext y; simp [subPhase,stagger_add,he]
    have hs' : (-subPhase) ∘ (x + ·) = -subPhase := by funext y; simp [subPhase,stagger_add,he]
    rw [hs,hs']
  · have hs : subPhase ∘ (x + ·) = -subPhase := by funext y; simp [subPhase,stagger_add,he]
    have hs' : (-subPhase) ∘ (x + ·) = subPhase := by funext y; simp [subPhase,stagger_add,he]
    rw [hs,hs',add_comm]

theorem twist_continuous : Continuous twist := by
  apply continuous_pi
  intro w
  simp only [twist,Pi.add_apply,Pi.smul_apply,rotate]
  fun_prop

theorem twist_pair (ω : State) (x y : Cell) (a b : Bool) :
    twist ω [(x,a),(y,b)] = (stagger x:ℂ)*stagger y*ω [(x,a),(y,b)] := by
  simp [twist,rotate,wordPhase,subPhase,Complex.real_smul]
  ring

theorem twist_joint (ω : State) (x y : Cell) :
    joint (twist ω) x y = joint ω x y := by
  have hs (x : Cell) : subPhase x * subPhase x = 1 := by
    rw [subPhase,← Complex.ofReal_mul,stagger_unit,Complex.ofReal_one]
  have hc (x) : conj (subPhase x) = subPhase x := Complex.conj_ofReal _
  simp only [joint,twist,Pi.add_apply,Pi.smul_apply,rotate,wordPhase,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Bool.false_eq_true,ite_false,ite_true,Pi.neg_apply,
    map_neg,hc,neg_mul,mul_neg,neg_neg,mul_one,hs,one_mul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

theorem twist_hop (ω : State) (x y : Cell) :
    pair (twist ω) x y = stagger x*stagger y*pair ω x y := by
  rw [pair,twist_pair,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  rfl

theorem twist_diag (ω : State) (x : Cell) : pair (twist ω) x x = pair ω x x := by
  rw [twist_hop,stagger_unit,one_mul]

theorem twist_phase (ω : State) (z : ℂ) :
    twist (XY.phase z ω) = XY.phase z (twist ω) := by
  funext w
  simp only [twist,Pi.add_apply,Pi.smul_apply,phase,rotate,Complex.real_smul]
  ring

theorem stagger_diagStep (a) : stagger (diagStep a) = 1 := by
  cases a <;> simp [diagStep,stagger_add,stagger_sub]

theorem physical_twist (ω : State) (t K g : ℝ) :
    physical t K g (twist ω) = density t K g ω := by
  simp only [physical,density,bondMean,twist_joint,twist_hop,stagger_zero,stagger_step,
    stagger_diagStep,Fintype.sum_bool]
  ring

theorem density_twist (ω : State) (t K g : ℝ) :
    density t K g (twist ω) = physical t K g ω := by
  simp only [physical,density,bondMean,twist_joint,twist_hop,stagger_zero,stagger_step,
    stagger_diagStep,Fintype.sum_bool]
  ring

theorem Ground.twist_min (h : Ground t K g ω) : Minimizer t K g (twist ω) := by
  refine ⟨twist_ti h.1,fun v hv => ?_⟩
  rw [density_twist,← physical_twist]
  exact h.2 _ (twist_ti hv)

theorem Minimizer.ground (h : Minimizer t K g ω) : Ground t K g (twist ω) := by
  refine ⟨twist_ti h.1,fun v hv => ?_⟩
  rw [physical_twist,← density_twist]
  exact h.2 _ (twist_ti hv)

theorem Ground.value (h : Ground (1/2) K g ω) : physical (1/2) K g ω = energyDensity g K := by
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨ω,h.1,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact h.2 _ hv⟩

theorem physical_exists (t K g : ℝ) : ∃ ω, Ground t K g ω := by
  obtain ⟨ω,hω⟩ := minimizer_exists t K g
  exact ⟨_,hω.ground⟩

theorem energy_eq (g K : ℝ) : energyDensity g K = bulkEnergy (1/2) K g := by
  obtain ⟨ω,hω⟩ := physical_exists (1/2) K g
  rw [← hω.twist_min.value,density_twist,hω.value]

/-- Physical staggered spin-correlation kernels; `ycorr` is obtained from `xcorr` by a uniform π/2 spin rotation around the z axis. -/
def xcorr (ω : State) (x : Cell) := stagger x * transverseKernel ω x
def ycorr (ω : State) := xcorr (XY.phase Complex.I ω)
def zcorr (ω : State) := checker ω

def bX (ω : State) := Gram.weight (xcorr ω)
def bY (ω : State) := Gram.weight (ycorr ω)
def bZ (ω : State) := Gram.weight (zcorr ω)

theorem kernel_x (ω : State) : kernel false (twist ω) = xcorr ω := by
  funext x
  simp only [kernel,Bool.false_eq_true,ite_false,xcorr,transverseKernel,twist_pair,
    stagger_zero,Complex.ofReal_one,one_mul,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem kernel_z (ω : State) : kernel true (twist ω) = zcorr ω := by
  funext x
  have he (i : Cell) : (corr (twist ω) i i).re = (corr ω i i).re := twist_diag ω i
  simp only [kernel,ite_true,zcorr,checker,checkerCorr,twist_joint,he]

theorem x_twist (ω : State) : bx (twist ω) = bX ω := congrArg Gram.weight (kernel_x _)
theorem y_twist (ω : State) : bySpin (twist ω) = bY ω := by
  rw [bySpin,← twist_phase]
  exact x_twist _
theorem z_twist (ω : State) : atom true (twist ω) = bZ ω := congrArg Gram.weight (kernel_z _)

end FrustratedXXZ
