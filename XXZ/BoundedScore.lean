module

public import XXZ.Exposed

/-!
# Supremum comparison, including limits without maximizers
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

def Bounded (t K μ : ℝ) (V : State → ℝ) :=
  ∃ C : ℝ, ∀ ω, Minimizes t K μ ω → |V ω| ≤ C

theorem Bounded.cont (hv : ContinuousOn V {ω | Minimizes t K μ ω}) :
    Bounded t K μ V := by
  obtain ⟨C,hC⟩ := (min_compact t K μ).bddAbove_image hv.abs
  exact ⟨C,fun ω h => hC (Set.mem_image_of_mem _ h)⟩

theorem Bounded.add (hv : Bounded t K μ V) (hu : Bounded t K μ U) :
    Bounded t K μ (fun ω => V ω + U ω) := by
  obtain ⟨c,hc⟩ := hv
  obtain ⟨e,he⟩ := hu
  exact ⟨c+e,fun _ h => (abs_add_le ..).trans (add_le_add (hc _ h) (he _ h))⟩

theorem Bounded.scale (hv : Bounded t K μ V) (a : ℝ) :
    Bounded t K μ (fun ω => a*V ω) := by
  obtain ⟨c,hc⟩ := hv
  exact ⟨|a| * c,fun _ h => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hc _ h)
    (abs_nonneg _))⟩

theorem Bounded.equal (hv : Bounded t K μ V)
    (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) : Bounded t K μ U := by
  obtain ⟨c,hc⟩ := hv
  exact ⟨c,fun ω h => by rw [← he _ h]; exact hc _ h⟩

theorem ceiling (h : ∀ ω, Minimizes t K μ ω → x*ordinate ω + V ω ≤ C) :
    score t K μ V x ≤ C := by
  obtain ⟨ω,hw⟩ := ti_exists t K μ
  refine csSup_le ⟨_,ω,hw,rfl⟩ ?_
  rintro _ ⟨η,hη,rfl⟩
  exact h _ hη

theorem ord_mul (hw : Minimizes t K μ ω) (x : ℝ) : |x * ordinate ω| ≤ |x| * 2 := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ordinate_bound hw.1.1) (abs_nonneg _)

theorem Bounded.test (h : Bounded t K μ V) (hw : Minimizes t K μ ω) (x : ℝ) :
    x*ordinate ω + V ω ≤ score t K μ V x := by
  refine le_csSup ?_ (Set.mem_image_of_mem (fun w => x*ordinate w + V w)
    (show ω ∈ {w | Minimizes t K μ w} from hw))
  obtain ⟨C,hC⟩ := h
  refine ⟨|x| * 2+C,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact add_le_add (abs_le.mp (ord_mul hη _)).2 (abs_le.mp (hC _ hη)).2

theorem Bounded.max (h : Bounded t K μ V) :
    ∃ C, ∀ x, score t K μ V x ≤ |x| * 2+C := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x => ceiling (fun _ hw =>
    add_le_add (abs_le.mp (ord_mul hw x)).2 (abs_le.mp (hC _ hw)).2)⟩

theorem Bounded.mono (hu : Bounded t K μ U)
    (hle : ∀ ω, Minimizes t K μ ω → V ω ≤ U ω) (x : ℝ) :
    score t K μ V x ≤ score t K μ U x :=
  ceiling fun ω hw => (add_le_add le_rfl (hle ω hw)).trans (hu.test hw x)

theorem envelope_below {ι : Type*} {l : Filter ι} [l.NeBot] {G : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ i, Ray.Envelope (G i)) (ht : ∀ x, 0 < x → Tendsto (fun i => G i x) l (𝓝 (f x)))
    (hc : ∃ C, ∀ i x, G i x ≤ |x| * 2+C) : Ray.Envelope f := by
  obtain ⟨C,hC⟩ := hc
  refine Ray.Envelope.limit (l := l) h ht fun R _ => ⟨R*2+C,?_⟩
  refine Eventually.of_forall fun i x hx hr => (hC i x).trans ?_
  rw [abs_of_pos hx]
  linarith

end Iso

end XY.Square.Pulse
