module

public import XXZ.ClusterMean
public import XXZ.TorSpin

/-!
# Cancellation by displacement in a translation-invariant state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cluster

open Finset Diag

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Bond}

def pos : Node → Cell :=
  ![(1,0),(2,0),(0,1),(1,1),(2,1),(3,1),
    (0,2),(1,2),(2,2),(3,2),(1,3),(2,3)]

set_option maxRecDepth 4096 in
theorem pos_inj : Function.Injective pos := by
  have hv : ∀ i j : Node, pos i = pos j → i = j := by decide +kernel
  exact fun i j => hv i j

def place : Node ↪ Cell := ⟨pos,pos_inj⟩
def view (ω : State) : Table Node := pull place ω
def offsets (l : List Bond) := l.map fun e => pos e.2 - pos e.1
def D (ω : State) (v : Cell) := 2*rho ω - 2*joint ω 0 v
def T (ω : State) (v : Cell) := 2*pair ω 0 v

theorem signs_eq (h : TI ω) (l : List Bond) :
    signs (view ω) l = ((offsets l).map (D ω)).sum := by
  induction l with
  | nil => simp [signs,offsets]
  | cons e l ih =>
    rw [signs,ih]
    have he : joint ω (pos e.1) (pos e.2) = joint ω 0 (pos e.2 - pos e.1) := by
      simpa only [add_sub_cancel] using joint_shift h (pos e.1) (pos e.2 - pos e.1)
    change pair ω (pos e.1) (pos e.1) + pair ω (pos e.2) (pos e.2) -
      2 * joint ω (pos e.1) (pos e.2) + _ = _
    simp only [offsets,List.map_cons,List.sum_cons,D,he,diag_pair h,two_mul]

theorem transfer_eq (h : TI ω) (l : List Bond) :
    transfer (view ω) l = ((offsets l).map (T ω)).sum := by
  induction l with
  | nil => simp [transfer,offsets]
  | cons e l ih =>
    rw [transfer,ih]
    have he : pair ω (pos e.1) (pos e.2) = pair ω 0 (pos e.2 - pos e.1) := by
      simpa only [add_sub_cancel] using pair_shift h (pos e.1) (pos e.2 - pos e.1)
    change 2 * pair ω (pos e.1) (pos e.2) + _ = _
    simp only [offsets,List.map_cons,List.sum_cons,T,he]

theorem near2_eq : offsets near2 =
    [(1,0),(0,1),(0,1),(1,0)] := by decide +kernel

theorem near1_eq : offsets near1 =
    [(0,1),(0,1),(1,0),(1,0),(1,0),(0,1),(1,0),(0,1)] := by decide +kernel

theorem diag1_eq : offsets diag1 =
    [(1,1),(1,1),(1,-1),(1,1),(1,-1),(1,1),(1,-1),(1,-1)] := by decide +kernel

theorem wide2_eq : offsets wide2 =
    [(2,1),(1,2),(2,-1),(1,2),(1,-2),(2,1),(2,-1),(1,-2)] := by decide +kernel

theorem wide1_eq : offsets wide1 =
    [(1,2),(2,1),(2,1),(1,2),(2,-1),(1,-2),(2,-1),(1,-2)] := by decide +kernel

theorem diag2_eq : offsets diag2 =
    [(1,1),(1,-1),(1,1),(1,-1)] := by decide +kernel

theorem near0_eq : offsets near0 =
    [(1,0),(0,1),(0,1),(1,0)] := by decide +kernel

theorem diag0_eq : offsets diag0 =
    [(1,1),(1,-1)] := by decide +kernel

theorem cancel (h : TI ω) :
    bound (view ω) = 800 * (T ω (step false) + T ω (step true) +
      D ω (step false) + D ω (step true)) := by
  simp only [bound,transfer_eq h,signs_eq h,near0_eq,near1_eq,near2_eq,diag0_eq,diag1_eq,
    diag2_eq,wide1_eq,wide2_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change _ = 800 * (T ω (1,0) + T ω (0,1) + D ω (1,0) + D ω (0,1))
  ring

open Momentum

theorem upper {t K : ℝ} (h : Selected t K ω) (ht : 0 < t) :
    8*Cx ω + 4*Cz ω ≤ 1143/800 := by
  have hw := (h.min ht).1
  have ha := local_bound (m := view ω) (hw.1 Node place)
  have hd (a : Bool) : D ω (step a) = 1/2 + 2 * Cz ω := by
    rw [D,← (h.edges ht a).2,checker,checker_formula hw,stagger_zero,stagger_step]
    ring
  have ht' (a : Bool) : T ω (step a) = 2 * (2*Cx ω) :=
    congrArg (2 * ·) (h.edges ht a).1
  rw [cancel hw,hd,hd,ht',ht'] at ha
  linarith only [ha]

end XY.Square.Cluster
