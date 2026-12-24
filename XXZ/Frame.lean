module

public import XXZ.SecondOrder

/-!
# Uniformity in the volume and the coefficients of the frame
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


def unrestricted {ι : Type} (L : ι → ℕ) : Scale (ℝ × ι) where
  L i := L i.2
  s := Prod.fst
  l := comap Prod.fst (𝓝[>] (0:ℝ))
  small := tendsto_comap

theorem unrestricted_all {ι : Type} {L : ι → ℕ} {p : ℝ × ι → Prop}
    (h : ∀ᶠ i in (unrestricted L).l, p i) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i : ι, p (s,i) := by
  rw [show (unrestricted L).l = comap Prod.fst (𝓝[>] (0:ℝ)) from rfl, eventually_comap] at h
  exact h.mono fun s hs i => hs (s,i) rfl

structure Frame (X : Type) where
  G : Op X
  A : Op X
  B : Op X
  U : Op X
  U' : Op X
  V : Op X
  V' : Op X

namespace Frame

variable (f : Frame X)

def Bounded (d : ℕ) (a : ℝ) :=
  Budget d a f.G ∧ Budget d a f.A ∧ Budget d a f.B ∧
  Budget d a f.U ∧ Budget d a f.U' ∧ Budget d a f.V ∧ Budget d a f.V'

def row := leading f.G f.A f.U f.U'

def col := nextTerm f.G f.A f.B f.U f.U' f.V f.V'

def driven (s : ℝ) := f.G + s • f.A + (s^2) • f.B

def phase (s : ℝ) := s • f.U + (s^2) • f.V

def speed (s : ℝ) := s • f.U' + (s^2) • f.V'

def matrix (s : ℝ) := moving (f.phase s) (f.speed s) (f.driven s)

def tail (s : ℝ) := f.matrix s - (f.G + s • f.row + s^2 • f.col)

theorem scaled (s : ℝ) : f.tail s = f.matrix s -
    (f.G + leading f.G (s • f.A) (s • f.U) (s • f.U') +
     nextTerm f.G (s • f.A) (s^2 • f.B) (s • f.U) (s • f.U') (s^2 • f.V) (s^2 • f.V')) := by
  simp only [tail,row,col,leading,nextTerm,adOp,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul,sq,add_mul,mul_add,mul_sub,sub_mul]
  simp only [mul_comm (1/2:ℝ),mul_assoc]

structure Input (d : ℕ) (a : ℝ) where
  L : ℕ
  f : Frame (Site L)
  ok : f.Bounded d a

theorem error (d : ℕ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (f : Frame (Site L)),
      f.Bounded d a → Tame (C * s^3) (f.tail s) := by
  let v := unrestricted (Input.L (d := d) (a := a))
  have h : Soft v 3 (fun i => i.2.f.tail i.1) := by
    have hg : Tight v 0 (fun i => i.2.f.G) := Tight.at_zero ha fun i => i.2.ok.1
    have hh : Tight v 0 (fun i => i.2.f.A) := Tight.at_zero ha fun i => i.2.ok.2.1
    have hb : Tight v 0 (fun i => i.2.f.B) := Tight.at_zero ha fun i => i.2.ok.2.2.1
    have hu : Tight v 0 (fun i => i.2.f.U) := Tight.at_zero ha fun i => i.2.ok.2.2.2.1
    have hi : Tight v 0 (fun i => i.2.f.U') := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.1
    have hv : Tight v 0 (fun i => i.2.f.V) := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.2.1
    have hj : Tight v 0 (fun i => i.2.f.V') := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.2.2
    exact (expansion hg hh.inc (hb.up 2) hu.inc hi.inc (hv.up 2) (hj.up 2)).congr
      fun i => (scaled i.2.f i.1).symm
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [unrestricted_all h] with s hs L f hf
  exact hs ⟨L,f,hf⟩

end Frame

end XY.Square.Pulse
