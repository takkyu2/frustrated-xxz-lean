module

public import J1J2.DoublePorts

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable [Fintype ι] {l : List (Wire n)} {g : Bipart ι X} {i : ι} {a : Wire n}
  {p : Ratio} {r : Rotor} {F : Code → ℤ} {φ : Wave X} {D : ℂ}

omit [Fintype ι] in
theorem apply_gate (h : Matches g e i a) {w : Code} (hs : Stamp e A w) :
    ev (g.circuit.gate r i *ᵥ φ) A =
    if w.changes a then (r.cos:ℂ)*ev φ A + (r.sin:ℂ)*ev φ (A*generator e a)
    else ev φ A := by
  have hq := hs.grade a
  rw [← h.gate] at hq
  rw [ev_post,← act]
  split <;> rename_i he
  · rw [he] at hq
    have ht : Anti A (g.circuit.P i) := hq
    rw [g.circuit.gate_anti r i ht.symm,show g.circuit.P i * A = _ from ht.symm,
      h.gate,smul_neg,sub_neg_eq_add,ev_add,ev_smul,ev_smul]
  have hc : Commute A (g.circuit.P i) := by simpa [Grade,he] using hq
  rw [(g.circuit.gate_unit r i).fixed (g.circuit.gate_commute r i hc)]

def Ends (e : Fin n ↪ X) (φ : Wave X) (F : Code → ℤ) (D : ℂ) : Prop :=
  ∀ {A : Op X} {w : Code}, Stamp e A w → D * ev φ A = (F w:ℂ)

omit [Fintype ι] in
theorem start (e : Fin n ↪ X) : Ends e (emptyWave X) Code.value 1 := by
  intro A w h
  rw [one_mul,h.eval]

theorem scale_run (hp : p.Valid r) (h : Ends e φ F D) (hl : Live e g l) (hn : l.Nodup) :
    Ends e (g.circuit.run r (ports e g l) *ᵥ φ)
      (raw p F l) ((p.d:ℂ)^l.length * D) := by
  induction l with
  | nil =>
    intro A w ha
    rw [show ports e g [] = ∅ by ext; simp [mem_ports],
      show g.circuit.run r ∅ = 1 from noncommProd_empty (g.circuit.gate r) _,
      one_mulVec,List.length_nil,pow_zero,one_mul,raw]
    exact h ha
  | cons a l ih =>
    obtain ⟨i,hi⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hn
    intro A w ha
    rw [hi.cons,g.circuit.run_insert r (hi.tail hn),← mulVec_mulVec,
      apply_gate hi ha,List.length_cons,pow_succ',raw]
    split
    · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,← ih hl.tail ht ha,← ih hl.tail ht (ha.fire a)]
      have hc : (p.d:ℂ)*r.cos = (p.c:ℂ) := by exact_mod_cast hp.cos
      have hs : (p.d:ℂ)*r.sin = (p.s:ℂ) := by exact_mod_cast hp.sin
      rw [← hc,← hs]
      ring
    rw [Int.cast_mul,Int.cast_natCast,← ih hl.tail ht ha]
    ring

end FrustratedXXZ.Trial.Double
