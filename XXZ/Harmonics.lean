module

public import XXZ.Tone

/-!
# Adding harmonics of distinct positive frequencies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


namespace Tone

def cross (p q : Tone) (t : ℝ) :=
  bracket (Real.cos (p.v*t) • p.M) (Real.cos (q.v*t) • q.X) +
    bracket (Real.sin (p.v*t) • p.N) (Real.sin (q.v*t) • q.Y + q.tail t)

variable {G : BulkOp} {p q : Tone} {P : ℝ}

theorem Valid.pair_rule (h : Valid G p) (k : Valid G q) (t : ℝ) :
    p.mix' q t + (1/2:ℝ) • p.cross q t = diag p.v q.v • p.weight q := by
  obtain ⟨h₁,h₂⟩ := real_parts h.pos k.pos t
  rw [mix',cross,tail,h₁,h₂,Complex.coe_smul,Complex.coe_smul,← smul_add,weight]
  simp only [br_scale,br_scale']
  module

theorem Valid.sym (h : Valid G p) (k : Valid G q) (t : ℝ) :
    star (p.mix q t) = p.mix q t ∧ star (p.mix' q t) = p.mix' q t := by
  have hl := star_right h.hn (show star (q.Y+q.R) = -(q.Y+q.R) by rw [star_add,k.hy,k.hr,neg_add])
  have he := star_left h.hm k.hx
  obtain ⟨h₁,h₂⟩ := real_parts h.pos k.pos t
  constructor
  · simp only [mix,firstMix,lastMix,pri,si_real,star_add,star_smul,he,hl,star_neg,star_sub,
      star_div₀,Complex.star_def,Complex.conj_ofReal,map_ofNat]
  rw [mix',h₁,h₂,star_add,star_smul,star_smul,he,hl]
  simp only [Complex.star_def,Complex.conj_ofReal]

end Tone

variable {ι : Type} [Fintype ι] {G : BulkOp} {T : ι → Tone} {P : ℝ}

def force (T : ι → Tone) (z : ℂ) := ∑ i, (T i).drive z
def fast (T : ι → Tone) (z : ℂ) := ∑ i, (T i).main z
def fast' (T : ι → Tone) (z : ℂ) := ∑ i, (T i).main' z
def slow (T : ι → Tone) (z : ℂ) := ∑ i, ∑ j, (T i).mix (T j) z
def slow' (T : ι → Tone) (z : ℂ) := ∑ i, ∑ j, (T i).mix' (T j) z
def leftOver (T : ι → Tone) (t : ℝ) := ∑ i, (T i).tail t
def effect (T : ι → Tone) := ∑ i, (T i).boost

structure Chord (G : BulkOp) (T : ι → Tone) (P : ℝ) : Prop where
  valid : ∀ i, (T i).Valid G
  period : ∀ i, EvenTone P (T i).v
  distinct : Function.Injective fun i => (T i).v

namespace Chord

theorem combo (h : Chord G T P) (t : ℝ) :
    slow' T t + (1/2:ℝ) • (∑ i, ∑ j, (T i).cross (T j) t) = effect T := by
  rw [slow',smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum,← sum_add_distrib]
  simp_rw [fun j => (h.valid i).pair_rule (h.valid j)]
  rw [sum_eq_single i]
  · rw [diag,ite_eq_left rfl]; rfl
  · intro j _ hj
    rw [diag,ite_eq_right (fun he => hj (h.distinct he.symm)),zero_smul]
  simp

theorem vanish (h : Chord G T P) : Tied (fast T) (slow T) P := by
  have hh (u : ℝ) (hu : ∀ i, EvenTone u (T i).v) :
      star (fast T u) = -fast T u ∧ slow T u = 0 := by
    unfold fast slow
    rw [star_sum,← sum_neg_distrib]
    exact ⟨sum_congr rfl fun i _ => (h.valid i).initial (hu i),
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Tone.vanish (hu i) (hu j)⟩
  exact ⟨hh P h.period,by simpa using hh 0 (fun i => by simp [EvenTone])⟩

theorem reflect (h : Chord G T P) (t : ℝ) : star (force T t) = force T ((P-t:ℝ):ℂ) := by
  rw [force,star_sum]
  exact sum_congr rfl fun i _ => (h.valid i).reflect (h.period i) t

end Chord

end XY.Square.Pulse
