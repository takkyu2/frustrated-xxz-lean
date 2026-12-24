module

public import XXZ.Harmonics

/-!
# Exact time-independent symmetric part of the transformed generator through degree two
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {G : BulkOp} {T : ι → Tone} {P : ℝ}

theorem bracket_sum (B : BulkOp) (A : ι → BulkOp) :
    bracket (∑ i, A i) B = ∑ i, bracket (A i) B := by
  simp only [bracket,sum_sub_distrib,sum_mul,mul_sum]

theorem sum_bracket (A : BulkOp) (B : ι → BulkOp) :
    bracket A (∑ i, B i) = ∑ i, bracket A (B i) :=
  map_sum (comm A) _ _

namespace Chord

theorem row (h : Chord G T P) (t : ℝ) :
    residual G (force T t) (fast T t) (fast' T t) = leftOver T t := by
  rw [residual,force,fast,fast',bracket_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (h.valid i).res t

theorem skew (h : Chord G T P) (t : ℝ) : star (leftOver T t) = -leftOver T t := by
  rw [leftOver,star_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [Tone.tail,star_smul,star_trivial,(h.valid i).hr,smul_neg]

theorem slow_sym (h : Chord G T P) (t : ℝ) :
    star (slow T t) = slow T t ∧ star (slow' T t) = slow' T t := by
  simp only [slow,slow',star_sum]
  constructor
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      ((h.valid i).sym (h.valid j) t).1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    ((h.valid i).sym (h.valid j) t).2

set_option maxHeartbeats 600000 in
theorem column (h : Chord G T P) (hg : star G = G) (B : BulkOp) (t : ℝ) :
    sym (induced G (force T t) B (fast T t) (fast' T t) (slow T t) (slow' T t)) =
      sym B + effect T := by
  let X := ∑ i, Real.cos ((T i).v*t) • (T i).X
  let Y := ∑ i, Real.sin ((T i).v*t) • (T i).Y
  let M := ∑ i, Real.cos ((T i).v*t) • (T i).M
  let N := ∑ i, Real.sin ((T i).v*t) • (T i).N
  have hx : star X = X := by
    unfold X; rw [star_sum]
    exact sum_congr rfl fun i _ => by rw [star_smul,star_trivial,(h.valid i).hx]
  have hy : star Y = -Y := by
    unfold Y; rw [star_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [star_smul,star_trivial,(h.valid i).hy,smul_neg]
  have hm : star M = -M := by
    unfold M; rw [star_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [star_smul,star_trivial,(h.valid i).hm,smul_neg]
  have hn : star N = N := by
    unfold N; rw [star_sum]
    exact sum_congr rfl fun i _ => by rw [star_smul,star_trivial,(h.valid i).hn]
  have hf : force T t = X+Y := by simp only [force,X,Y,Tone.drive_eq,sum_add_distrib]
  have hu : fast T t = M+N := by simp only [fast,M,N,Tone.main_eq,sum_add_distrib]
  have hr := h.row t
  rw [hf,hu] at hr
  have he : bracket M X + bracket N (Y+leftOver T t) = ∑ i, ∑ j, (T i).cross (T j) t := by
    unfold M N X Y leftOver
    rw [← sum_add_distrib]
    rw [bracket_sum,bracket_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_bracket,sum_bracket,← sum_add_distrib]
    rfl
  rw [hf,hu,rectify hg hx hy (h.skew t) hm hn (h.slow_sym t).1 (h.slow_sym t).2 hr,
    he,add_assoc,h.combo]

theorem wired (h : Chord G T P) (hg : LocalSum G) {B B' : Signal} (hb : Mode B B') :
    Wired G (force T) B (fast T) (fast' T) (slow T) (slow' T) := by
  have hh := Mode.sum univ (fun i _ => (h.valid i).wave)
  exact ⟨hh.diff,hb.diff,hg,hh.first,hb.first,Mode.sum univ (fun i _ => (h.valid i).top),
    Mode.sum univ (fun i _ => Mode.sum univ (fun j _ => (h.valid i).pair (h.valid j)))⟩

theorem recipe (h : Chord G T P) (hg : LocalSum G) (hs : star G = G)
    {B B' : Signal} (hb : Mode B B') {J : ℝ → BulkOp} (hj : ∀ z, sym (B z) = J z.re)
    {Ω : Set ℂ} (hr : Runs G (force T) B P Ω) (M : ℝ) :
    Recipe G (build G (force T) B (fast T) (slow T)) (fun x => J x + effect T)
      (fun t => fine G (leftOver T t)) P M Ω :=
  (h.wired hg hb).recipe hs h.vanish hr h.row h.skew
    (fun t z => by rw [h.column hs,hj]) M

end Chord

end XY.Square.Pulse
