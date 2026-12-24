module

public import XXZ.Observe

/-!
# Stationarity and passivity for intensive matrix elements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {v : Trial ι} {l : Filter ι} {u : Ultrafilter ι}
    {w : Observer} {G A B : BulkOp} {d : ℕ} {a : ℝ}

theorem LocalSum.tight (h : LocalSum A) (s : Scale ι) :
    Tight s 0 (fun i => A (s.L i)) := by
  obtain ⟨d,C,h⟩ := h
  exact Tight.at_zero (h 0).1 (fun _ => h _)

def diff2 (A G : BulkOp) (s : ℝ) :=
  s • bracket A G + (s^2/2) • bracket A (bracket A G)

theorem taylor (ha : LocalSum A) (hg : LocalSum G) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ L, ‖exp (s • A L) * G L * exp (-(s • A L)) -
      (G L + diff2 A G s L)‖ ≤ C * s^3 * volume L := by
  let v := unrestricted (id : ℕ → ℕ)
  obtain ⟨C,_,h⟩ := ((ha.tight v).inc.conjugate (hg.tight v)).bound
  refine ⟨C,?_⟩
  filter_upwards [unrestricted_all h] with s hs L
  have he := hs L
  change ‖exp (s • A L) * G L * exp (-(s • A L)) - G L - adOp (s • A L) (G L) -
    (1/2:ℝ) • adOp (s • A L) (adOp (s • A L) (G L))‖ ≤ C*s^3*volume L at he
  convert he using 2
  simp only [diff2,Pi.add_apply,Pi.smul_apply,bracket_apply,adOp,Matrix.mul_smul,Matrix.smul_mul,
    mul_sub,sub_mul,smul_sub]
  module

theorem rotated_cap (A G : Op (Site d)) (ha : Aᴴ = -A) :
    Cap (exp A * G * exp (-A)) (crest G) := by
  intro ψ
  have he : (exp (-A))ᴴ = exp A := by
    rw [← exp_conjTranspose,conjTranspose_neg,ha,neg_neg]
  have hh := (crest_spec G).1 (exp (-A) *ᵥ ψ)
  rw [← val_post,← val_square,he,cancel_exp,val_one] at hh
  exact hh

theorem Trial.estimate (v : Trial ι) (i : ι) {s C : ℝ} (hs : star A = -A)
    (he : ∀ L, ‖exp (s • A L) * G L * exp (-(s • A L)) -
      (G L + diff2 A G s L)‖ ≤ C * s^3 * volume L) :
    v.read (diff2 A G s) i ≤ v.loss G i + C*s^3 := by
  let L := v.L i
  let B := s • A L
  let T := exp B * G L * exp (-B)
  have hb : Bᴴ = -B := by
    have hh : (A L)ᴴ = -A L := congrFun hs L
    rw [show B = s • A L from rfl,conjTranspose_smul,star_trivial,hh,smul_neg]
  have hh := (rotated_cap B (G L) hb).mean_le (v.unit i)
  have hk : ‖G L + diff2 A G s L - T‖ ≤ C*s^3*volume L :=
    (norm_sub_rev _ _).le.trans (he L)
  have hm := mean_le_norm (v.unit i) (G L + diff2 A G s L - T)
  rw [mean,moment_sub,moment_add,Complex.sub_re,Complex.add_re] at hm
  unfold Trial.loss Trial.read
  rw [← sub_div,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (volume_pos _)]
  unfold mean T L at *
  linarith

variable [l.NeBot]

theorem Watches.first (h : Watches v l w) (hg : LocalSum G)
    (hw : Tendsto (v.loss G) l (𝓝 0)) (ha : LocalSum A) (hs : star A = -A) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      s * w (bracket A G) + s^2/2 * w (bracket A (bracket A G)) ≤ C*s^3 := by
  obtain ⟨C,hc⟩ := taylor ha hg
  refine ⟨C,?_⟩
  filter_upwards [hc] with s hi
  have hi' : LocalSum (diff2 A G s) := ((ha.br hg).real _).add ((ha.br (ha.br hg)).real _)
  have he := le_of_tendsto_of_tendsto (h _ hi') (hw.add_const (C*s^3))
    (Eventually.of_forall fun i => v.estimate i hs hi)
  simpa [diff2] using he

end XY.Square.Pulse
