module

public import XXZ.Wiring

/-!
# Assembling the finite comparison from identities of operator families
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {G : BulkOp} {A B U U' V V' : Signal} {P M : ℝ}

def Runs (G : BulkOp) (A B : Signal) (P : ℝ) (Ω : Set ℂ := Ray.right) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ L, Even (L+3) → Schedule
    (fun z (u : ℝ) => G L + s • A u L + s^2 • B z L) P Ω

def Tied (U V : Signal) (P : ℝ) :=
  (star (U P) = -U P ∧ V P = 0) ∧ (star (U 0) = -U 0 ∧ V 0 = 0)

theorem Tied.ends (ht : Tied U V P) (G : BulkOp) (A B : Signal) (L : ℕ) (s : ℝ) :
    Endpoints ((build G A B U V L).rotate s) P := by
  have he (r : ℂ) (h : star (U r) = -U r ∧ V r = 0) :
      (((build G A B U V L).rotate s) r)ᴴ = -((build G A B U V L).rotate s) r := by
    have hk : (U r L)ᴴ = -U r L := congrFun h.1 L
    simp [build,Waveform.rotate,h.2,conjTranspose_smul,hk]
  exact ⟨he _ ht.1,he _ ht.2⟩

theorem Wired.recipe (h : Wired G A B U U' V V') (hg : star G = G)
    (ht : Tied U V P) {Ω : Set ℂ} (hs : Runs G A B P Ω) {R J : ℝ → BulkOp}
    (hr : ∀ t : ℝ, residual G (A t) (U t) (U' t) = R t)
    (ha : ∀ t, star (R t) = -R t)
    (hj : ∀ (t : ℝ) (z : ℂ), sym (induced G (A t) (B z) (U t) (U' t) (V t) (V' t)) = J z.re)
    (M : ℝ) :
    Recipe G (build G A B U V) J (fun t => fine G (R t)) P M Ω := by
  have he (L z) (t : ℝ) :
      herm ((build G A B U V L).atTime z t).col = J z.re L := by
    rw [h.column,← sym_apply,hj]
  have hw (L : ℕ) : (build G A B U V L).Smooth := by
    refine ⟨h.x L,h.y L,h.U.diff L,h.V.diff L,?_,?_⟩
    · intro z t
      refine ⟨show (G L).IsHermitian from congrFun hg L,?_⟩
      rw [h.row,hr]
      exact congrFun (ha t) L
    intro z t
    rw [he]
    simpa using (he L z 0).symm
  have hm (L) (s : ℝ) (z : ℂ) :
      (build G A B U V L).Objective s z = G L + s^2 • J z.re L := by
    rw [Waveform.Objective,Frame.target,show herm ((build G A B U V L).atTime z 0).col = _
      from by simpa only [Complex.ofReal_zero] using he L z 0]
    rfl
  refine ⟨fun _ => rfl,hm,?_,?_⟩
  · intro L z t
    rw [Frame.correction,h.row,hr]
    rfl
  obtain ⟨d,C,hc,hb⟩ := h.bounded M P
  refine ⟨d,C,hc,?_⟩
  filter_upwards [hs] with s hs' L hl
  exact ⟨hw L,ht.ends _ _ _ _ _,hs' L hl,fun z => by rw [hm,hm,Complex.ofReal_re],hb _⟩

end XY.Square.Pulse
