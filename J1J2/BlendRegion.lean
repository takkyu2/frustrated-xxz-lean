module

public import J1J2.BlendPrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


/-- Segment at constant anisotropy whose two endpoints may use different trial states,
Fourier multipliers, cluster inequalities, and normalizations. -/
structure Edge where
  k : ℤ
  high : ℤ
  low : ℤ
  top : Card
  bottom : Card

namespace Edge

def left (a : Edge) : Point := ⟨a.k,a.high,a.top⟩
def right (a : Edge) : Point := ⟨a.k,a.low,a.bottom⟩

def valid (a : Edge) (β : ℝ) := Excludes β a.left ∧ Excludes β a.right

def box (a b : Edge) : Fin 4 → Point := ![a.left,a.right,b.left,b.right]

def coord (a : Edge) := (a.k:ℝ)/3000000
def hi (a : Edge) := (a.high:ℝ)/3000000
def lo (a : Edge) := (a.low:ℝ)/3000000

def mix (t x y : ℝ) := (1-t)*x+t*y

theorem segment {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mix t a b = x := by
  rcases lt_or_eq_of_le (ha.trans hb) with he|he
  · refine ⟨(x-a)/(b-a),div_nonneg (by linarith) (by linarith),
      (div_le_iff₀ (by linarith : 0 < b-a)).mpr (by linarith),?_⟩
    unfold mix
    field_simp
    ring
  exact ⟨0,le_rfl,zero_le_one,by simp only [mix]; linarith⟩

variable {a b : Edge} {t : ℝ}

theorem encloses (ht : 0 ≤ t) (hu : t ≤ 1)
    (hk : mix t a.coord b.coord = K)
    (hl : mix t a.lo b.lo ≤ g) (hh : g ≤ mix t a.hi b.hi) :
    Encloses (a.box b) K g := by
  obtain ⟨z,hz,hw,rfl⟩ := segment hl hh
  have ht' := sub_nonneg.mpr hu
  have hz' := sub_nonneg.mpr hw
  refine ⟨![(1-t)*z,(1-t)*(1-z),t*z,t*(1-z)],⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_succ]
    ring
  · rw [← hk]
    simp [avg,Fin.sum_univ_succ,box,coord,Point.anis,left,right,mix]
    ring
  · simp [avg,Fin.sum_univ_succ,box,lo,hi,Point.ratio,left,right,mix]
    ring

theorem bound {β : ℝ} (ha : a.valid β) (hb : b.valid β)
    (ho : Verified (cells (a.box b)))
    (ht : 0 ≤ t) (hu : t ≤ 1) (hK : mix t a.coord b.coord = K)
    (hl : mix t a.lo b.lo ≤ g) (hh : g ≤ mix t a.hi b.hi)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hf : Balanced ω) (hs : XY.Symmetric ω) :
    β ≤ bx ω := by
  refine floor ?_ ho (encloses ht hu hK hl hh) hk hk' hg hg' hw hf hs
  intro i
  fin_cases i
  · exact ha.1
  · exact ha.2
  · exact hb.1
  · exact hb.2

end Edge

end Blend
end FrustratedXXZ
