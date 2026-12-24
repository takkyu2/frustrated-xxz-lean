module

public import J1J2.MomentRate
public import J1J2.MomentEven

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

open Sharp

variable {W : ℝ → ℝ → ℝ} {ω : State} {g K r X Y Z B H t β : ℝ}

def takeGrid (w : ℝ → ℝ → ℝ) := fun u v => w (u*v) (u^2+v^2-1)

structure Totals (W : ℝ → ℝ → ℝ) (X Y Z B H : ℝ) : Prop where
  primary : Sums (takeGrid W) X
  first : Sums (takeGrid fun x y => W x y*x) Y
  side : Sums (takeGrid fun x y => W x y*y) Z
  improve : Sums (takeGrid fun x y => W x y*base x y) B
  second : Sums (takeGrid fun x y => W x y*boost x y) H

def total (K g r c d e f X Y Z B H : ℝ) :=
  (c+K*d-g*(e+K*f))*X+(d+K*c)*Y+g*(f+K*e)*Z+r^2*(X-g*B-g^2*H)/(1-2*g)

theorem Totals.combined (a : Totals W X Y Z B H) (hb : Balanced ω) :
    Sums (takeGrid (fun x y => W x y*(radial ω K g x y+r^2*rate g x y)))
      (total K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z B H) := by
  let c := cNN ω
  let d := dNN ω
  let e := cDiag ω
  let f := dDiag ω
  let s := r^2/(1-2*g)
  have h := ((((a.primary.scale (c+K*d-g*(e+K*f)+s)).add
    (a.first.scale (d+K*c))).add (a.side.scale (g*(f+K*e)))).add
    (a.improve.scale (-(s*g)))).add (a.second.scale (-(s*g^2)))
  apply h.congr
  · intro u v
    dsimp only [takeGrid]
    rw [radial_eq hb]
    unfold costScalar c d e f rate s
    ring
  unfold total c d e f s
  ring

theorem Totals.order (a : Totals W X Y Z B H)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 < r)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) (hw' : Weight W)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t))
    (hc : total K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z B H ≤ 4*r*(t-β)) :
    β ≤ bx ω := by
  obtain ⟨v,hv,ha⟩ := a.combined (g:=g) (K:=K) (r:=r) hb
  by_contra! h
  obtain ⟨P,hp,hp'⟩ := exists_between (hc.trans_lt
    (mul_lt_mul_of_pos_left (sub_lt_sub_left h t) (show 0 < 4*r by positivity)))
  have hpay : Pays W (rate g) ω K g r P := by
    filter_upwards [hv.eventually (gt_mem_nhds hp)] with n hn
    refine ⟨fun i => 2*i, v n, tend_double,?_,hn.le⟩
    let F := fun x y => W x y * (poly (2*n) x * (radial ω K g x y+r^2*rate g x y))
    have hs : Average (takeGrid F) (v n) := by
      apply (ha n).congr
      · intro u w
        dsimp only [F,takeGrid]
        ring
      rfl
    exact (hs.comp tend_double).congr fun i => (change_grid
      (L:=2*i) (show Odd (2*i+3) from ⟨i+1,by omega⟩) F).symm
  have hh := hpay.order hw' (rate_price hg hu) hk hg hu hr hw hR
  rw [sub_le_comm,le_div_iff₀ (by positivity)] at hh
  exact hp'.not_ge (by rwa [mul_comm])

end TorusFee.Moment
end FrustratedXXZ
