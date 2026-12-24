module

public import J1J2.DiamondCurve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond

open Sector Stencil TorusFee

variable {ω : State} {K g c d e f Q x : ℝ}

namespace Blue

def target : Stencil.Trace := ⟨561881840,1359500463,1349510995,953817940,1543038550,913954579,538986024,1381751676,672934743⟩
def fee : Fee := ⟨86082957,70780490,68555264,5910000,249286,2249429⟩
def trial : Trial := ⟨0.268315455,0.057217430,0.208403675,0.009245668⟩
def strip : Window :=
  ⟨target, fee, 17110064511885223113/18446744073709551616, 1/5000, trial, 5.523239⟩

def tip : Facet := ⟨111257306848,-1769462721,-35697637225,522718777,11077760000⟩
def start : Facet := ⟨111257356384,-1769512256,-30517276918,443895332,11555059207⟩

set_option maxHeartbeats 1800000

theorem start0
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : start.active c d e f Q) : 0 ≤ strip.margin 0 0.255 c d e f Q := by
  norm_num [Window.margin,strip,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,start] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem start1
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : start.active c d e f Q) : 0 ≤ strip.margin (1/2000) 0.255 c d e f Q := by
  norm_num [Window.margin,strip,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,start] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem tip0
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : tip.active c d e f Q) : 0 ≤ strip.margin 0 0.305 c d e f Q := by
  norm_num [Window.margin,strip,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,tip] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem tip1
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : tip.active c d e f Q) : 0 ≤ strip.margin (1/2000) 0.305 c d e f Q := by
  norm_num [Window.margin,strip,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,tip] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem margin (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0.255 ≤ g) (hg' : g ≤ 0.305)
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (hl : start.active c d e f Q) (hr : tip.active c d e f Q) :
    0 ≤ strip.margin K g c d e f Q := by
  apply Window.join (l:=0.255) (u:=0.305) (by decide) hg hg' (by norm_num)
  · exact Window.sweep hk hk' (start0 hc hd he hf hl) (start1 hc hd he hf hl)
  exact Window.sweep hk hk' (tip0 hc hd he hf hr) (tip1 hc hd he hf hr)

end Blue

end Diamond
end FrustratedXXZ
