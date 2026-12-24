module

public import J1J2.StencilBound
public import J1J2.PlaneXYBillX
public import J1J2.PlaneXYBillY
public import J1J2.PlaneXYBillZ
public import J1J2.PlaneXYBillP
public import J1J2.PlaneXYBillB
public import J1J2.PlaneXYBillH
public import J1J2.PlaneXYAB
public import J1J2.PlaneXYEE

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic



namespace PlaneXY

open H64

def basis : Frame := ⟨18,4,82,2147483648,4294967296,a,b,e,z,aa,bb,bz,zz,ab,ee⟩

def fee : Fee := ⟨86082957,70780490,68555264,5910000,249286,2249429⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem valid : basis.Checked bank fee := by
  refine ⟨by decide,?_,by decide,aa_ok,bb_ok,bz_ok,zz_ok,ab_ok,ee_ok,?_,?_,?_,?_,?_,?_⟩
  · change 0 ≤ total 18 ab
    rw [mass_eq]
    decide
  · simp only [basis,fee,billX]
    decide +kernel
  · simp only [basis,fee,billY]
    decide +kernel
  · simp only [basis,fee,billZ]
    decide +kernel
  · simp only [basis,fee,billP]
    decide +kernel
  · simp only [basis,fee,billB]
    decide +kernel
  · simp only [basis,fee,billH]
    decide +kernel

theorem weight : basis.weight = 17110064511885223113/18446744073709551616 := by
  change (total 18 ab:ℝ) / (4294967296:ℤ)^2 = _
  rw [mass_eq]
  norm_num

end PlaneXY

end Stencil
end FrustratedXXZ
