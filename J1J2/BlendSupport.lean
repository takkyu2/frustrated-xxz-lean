module

public import J1J2.BlendPrice
public import J1J2.SeamPrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

open Diamond Stencil TorusFee


theorem trial0 : Affordable ⟨268315455,57217430,208403675,9245668⟩ := by
  intro K g ω hk hg hw
  have hp := Seam.SampleXY.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleXY.price,Seam.Terms.atPoint] at hp
  norm_num [Test.trial,Trial.excess]
  linarith only [hp]

theorem trial1 : Affordable ⟨266857543,60664206,204361765,10177862⟩ := by
  intro K g ω hk hg hw
  have hp := Seam.SampleLow.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleLow.price,Seam.Terms.atPoint] at hp
  norm_num [Test.trial,Trial.excess]
  linarith only [hp]

theorem trial2 : Affordable ⟨264633035,64478974,199039420,12905912⟩ := by
  intro K g ω hk hg hw
  have hp := Seam.SampleHalf.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleHalf.price,Seam.Terms.atPoint] at hp
  norm_num [Test.trial,Trial.excess]
  linarith only [hp]

theorem trial3 : Affordable ⟨262880000,67143464,195675058,15950177⟩ := by
  intro K g ω hk hg hw
  have hp := Seam.SampleHigh.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleHigh.price,Seam.Terms.atPoint] at hp
  norm_num [Test.trial,Trial.excess]
  linarith only [hp]

end Blend
end FrustratedXXZ
