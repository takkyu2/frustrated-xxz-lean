"""Target declarations for the sharpened rotated-window derivative jump and finite spectral resolution threshold."""
HYPOTHESIS = """
    (h : ∃ ω, Ground (1/2) 1 0 ω ∧ 81/10000 ≤ bX ω + bY ω + bZ ω)"""
THRESHOLD = """/-- Whenever the torus side length times the anisotropy step satisfies the explicit threshold,
independently chosen normalized ground vectors at 1 - d and 1 + d resolve at least half of the guaranteed jump. -/
theorem finite_resolution{premise} :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^3831 ≤ jump g ∧
      ∀ (L : ℕ) (d : ℝ), Even (L+3) → 0 < d → d ≤ 1 →
        96 ≤ (1/2:ℝ)^3831 * (((L:ℝ)+3)*d) →
      ∀ ψ φ : Wave (Site L), mass ψ = 1 → mass φ = 1 →
        hamiltonian L g (1-d) *ᵥ ψ = (lowest L g (1-d):ℂ) • ψ →
        hamiltonian L g (1+d) *ᵥ φ = (lowest L g (1+d):ℂ) • φ →
        (1/2:ℝ)^3832 ≤ slope (densityL L g) (1-d) 1 - slope (densityL L g) 1 (1+d) ∧
        (1/2:ℝ)^3832 ≤ longitudinal g ψ - longitudinal g φ :="""
PROOF = """by
  obtain ⟨_,c,hc,hu,hw⟩ := {gap}
  refine ⟨c,hc,hu,fun g hg hl => ⟨(hw g hg hl).1,?_⟩⟩
  intro L d he hd hd' hs ψ φ hm hn hp hq
  have hx := ((ground_spectrum he g (1-d)).2.2.2 ψ hm).mpr hp
  have hy := ((ground_spectrum he g (1+d)).2.2.2 φ hn).mpr hq
  have h₁ := resolved_gap he hd hd' hx hy
  have h₂ := FrustratedXXZ.Slant.scale hg (hl.trans hu) hd hs (hw g hg hl).1
  exact ⟨h₂.trans h₁.1,h₂.trans (h₁.1.trans h₁.2)⟩"""


def include(source, solution, core):
    if "theorem three_limits" not in source or "(1/2:ℝ)^15144" not in source:
        raise ValueError("Expected a spectral interface with the original jump estimate")
    head = source[:source.index("\nend J1J2")].rstrip() + "\n\n"
    head = head.replace("^15144", "^3830").replace("^15145", "^3831")
    if solution:
        if head.count("public import J1J2.CuspConclusion") != 1:
            raise ValueError("Expected exactly one import of the derivative estimate")
        head = head.replace("J1J2.CuspConclusion", "J1J2.SlantConclusion")
        head = head.replace("FrustratedXXZ.explicit_jump", "FrustratedXXZ.Slant.explicit_jump")
    head += THRESHOLD.format(premise=HYPOTHESIS if core else "") + "\n  "
    head += PROOF.format(gap="quantitative_transfer h" if core else "explicit_jump") if solution else "sorry"
    return head + "\n\nend J1J2\n"
