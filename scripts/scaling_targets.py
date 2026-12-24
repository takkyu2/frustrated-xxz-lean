"""Target declarations for finite-volume surface bounds and joint scaling limits."""

DEFS = """
/-- Per-site expectation value of the nearest-neighbor and diagonal longitudinal bond layers on a finite torus. -/
def longitudinal {L : ℕ} (g : ℝ) (ψ : Wave (Site L)) :=
  torusEnergy 0 1 g ψ / Fintype.card (Site L)

/-- Finite-torus squared staggered spin averages in the order (X, Y, Z). -/
def intensities {L : ℕ} (ψ : Wave (Site L)) :=
  (staggeredSq spinX ψ, staggeredSq spinY ψ, staggeredSq spinZ ψ)
"""

RESULTS = [
("""theorem surface_error {L : ℕ} (h : Even (L+3)) (g η : ℝ) :
    |densityL L g η - energyDensity g η| ≤ (1+|η|)*(4+8*|g|)/((L:ℝ)+3) :=""",
"FrustratedXXZ.Surface.spectral_cost h g η"),
("""/-- Finite-torus secant differences and ground-state longitudinal bond energy differences bound the
thermodynamic jump from above up to an explicit surface error, without assuming a lower bound on the jump. -/
theorem resolved_gap {L : ℕ} {g d : ℝ} {ψ φ : Wave (Site L)}
    (he : Even (L+3)) (hd : 0 < d) (hu : d ≤ 1)
    (hp : TorusGround (1/2) (1-d) g ψ) (hq : TorusGround (1/2) (1+d) g φ) :
    jump g - 8*(4+8*|g|)/(((L:ℝ)+3)*d) ≤
      slope (densityL L g) (1-d) 1 - slope (densityL L g) 1 (1+d) ∧
    slope (densityL L g) (1-d) 1 - slope (densityL L g) 1 (1+d) ≤
      longitudinal g ψ - longitudinal g φ :=""",
"FrustratedXXZ.Surface.spectral_separation he hd hu hp hq"),
("""/-- For any sequence of diagonal couplings, there exist diverging even torus sizes, vanishing anisotropy
increments with m d → ∞, and simultaneous finite-torus ground vectors at 1 - d, 1, and 1 + d. -/
theorem scaling_witness (V : ℕ → ℝ) :
    ∃ (N : ℕ → ℕ) (D : ℕ → ℝ) (φ ξ ζ : ∀ n, Wave (Site (N n))),
      Tendsto N atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop ∧
      ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
        TorusGround (1/2) (1-D n) (V n) (φ n) ∧ TorusGround (1/2) 1 (V n) (ξ n) ∧
        TorusGround (1/2) (1+D n) (V n) (ζ n) :=""",
"FrustratedXXZ.Surface.witness V"),
("""/-- In the joint limit d → 0 and m d → ∞ at fixed 0 ≤ g < 1/2, both finite-torus secants and ground-state
longitudinal bond energies converge to the thermodynamic one-sided derivatives. -/
theorem slope_limits {g : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ} {φ ξ : ∀ n, Wave (Site (N n))}
    (hg : 0 ≤ g) (hu : g < 1/2) (hn : Tendsto N atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
      TorusGround (1/2) (1-D n) g (φ n) ∧ TorusGround (1/2) (1+D n) g (ξ n)) :
    Tendsto (fun n => slope (densityL (N n) g) (1-D n) 1) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => slope (densityL (N n) g) 1 (1+D n)) atTop (𝓝 (rightRate g)) ∧
    Tendsto (fun n => longitudinal g (φ n)) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => longitudinal g (ξ n)) atTop (𝓝 (rightRate g)) :=""",
"FrustratedXXZ.Surface.limits (φ:=φ) (ξ:=ξ) hg hu hn hd hs h")
]

TRIPLET = """/-- In the joint scaling limit as g → 0 at any rate independent of torus size and anisotropy increment,
the finite squared staggered spin triples converge to (R/2, R/2, 0), (R/3, R/3, R/3), and (0, 0, R). -/
theorem three_limits :
    ∃ R : ℝ, FLOOR ≤ R ∧ (∀ ω, Ground (1/2) 1 0 ω → bX ω + bY ω + bZ ω = R) ∧
    ∀ (N : ℕ → ℕ) (D V : ℕ → ℝ) (φ ξ ζ : ∀ n, Wave (Site (N n))),
      Tendsto N atTop atTop → Tendsto D atTop (𝓝 0) → Tendsto V atTop (𝓝 0) →
      Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop →
      (∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧ 0 ≤ V n ∧ V n < 1/2 ∧
        TorusGround (1/2) (1-D n) (V n) (φ n) ∧ TorusGround (1/2) 1 (V n) (ξ n) ∧
        TorusGround (1/2) (1+D n) (V n) (ζ n)) →
      Tendsto (fun n => intensities (φ n)) atTop (𝓝 (R/2,R/2,0)) ∧
      Tendsto (fun n => intensities (ξ n)) atTop (𝓝 (R/3,R/3,R/3)) ∧
      Tendsto (fun n => intensities (ζ n)) atTop (𝓝 (0,0,R)) :="""
PROOF = """by
  exact ⟨FrustratedXXZ.radiusSq,FrustratedXXZ.FLOOR,fun _ h => FrustratedXXZ.isotropic_sum h,
    fun N D V φ ξ ζ hn hd hv hs h =>
      FrustratedXXZ.Surface.triplet (φ:=φ) (ξ:=ξ) (ζ:=ζ) hn hd hv hs h⟩"""


def include(source, solution, core):
    head = source[:source.index("\nend J1J2")].rstrip()+"\n\n"
    marker = "theorem finite_gaussian" if core else "/-- Simultaneous Gaussian"
    if marker not in head:
        marker = "theorem box_limit"
    if head.count(marker) != 1:
        raise ValueError("Cannot locate the end of the physical model")
    head = head.replace(marker, DEFS.strip()+"\n\n"+marker)
    if solution:
        head = head.replace("public import Mathlib\n",
                            "public import Mathlib\npublic import J1J2.SurfaceWitness\n")
    result = TRIPLET.replace("FLOOR", "0" if core else "81/10000")
    witness = PROOF.replace("FLOOR", "Surface.weight_nonneg" if core else "radius_floor")
    for statement,proof in RESULTS+[(result,witness)]:
        head += statement+"\n  "+(proof if solution else "sorry")+"\n\n"
    return head+"end J1J2\n"
