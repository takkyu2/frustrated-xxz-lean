"""Generate publication-ready formalization.yaml and README.md for assembled targets."""
import json

SQUARE_XXZ_URL = "https://github.com/takkyu2/square-xxz-lean/tree/6aba3acc6e205d384d44f62d09d2c8766e296099"
BH_BEC_URL = "https://github.com/takkyu2/cubic-bose-hubbard-bec-lean/tree/7a1e0cbc6633c42036516b65c4211b0ca1f0aad2"
AUTHOR = {
    "name": "Kou Misaki",
    "github": "takkyu2",
    "orcid": "0009-0002-7439-7066",
}
MAINTAINER = "Kou Misaki"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

BACKGROUND_SOURCES = [
    {
        "title": "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions",
        "authors": ["Freeman J. Dyson", "Elliott H. Lieb", "Barry Simon"],
        "type": "paper",
        "relationship": "background",
        "id": "https://doi.org/10.1007/BF01106729",
        "location": "Journal of Statistical Physics 18 (1978), 335–383",
        "note": "Foundational reflection-positivity and infrared-bound framework for quantum lattice spin systems. No theorem from this paper is assumed.",
    },
    {
        "title": "The XY model has long-range order for all spins and all dimensions greater than one",
        "authors": ["Tom Kennedy", "Elliott H. Lieb", "B. Sriram Shastry"],
        "type": "paper",
        "relationship": "background",
        "id": "https://doi.org/10.1103/PhysRevLett.61.2582",
        "location": "Physical Review Letters 61 (1988), 2582–2584",
        "note": "Historical proof of ground-state long-range order in the two-dimensional spin-1/2 XY model. No theorem from this paper is assumed.",
    },
    {
        "title": "Existence of long-range order in the XXZ model",
        "authors": ["Kenn Kubo", "Tatsuya Kishi"],
        "type": "paper",
        "relationship": "background",
        "id": "https://doi.org/10.1103/PhysRevLett.61.2585",
        "location": "Physical Review Letters 61 (1988), 2585–2587",
        "note": "Historical proof of ground-state long-range order in the two-dimensional spin-1/2 XXZ model away from isotropy. No theorem from this paper is assumed.",
    },
    {
        "title": "Ground State Properties of a Fully Frustrated Quantum Spin System",
        "authors": ["Elliott H. Lieb", "Peter Schupp"],
        "type": "paper",
        "relationship": "background",
        "id": "https://doi.org/10.1103/PhysRevLett.83.5362",
        "location": "Physical Review Letters 83 (1999), 5362–5365",
        "note": "Reflection positivity across lines of sites on frustrated lattices. No theorem from this paper is assumed.",
    },
    {
        "title": "Some properties of frustrated spin systems: extensions and applications of Lieb-Schupp approach",
        "authors": ["Jacek Wojtkiewicz"],
        "type": "paper",
        "relationship": "background",
        "id": "https://doi.org/10.1140/epjb/e2005-00150-3",
        "location": "European Physical Journal B 44 (2005), 501–507",
        "note": "Application of Lieb–Schupp reflection positivity to the isotropic J₁–J₂ Heisenberg model for J₂/J₁ ≤ 1/2. No theorem from this paper is assumed.",
    },
]


def describe(names):
    main = set(names)
    if not main or len(main) != len(names):
        raise ValueError("A nonempty, duplicate-free target list is required")
    title = "Néel Order and the First-Order Anisotropy Transition in the Square-Lattice Spin-1/2 J₁–J₂ XXZ Model"
    results = []
    limits = []
    if "J1J2.isotropic_floor" in main:
        results.append(
            "For the zero-temperature, zero-field spin-1/2 J₁–J₂ XXZ antiferromagnet on the "
            "two-dimensional square lattice (J₁ = 1, g = J₂/J₁, anisotropy η ≥ 0), a positive "
            "interval of diagonal couplings 0 ≤ g ≤ c supports distinct left and right derivatives "
            "of the infinite-volume ground-state energy density e(g, η) with respect to η at the "
            "isotropic point η = 1."
        )
        if "J1J2.finite_resolution" in main:
            results.append(
                "The one-sided derivative jump satisfies ∂⁻_η e(g, 1) − ∂⁺_η e(g, 1) ≥ 2⁻³⁸³¹ "
                "uniformly on 0 ≤ g ≤ c, and ≥ 2⁻³⁸³⁰ at g = 0."
            )
        elif "J1J2.explicit_jump" in main:
            results.append(
                "The one-sided derivative jump satisfies ∂⁻_η e(g, 1) − ∂⁺_η e(g, 1) ≥ 2⁻¹⁵¹⁴⁵ "
                "uniformly on 0 ≤ g ≤ c, and ≥ 2⁻¹⁵¹⁴⁴ at g = 0."
            )
        if "J1J2.uniform_transition" in main:
            results.append(
                "A single coupling interval 0 ≤ g ≤ c covers all anisotropies η ≥ 0 simultaneously: "
                "for every translation-invariant energy-density minimizer, bX + bY ≥ 1/2000 for "
                "0 ≤ η < 1, bX + bY + bZ ≥ 1/2000 at η = 1, and bZ ≥ 1/4000 for η > 1."
            )
        else:
            results.append(
                "Near η = 1, the staggered Bragg lower bounds are bX + bY ≥ 1/200 for η < 1, "
                "bX + bY + bZ ≥ 1/125 at η = 1, and bZ ≥ 1/400 for η > 1."
            )
        limits.append(
            "The positive coupling radius c for the anisotropy cusp and uniform persistence is "
            "existential rather than numerically optimized, and no vanishing of the complementary "
            "Bragg components is asserted at fixed positive g."
        )
    if "J1J2.xy_interval" in main:
        title = "Transverse Néel Order in the Square-Lattice Spin-1/2 J₁–J₂ XXZ Model up to J₂/J₁ = 61/200"
        results.append(
            "Throughout the rectangle 0 ≤ η ≤ 1/2000 and 0 ≤ g ≤ 61/200, setting "
            "r(η) = 0.00115 − 1.7η ≥ 3/10000, every translation-invariant energy-density minimizer "
            "satisfies bX + bY ≥ 2r(η), every local limit of even periodic torus ground vectors "
            "satisfies bX = bY ≥ r(η), and finite-volume ground-state staggered expectations obey "
            "the uniform lower bound r(η) − ε for all sufficiently large even tori. At the XY line "
            "η = 0, r(0) = 23/20000."
        )
        limits.append(
            "For every coupling in the XY interval there exists a translation-invariant minimizer "
            "with bX = 0 and bY ≥ 23/10000, showing that component equality is specific to periodic "
            "limits rather than arbitrary translation-invariant minimizers."
        )
    if "J1J2.xy_order" in main:
        if "J1J2.full_G" in main:
            results.append(
                "Across the explicit easy-plane region 0 ≤ η ≤ 19/25 and 0 ≤ g ≤ U(η) (where U is "
                "a continuous concave piecewise-affine envelope containing the ten-knot piecewise-linear "
                "boundary G(η) from G(0) = 61/200 to G(19/25) = 1/500), every translation-invariant "
                "minimizer satisfies bX + bY ≥ 2/5000 and every local limit of even periodic torus "
                "ground vectors satisfies bX = bY ≥ 1/5000, with a region-uniform finite-volume "
                "size threshold."
            )
        else:
            results.append(
                "Across the explicit easy-plane subregion 0 ≤ η ≤ 0.63 and "
                "0 ≤ g ≤ (0.259 + 0.070 η/0.63)(1 − η/0.63), every translation-invariant minimizer "
                "satisfies bX + bY ≥ 2/5000 and every local limit of even periodic ground vectors "
                "satisfies bX = bY ≥ 1/5000."
            )
            limits.append(
                "This subset covers a compact easy-plane subregion; the two cusp transfer theorems "
                "in this subset take an explicit unfrustrated isotropic order hypothesis."
            )
        results.append(
            "These transverse bounds also hold on the XY rectangle 0 ≤ η ≤ 1/2000 and "
            "0 ≤ g ≤ 61/200."
        )
        limits.append(
            "The explicit coupling bound g ≤ 61/200 applies across the XY rectangle "
            "0 ≤ η ≤ 1/2000 (not near η = 1), and equality of the individual transverse "
            "weights bX = bY is proved for periodic limits rather than arbitrary "
            "translation-invariant minimizers."
        )
    if "J1J2.slope_criterion" in main:
        if "J1J2.quantitative_transfer" in main:
            title = "Ground Spectra and Anisotropy Derivatives in the Square-Lattice Spin-1/2 J₁–J₂ XXZ Model"
            results.append(
                "For all η ≥ 0 and 0 ≤ g < 1/2, the ground vector on every even torus of side "
                "length m = L + 3 ≥ 4 is unique up to phase. Whenever η > 0 and "
                "128(1 + g) ≤ (1 − 2g)η, every translation-invariant minimizer satisfies bZ ≥ 1/16."
            )
            limits.append(
                "In this compact spectral subset, the quantitative cusp transfer theorem assumes "
                "an explicit unfrustrated isotropic order floor at g = 0, η = 1 rather than "
                "re-proving the large unfrustrated cluster certificate."
            )
        results.append(
            "On every even torus, the physical spin Hamiltonian matrix is Hermitian and its least "
            "eigenvalue density converges to e(g, η). At η = 1 and 0 ≤ g < 1/2, finite-volume "
            "anisotropy derivatives equal e_m(g, 1)/3 and converge to e(g, 1)/3, whereas for any "
            "real g the thermodynamic one-sided derivative jump equals the maximum difference of "
            "longitudinal bond energies among translation-invariant isotropic minimizers."
        )
    if "J1J2.finite_resolution" in main:
        prefix = (
            "Under the same unfrustrated isotropic order hypothesis, finite "
            if "J1J2.quantitative_transfer" in main
            else "Finite "
        )
        results.append(
            f"{prefix}torus side length m = L + 3 and anisotropy increment 0 < d ≤ 1 resolve a "
            "difference of at least 2⁻³⁸³² in both finite secant slopes and ground-state "
            "longitudinal bond energies whenever 2⁻³⁸³¹ m d ≥ 96, uniformly for sufficiently "
            "small g ≥ 0."
        )
    if "J1J2.three_limits" in main:
        results.append(
            "In the scaling regime d → 0 and m d → ∞ at fixed 0 ≤ g < 1/2, finite-volume secant "
            "slopes and ground-state longitudinal bond energies recover the thermodynamic left and "
            "right derivatives at η = 1. When g → 0 simultaneously at any rate, the finite-volume "
            "squared staggered spin averages at η = 1 − d, 1, 1 + d converge to (R/2, R/2, 0), "
            "(R/3, R/3, R/3), and (0, 0, R), respectively, where R is the unfrustrated isotropic "
            "Bragg sum."
        )
        if "J1J2.isotropic_floor" in main:
            results.append("Unconditionally, R ≥ 81/10000.")
    if not results:
        raise ValueError("No publication description for these targets")
    return title, " ".join(results), " ".join(limits)


def metadata(names):
    title, scope, limits = describe(names)
    large = "J1J2.isotropic_floor" in names
    needs_archive = large or "J1J2.full_G" in names
    related = [
        {
            "id": SQUARE_XXZ_URL,
            "relationship": "builds-on",
            "note": (
                "Companion Apache-2.0 formalization of the unfrustrated square-lattice spin-1/2 "
                "XXZ model (Zenodo: https://doi.org/10.5281/zenodo.25539691). Selected handwritten "
                "XY/ and XXZ/ modules are included as Lean sources"
                + (
                    ", and the large assemblies also draw verified cluster certificates from the "
                    "companion archive square_xxz_generated_d09fa2c7a.tar.zst"
                    if needs_archive
                    else ""
                )
                + ". The extension to frustrating diagonal exchange J₂ is proved in this repository."
            ),
        },
        {
            "id": BH_BEC_URL,
            "relationship": "adapts",
            "note": (
                "Companion Apache-2.0 formalization (Zenodo: "
                "https://doi.org/10.5281/zenodo.25576090) from which the separate-environment "
                "interface diagnostic scripts/Interface.lean was adapted."
            ),
        },
    ]
    sources = [
        {
            "title": title,
            "authors": [AUTHOR],
            "type": "original-proof",
            "relationship": "other",
            "note": (
                "Self-contained Lean 4.36.0 formalization establishing reflection positivity and "
                "simultaneous transverse/longitudinal Gaussian domination for 0 ≤ g ≤ 1/2, "
                "explicit easy-plane Néel order regions via kernel-checked integer Gram and "
                "reflected-strip certificates, spectral and variational characterizations of "
                "anisotropy one-sided derivatives at η = 1, quantitative derivative-jump lower "
                "bounds, and joint finite-volume scaling limits."
            ),
        },
        *BACKGROUND_SOURCES,
    ]
    return {
        "version": "v0.4",
        "project": {
            "name": title,
            "description": scope,
            "authors": [AUTHOR],
            "responsible_maintainers": [MAINTAINER],
            "license": "Apache-2.0",
        },
        "repository": {
            "role": "substantive-development",
        },
        "classification": {
            "arxiv": ["math-ph", "cond-mat.stat-mech"],
            "msc2020": ["82B10", "82B20", "82B26"],
        },
        "sources": sources,
        "related_formalizations": related,
        "automation": {
            "methods": [
                {
                    "method": "agent",
                    "framework": "OpenAI Codex",
                    "tool_setup": (
                        "OpenAI Codex with Lean 4.36.0 and Mathlib v4.36.0. The agent designed "
                        "and implemented the formal proofs, integer certificate generators, "
                        "verification scripts, and documentation."
                    ),
                    "prompting_notes": (
                        "The author supplied the physical J₁–J₂ XXZ model, target theorems, "
                        "analytical proof ingredients, upstream unfrustrated XXZ library, and "
                        "verification constraints (zero sorry in proofs, standard three axioms "
                        "only, and kernel-checked rational/integer certificates)."
                    ),
                }
            ]
        },
        "status": {
            "scope": f"{scope} {limits}".strip(),
            "sorry_count": 0,
            "sorry_in_definitions": 0,
            "axioms": AXIOMS,
            "main_results": [
                {
                    "declaration": n,
                    "file": "Solution.lean",
                    "sorry_count": 0,
                    "axioms": AXIOMS,
                    "comparator_config": "comparator.json",
                    "literature_dependencies": [],
                }
                for n in names
            ],
        },
        "fidelity": {
            "divergences": (
                "Finite periodic tori have side length m = L + 3 (even and at least 4 wherever "
                "bipartite reflection positivity is used). Both nearest-neighbor and diagonal "
                "bonds carry the isotropic-form interaction S^x S^x + S^y S^y + η S^z S^z with "
                "physical spin normalization S = σ/2 and J₁ = 1. The auxiliary gauged energy "
                "applies a π rotation around the z axis on one sublattice (flipping only the "
                "nearest-neighbor transverse sign), while physical, torusEnergy, and hamiltonian "
                "use the original unrotated spin axes. " + limits
            ).strip()
        },
        "review": {
            "status": "self-assessed",
            "notes": (
                "Automated checks cover the independent specification boundary, model definition "
                "equality, declaration-level axiom closure, and source integrity. These checks "
                "constitute a local self-assessment and do not claim independent peer review or "
                "external registry acceptance."
            ),
        },
        "alignment": {
            "targets": names,
        },
        "acknowledgements": "Lean 4, Mathlib, Lake Comparator, and the con-ron independent checker.",
    }


def readme(names):
    title, scope, limits = describe(names)
    large = "J1J2.isotropic_floor" in names
    flags = " --standard" if large else ""
    summary = (
        "This assembled closure exceeds the 500 MiB Palomar checkout limit and requires "
        "verification with the standard Lean 4.36.0 kernel on a high-memory Linux workstation "
        "(a single upstream certificate module reaches ~46.5 GiB RSS)."
        if large
        else "This standalone assembly is intended for local verification and does not claim "
        "external registry submission, acceptance, or third-party review."
    )
    top = [
        s
        for s in names
        if s.split(".")[-1]
        in (
            "quantitative_transition",
            "explicit_jump",
            "uniform_transition",
            "selection",
            "full_G",
            "uniform_region",
            "torus_liminf",
            "xy_order",
            "xy_tip",
            "xy_interval",
            "transverse_order",
            "transverse_periodic",
            "transverse_boxes",
            "periodic_xy_order",
            "magnetization_limit",
            "anisotropy_jump",
            "ground_spectrum",
            "spectral_limit",
            "spectral_slopes",
            "slope_criterion",
            "finite_resolution",
            "quantitative_transfer",
            "surface_error",
            "resolved_gap",
            "slope_limits",
            "three_limits",
        )
    ]
    if large:
        verify_commands = f"""```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum --quiet -c inventory.sha256
lake exe cache get
out=$(mktemp -d)
python3 -B scripts/surface.py "$out/surface" --packages --metadata{flags}
lake env python3 -B scripts/verify_batch.py "$PWD" "$out/build" Challenge Solution Axioms --jobs 8
lake env python3 -B scripts/inspect_build.py "$PWD" "$out/build" "$out/surface" "$out/trace"
sha256sum --quiet -c inventory.sha256
```"""
        replay_note = (
            "Because this assembled closure exceeds the 500 MiB Palomar checkout limit and "
            "exhausts a 32 GiB RAM cgroup during external-kernel export replay, verification "
            "is performed via the standard Lean 4.36.0 kernel using `scripts/verify_batch.py` "
            "and `scripts/inspect_build.py`."
        )
    else:
        verify_commands = f"""```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum --quiet -c inventory.sha256
lake exe cache get
rep=$(mktemp -d)
python3 -B scripts/surface.py "$rep" --packages --metadata{flags}
lake build Challenge Solution
lake env lean -j1 Axioms.lean
lake env lean -j1 --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \\
  --run scripts/Interface.lean comparator.json "$rep/modules.txt" "$rep/models.txt"
sha256sum --quiet -c inventory.sha256
```"""
        replay_note = (
            "On an isolated Linux host with `bubblewrap` and the pinned `con-ron` (`v4.37.0-rc2`) "
            "binary, a dual-kernel replay can be invoked via "
            "`CON_RON=/absolute/path/to/con-ron bash scripts/compare.sh`."
        )
    return f"""# {title}

{scope}

{limits}

Key declarations in [`Challenge.lean`](Challenge.lean): {", ".join("`" + s + "`" for s in top)}.
All {len(names)} public targets are listed in [`comparator.json`](comparator.json).

## Model conventions

The model is defined at zero temperature and zero magnetic field on the two-dimensional square
lattice $\\mathbb{{Z}}^2$ with physical spins $S = \\sigma/2$, nearest-neighbor exchange
$J_1 = 1$, diagonal exchange ratio $g = J_2/J_1$, and anisotropy $\\eta \\ge 0$. Each
nearest-neighbor bond contributes $S_i^x S_j^x + S_i^y S_j^y + \\eta S_i^z S_j^z$, and both
diagonals of every plaquette contribute $g$ times the same interaction, counting each bond once.
Periodic square tori have physical side length $m = L + 3$ (even and at least $4$ wherever
bipartite reflection positivity is applied). The auxiliary gauged energy `energy` applies a
$\\pi$ rotation around the $z$ axis on one sublattice, flipping only the nearest-neighbor
transverse sign; `physical`, `torusEnergy`, and `hamiltonian` retain the original physical axes.

`Ground` selects translation-invariant local states minimizing the per-site physical energy,
where every finite restriction lies in the closed convex hull of normalized vector states.
`Periodic` denotes pointwise local limits of normalized ground vectors on even tori as
$m \\to \\infty$. The Bragg weights `bX`, `bY`, `bZ` are defined as infima of normalized
squared staggered spin averages in the spin-1/2 normalization, and thermodynamic one-sided
derivatives in $\\eta$ are taken after the infinite-volume energy-density limit.

## Verification and reproduction

{summary}

Using the pinned Lean `v4.36.0` and Mathlib `v4.36.0` toolchain on Linux, fetch the Mathlib
cache and run:

{verify_commands}

[`Challenge.lean`](Challenge.lean) imports only `Mathlib` and leaves one `sorry` placeholder per
public target; [`Solution.lean`](Solution.lean) proves all targets independently without
importing `Challenge.lean`. All arithmetic certificates are pure Lean source files checked
directly inside the Lean kernel. {replay_note}

## Provenance and license

Authored and maintained by Kou Misaki ([ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)).
Licensed under the [Apache License 2.0](LICENSE). See [`formalization.yaml`](formalization.yaml)
for detailed provenance, upstream reuse, and AI-assistance disclosures.
"""


def encode(names):
    return json.dumps(metadata(names), ensure_ascii=False, indent=2) + "\n"


if __name__ == "__main__":
    from pathlib import Path
    print(encode(json.loads(Path("comparator.json").read_text())["theorem_names"]), end="")
