TemperedDistributionsHomogeneousAndPrincipalValue: add §§2.4–2.7, the critical degree −n
This pull request amends a roadmap on main. It adds four sections at the end of Layer 2. The targets that main already has are unchanged.

- 2.4: the gradient and the Laplacian of the Riesz family.
- 2.5: for `Ω` integrable on the sphere, the finite part of `Ω(x/|x|) |x|^{−n}` as a tempered distribution, its behaviour under dilations, and homogeneity exactly when `Ω` has integral `0`.
- 2.6: the distributional derivative of a function homogeneous of degree `1 − n`, with the point mass, and the second derivatives of the Newtonian kernel.
- 2.7: the Fourier transform of these distributions as an explicit function, smoothness of the transform off the origin, and the kernels of multipliers homogeneous of degree `0`.

**What changes in the existing text.** The Summary and the guide to the layers name the new sections; consumers, scope, supplier contracts, prior formalization and references have new entries; and the entry on degree `−n` under *Beyond this roadmap* is replaced by one on the degrees `−n − k`. The Conventions, the text of every existing section and the existing Lean declarations are unchanged.

**Fingerprints.** `goals/fingerprint-changes/TemperedDistributionsHomogeneousAndPrincipalValue-critical-degree.toml` records Layer 2 as strengthened and the other 20 changes as editorial. `check_fingerprint_changes.py` reports 0 unclassified changes and 0 problems.

**New declarations.** 13 theorems with a `sorry` proof and 3 complete definitions (`sphericalFinitePart`, `sphericalKernel`, `sphericalSymbol`). The file now has 38 theorems with `sorry`. The new bullets marked "prose" are targets of the same standing.

**Sources.** Nearly all of the statements are in textbooks, and the README gives the locator at the target:
- 2.4: Duistermaat–Kolk, *Distributions*, Problem 14.60; Mitrea, *Distributions, Partial Differential Equations, and Harmonic Analysis* (2nd ed.), Lemmas 7.18 and 7.19 and Theorem 7.28.
- 2.5: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (3.2.24)′ and Theorem 3.2.4; Mitrea, §§4.4 and 4.6; Grafakos, *Classical Fourier Analysis*, §2.4.
- 2.6: Mitrea, Example 4.71, Theorem 4.72, Proposition 4.73 with its proof, and Proposition 4.102; Hörmander, Theorem 3.2.5; Gilbarg–Trudinger, Lemma 4.2.
- 2.7: Grafakos, Propositions 2.4.7, 2.4.8 and 5.2.3; Mitrea, Proposition 4.60 and Theorems 4.74 and 4.76; Hörmander, Theorem 7.1.18.

Where a target is more general than the source, the README says so: `Ω` integrable on the sphere instead of continuous, values in a Banach space, complex degrees, and the explicit constant `γ + log 2π`.

**Suppliers.** Mathlib and Tau Ceti at the pin, and earlier sections of this roadmap. No new section needs a later layer, another roadmap or an open pull request.

**Ownership.** I searched the roadmaps on main at `35371276c7f`, and the titles and descriptions of the open roadmap pull requests, for an owner of the new targets. One statement on main overlaps: GeneralEllipticBoundaryProblems §3.1 states the decomposition of a multiplier of degree `0` to introduce the operator whose Hölder bound it proves. *Scope and ownership* says that the decomposition as an identity of tempered distributions is owned here and the Hölder bound there; I have not edited that roadmap. The nearest other neighbours are RelativisticQuantumFieldTheory §6.7 (extension of homogeneous distributions on compactly supported tests) and PDE §2.3 (Calderón–Zygmund theory).

**For information.** Tau Ceti at the pin now has `TemperedDistribution.principalValueInv` with its integral forms and the Sokhotski–Plemelj limits (`Analysis/Distribution/TemperedDistribution/PrincipalValue.lean`), which are targets of the existing Layer 3. This pull request does not change that layer.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 38 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves special cases without `sorry`; the README lists them.

**Checks.** The numbers in the Checks of 2.4–2.7 were recomputed by quadrature, by the author's tools and again in an independent review. A reviewer may want to look first at the steps that go beyond the sources: 2.5 for integrable `Ω` and the first pole of the Riesz family, 2.6 for values in a Banach space, and in 2.7 the bounds of the symbol, the constant, and the absence of a further point mass for a multiplier of degree `0`.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
