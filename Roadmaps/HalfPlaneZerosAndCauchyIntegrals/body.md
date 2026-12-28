Add roadmap: zeros in a half-plane and positive values of Cauchy integrals
This roadmap counts the zeros of a holomorphic function in the upper half-plane by the index of its boundary curve, and applies the count to Cauchy integrals of densities on the line.

- **Layer 1.** Boundary values of Cauchy integrals: the limit at a point, continuity on the closed half-plane under a Dini condition, the limit at infinity for `Lᵖ` densities, derivatives up to the line, and the Hölder bound.
- **Layer 2.** The index on the line and the argument principle for the half-plane, with poles (Nyquist's criterion), with polynomial growth, and Rouché's theorem.
- **Layer 3.** The index as a signed number of crossings of a ray, and zeros on the line.
- **Layer 4.** Dependence on a parameter: zeros that enter or leave through the line, the count at every real level, and the displacement of a simple zero across the line with a relative error, also when it is exponentially small.
- **Layer 5.** Penrose's criterion: for a function `F` whose derivative satisfies a Dini condition and has finitely many zeros, the Cauchy integral of `F'` takes a positive value in the open half-plane exactly when `∫ (F(v) − F(w))/(v − w)² dv > 0` at some local minimum `w`. Also the number of solutions at each level, unimodal functions and marginals of radial functions, and the root for the Gaussian near the line, which gives the rate of Landau damping.

**Suppliers on main.**
- HilbertTransformOnTheLine §1.1: the definitions of the principal value, copied in `Suggested.lean`, since a roadmap does not import another.
- HilbertTransformAndLittlewoodPaleyTheory §2.2: the symbol of the principal value, used in 1.4.
- ConformalMapping §§5.4–5.7: the index of a loop and the argument principle on a Jordan domain, used for half-discs in 4.2 and 4.4.
- SpecialFunctionsEiLiErfIncompleteGamma §§12.1 and 13.1: the Cauchy integral of the Gaussian and the expansion of `erfc`, used in 5.5.

No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `ece7efb6978`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The Scope section states the boundaries. Layer 1 stays here and is not an amendment of HilbertTransformOnTheLine, because Layer 5 needs all of it. Nearest open pull requests, none consumed: #6096 (Stieltjes transform; boundary values for densities on the half-line), #4688 (Routh–Hurwitz) and #4789 (robust stability), the last two for polynomials.

**Targets.**
- 34 Lean-named theorems: 33 with a `sorry` proof, and 1 proved (`exists_unique_zero_norm_sub_newton_le`).
- 19 further bullets are targets of the same standing, stated in prose.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `f98bd9c`, `Suggested.lean` compiles with 33 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Tau Ceti at the pin.** The index on the line is based on `ContinuousMap.windingNumber`. The Hölder theorem for Cauchy integrals on the circle is in `Analysis/Complex/UnitDisc/CauchyIntegralHolder`; the target of 1.3 is the case of the line, for densities that need not be bounded, which the Cayley map does not give.

**Related Tau Ceti work after the pin.**
- `Analysis/Fourier/RieszTransform/Hilbert/Pointwise/`: the three definitions copied here, and the principal value at Hölder points.
- `Analysis/SpecialFunctions/Erf/IntegralRepresentation`: `faddeeva_eq_integral`, the Cauchy integral of the Gaussian used in 5.5.

**Open Mathlib pull request** (nothing here waits for it): leanprover-community/mathlib4#47841, the argument principle on a closed disc.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` special cases of 1.4, 4.3, 5.2 and 5.3, the scalar case of the first target of 4.5, and the first target of 5.5; the README lists the hypotheses.

**Checks.** The numbers in the Checks were recomputed. Several proof routes are not taken from a source and deserve a reviewer's attention: the uniform estimate in 1.2, Rouché's theorem on half-discs with differentiability at one point only (4.2), crossings of any order (4.4), and the range of levels in 5.3 with degenerate or equal critical values.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after two independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
