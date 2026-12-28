# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B9 of `Topics.md`,
Appendix A.2, and the needs of MDE.1 to MDE.7 in §30.

## Decision: a separate roadmap

- No merged roadmap treats the equation `∂_w f = g`, small divisors, Diophantine vectors as a
  condition on a flow, or the theorem of Gottschalk and Hedlund. The words were searched in all
  README files of main at `974480aa8`, and in the titles and texts of the open pull requests.
- The nearest uses: NoncommutativeGeometry has the Diophantine condition on `|1 − λⁿ|` for the
  Hochschild cohomology of the noncommutative torus; HyperbolicDynamicsAndThermodynamicFormalism §4.1
  and ClassicalErgodicTheory §8.5 have flow coboundaries in the theory of pressure.
- Open pull request #3338, CircleHomeomorphismsAndDenjoy, leaves out linearization of circle
  diffeomorphisms and the perturbation theory. It does not overlap.
- Tau Ceti pull request #70326 (as seen when the draft was written) adds irrational points of the torus and Weyl averages. If it is
  merged, §1.2 can cite it; it does not have the resonant case.

## What Tau Ceti has

The Fourier side is complete: coefficients of a directional derivative, bounds of the coefficients,
smooth functions from rapidly decreasing coefficients, dense orbits, nonresonant time averages, and
Dirichlet's theorem for linear forms. The finite criterion and the smooth case of §4.1 are therefore
short. The weight of the roadmap is in §§2.1, 3.2, 3.3, 4.2, 5.1, 6.2 and 7.1.

## What goes beyond lean-plasma

lean-plasma has `d = 2` and `w = (ι, 1)`. Beyond it are the dimension `d`; §§1.2, 2.1, 2.3; all of
Layer 3 except the small divisors of a Liouville number; §§4.2, 4.3, 5.2; Layer 6; and the
transversal families of §7.1. §5.1 has a shorter proof than `LiouvilleTransport`, through §2.1
instead of a lacunary sine series, and gives unbounded integrals on every orbit.

## Locators

Printed page = page of the file minus: Katok–Hasselblatt 20, Katok–Nitica 6, Arnold 14,
Broer–Takens 16, Siegel–Moser 15, D'haeseleer 11. All cited passages were read.

- Katok–Hasselblatt: Theorem 2.9.4 p. 102, Proposition 2.9.5 p. 103, (2.9.7) p. 103.
- Broer–Takens: Definition 5.4 and Lemma 5.5 p. 193, Theorem 5.7 p. 195, Exercises 5.12 to 5.14
  pp. 202–204, Exercise 5.15 p. 204.
- Siegel–Moser §36: mean value p. 259, condition (3) p. 260, the unbounded example pp. 260–261,
  almost all vectors p. 261.
- Arnold §12: Lemma 3 p. 116, Lemma 4 p. 117. Katok–Nitica: p. 135.
- D'haeseleer: (4.10.4) and (4.10.5) p. 94, Newcomb p. 95.
- Newcomb 1959 and Gottschalk–Hedlund 1955 are not available here and are cited through these books.

## Own arguments, to be checked by a reviewer

- §1.2 for resonant `w`; §2.1 for flows on compact Hausdorff spaces, with the supremum over all real
  times; the general form of §2.2; §2.3.
- §3.2, second target; §3.3 for number fields; §4.1 with the constant; §4.2 for several variables
  with the exponent `τ + d/2`.
- §§5.1 and 5.2; §6.2 for general `d`; §7.1, in particular the bounds of the quotient
  by a small divisor whose zero is near the end of the compact interval.

## Numerical checks

- The constants of §§3.1 and 3.3 by enumeration; the exponents for `Σ 10^{−j!}` with 200 digits.
- §2.2: the formula at one point, by quadrature. §1.2: one time average.
- §4.1: amplitudes for Fibonacci modes. §4.2: the sums for three values of `δ`.
- §6.2: a Runge–Kutta integration of the flow with variable speed.

## Open points

- `core = true` follows the other drafts.
- §§2.1 and 2.2 are for general flows. If ClassicalErgodicTheory is to have them, they can move there.
- The derivative identity of §2.2 is owned here; see the last section.
- In `Suggested.lean` the vector is `w`, since `ω` is a token of the notation for `ContDiff`.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
exponents and constants in Layers 2–4 are uniform in the frequency vector and follow from Parseval's
identity. §7.1 has a separate target for the bound of the quotient, and §7.2 treats families with a
critical point.

## Revision after the review, 28 December 2026

Pins: Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`. `Suggested.lean` compiles there with 27
`sorry`; `check_sections.py`, run in a copy of the upstream tree, reports nothing.

Review items.

- *Lead with solvability, the converse and the family theorem.* Done in the overview, which states the
  theorems with their hypotheses. The section order and numbers are unchanged.
- *Compact-space theorems independent of the torus.* The names were already independent; §2.1 says
  that they belong in a module that does not import the torus.
- *Necessity in §1.1 is in Tau Ceti.* Confirmed at the pin (`mFourierCoeff_eq_smul_of_hasDerivAt`,
  derivative at time zero, complex Banach values). Now an input, not a target.
- *`linearTorusFlow`.* Imported; the copy `torusFlow` is gone.
- *§1.2 against `Analysis/Fourier/Kronecker`.* The boundary is stated: all `w`, projection on all
  resonant modes, uniform in the starting point.
- *§4.1, `k = 0`.* Route added. It uses Mathlib's `hasDerivAt_tsum` on one orbit, which is shorter than
  integrating the partial sums as the review proposes. `K > d/2` holds because `τ ≥ d − 1` for
  `d ≥ 2`, and `K ≥ 1` for `d ≤ 1`.
- *Sobolev bound.* Now for the solution with mean zero, for smooth `g`; Check with constants added.
- *§3.2, resonance hyperplanes.* Added to the route, with a Check. The Lean statement was right.
- *§2.3, both clauses.* Kept.

The orbit integral shared with FastPhasesAndAdiabaticInvariants §1.2.

- Owner: this roadmap, §2.2, new target `inv_smul_integral_smul_add_eq_centeredPrimitive`, for one
  periodic function of a real variable. This form applies to a `Flow` and also to an action that is
  defined on an open set only. The other draft consumes it.
- At the pin Tau Ceti has the periodic primitive (`centeredPrimitive`, and its uniqueness), not the
  weighted integral. `Dynamics/BirkhoffSum/Cyclic` has the discrete analogue for `r^[m] = id`.
- PeriodicAveragingForODEs PA1.2 owns the primitive and the solvability criterion for a function of
  one variable. §2.2 here is the version on a space with a flow.

Own findings.

- §3.1: the relation to the exponent was said to follow from §6.1, which is about translations. It is
  now a Lean target with its own route. The Liouville criterion in two dimensions follows from it with
  `linearFormExponent_eq_top_iff` at the pin, and is prose.
- §6.1: "have the same form" was not a statement. The analytic case and the obstruction for
  translations are now stated with hypotheses.
- §2.1: the bound `2C` was claimed from the closure of the forward orbit; the route now uses limit
  points for `s → ∞`, where it holds.
- §5.1: the Riemann–Lebesgue lemma on the torus is not at the pins; a route is given.
- §3.1 contains the definition of `IsDiophantine`, formerly in the introduction of the layer.
- All numbers in the Checks were computed again, and agree.

For the PR description.

- Open roadmap pull request #3338 (CircleHomeomorphismsAndDenjoy): Denjoy–Koksma bounds along
  denominators; no overlap with §2.1. #6254 (suspension flows) is a neighbour without overlap.
- Mathlib pull requests were not searched in this revision.
- Tau Ceti after the pin (`5b28ce2a597`) has no result on the targets by name search; it has the
  Subspace theorem, relevant to the remark in §3.3.

Not checked: the locators were not read again; nothing is proved in Lean. The least written-out
argument is still the zero of a small divisor near the end of the compact interval in §7.1; it was
gone through by hand for this revision and no gap was found.

## Second independent review, 28 December 2026

A reader who had not seen the notes went through every proof route, compared the Lean statements with the
README, recomputed the numbers and opened the cited sections of the suppliers and the books. No headline
was false. Corrected: the route of §7.1 for a zero near the end of the interval; convergence of the
Fourier series in §§4.1 and 4.2; injectivity in §6.2; the case `d = 1` of the remark in §3.3; two
conclusions that were in a bullet with a Lean name but not in the theorem (§§1.1, 7.2); the description of
`TorusSmallDivisor`; the boundary with HyperbolicDynamicsAndThermodynamicFormalism; the supplier contracts.

Submitted as pull request 9848 on 28 December 2026.
