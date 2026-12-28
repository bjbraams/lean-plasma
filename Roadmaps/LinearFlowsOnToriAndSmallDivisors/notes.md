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
- Tau Ceti pull request #70326 adds irrational points of the torus and Weyl averages. If it is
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
  with the exponent `τ + d`.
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
- In `Suggested.lean` the vector is `w`, since `ω` is a token of the notation for `ContDiff`.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
exponents and constants in Layers 2–4 are uniform in the frequency vector and follow from Parseval's
identity. §7.1 has a separate target for the bound of the quotient, and §7.2 treats families with a
critical point.
