# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B10 of
`Topics.md`, Appendix A.2 (FLUX.1 to FLUX.3, AVG.1 to AVG.4, PROFILE.1).

## Decision: a separate roadmap

- No merged roadmap and no open pull request owns a transport theorem for volumes or fluxes, Piola's
  identity, or the derivative of a flux through level sets. The words were searched in all README
  files of main at `974480aa8` and in the open pull requests.
- The nearest uses: FlowMatching §1.2 has Liouville's formula and §§1.3, 1.4 the continuity
  equation; IncompressibleFluids §6.1 has Cauchy's formula and Kelvin's theorem for Euler flows only;
  GeometricMeasureTheory has the coarea formula and the divergence theorem;
  SobolevDifferentialForms mentions the Piola transform as out of scope.
- An amendment to GeometricMeasureTheory was considered for Layer 4 alone. The other layers do not
  fit there, and Layer 5 needs Layers 1 and 3.

## What goes beyond lean-plasma

lean-plasma has dimension three, an invertible derivative in the Piola identity, and coordinates on
the surfaces. Beyond it are the dimension `n`, singular derivatives, §§2.1, 3.1 for general
hypersurfaces, the converse in §3.2, §3.3, and all of Layer 4 (level sets without coordinates).

## Locators

Printed page = page of the file minus: Chorin–Marsden 12, Martinec 16, Frankel 26, Jardin 23. All
cited passages were read. In Majda–Bertozzi Lemma 1.4 the flow need not be incompressible, but the
equation has no term with the divergence; the present §3.2 has the term.

## Own arguments, to be checked by a reviewer

- §1.1 where the determinant is zero (perturbation `X + sz`).
- §3.1 by the Piola transform in space and time; the sign of the boundary term for `n = 2` was
  compared with Frankel, Problem 4.3(2).
- §4.2 with test functions of `Φ`, which avoids a divergence theorem on the shell; §4.3. The
  continuity in the level and the time is only sketched, and it is the main work of the layer.
- §5.2 for surfaces that are not level sets and with a Jacobian that may vanish.

## Numerical and symbolic checks

- §5.1: `V'` and the derivative of the flux of `(x², yz, z)` through circular tori, symbolically.
- §4.1: the ellipse, by quadrature.
- The other checks were computed by hand.

## Open points

- The title and the topic `math.DG` are proposals; `math.AP` is an alternative.
- `hasDerivAt_volume_shell` has a label on all of `ℝ`. A version on an interval would be longer.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review.
Piola's identity is consumed from Tau Ceti. §3.1 is a theorem on the integral of a form over a
moving cube or torus, and flux and circulation in §3.2 follow from it; the earlier §§3.1–3.3 were
rearranged. Motions of class `C¹` with `Ẋ` of class `C¹` in the parameter suffice. Layer 4 is local
around the shell, continuity in `(t, c)` is a target, and sublevel sets were added in §4.3.

Remaining: §3.1 with faces, and the formula in §4.3 for one sublevel set, were checked numerically
in one example each. The hypotheses in Layer 4 (`Φ` of class `C¹`) were weakened after the review's
proposal and have only the proof route in the README. Locators in Freidberg, D'haeseleer and Frankel
were corrected as the review says.

## Second review, December 2026

A second independent reader reviewed the parts that were rewritten after the first review:
`continuousAt_levelIntegral` now assumes that the shell is closed instead of continuity of `Φ`
everywhere, so that it supplies §§4.1 and 4.2. §3.1 is for Banach spaces and forms with values in a
normed space, with a shorter route. Suppliers were corrected.
