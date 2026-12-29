# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B10 of
`Topics.md`, Appendix A.2 (FLUX.1 to FLUX.3, AVG.1 to AVG.4, PROFILE.1).

## Decision: a separate roadmap

- No merged roadmap and no open pull request owns a transport theorem for volumes or fluxes, Piola's
  identity, or the derivative of a flux through level sets. The words were searched in all README
  files of main at `974480aa8` and in the open pull requests.
- The nearest uses: FlowMatching §1.2 has Liouville's formula and §§1.3, 1.4 the continuity
  equation; IncompressibleFluids §6.1 has Cauchy's formula and Kelvin's theorem for Euler flows
  only; GeometricMeasureTheory has the coarea formula and the divergence theorem;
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

- §1.1 where the determinant is zero: the product rule and Tau Ceti's identity need no inverse.
- §3.1 by approximation in `z` and the divergence theorem; the sign of the boundary term for `n = 2`
  was compared with Frankel, Problem 4.3(2).
- §4.2 with test functions of `Φ`, which avoids a divergence theorem on the shell; §4.3. The
  continuity in the level and the time is only sketched, and it is the main work of the layer.
- §5.2 for surfaces that are not level sets and with a Jacobian that may vanish.

## Numerical and symbolic checks

- §5.1: `V'` and the derivative of the flux of `(x², yz, z)` through circular tori, symbolically.
- §4.1: the ellipse, by quadrature.
- The other checks were computed by hand.

## Open points

- The title and the topic `math.DG` are proposals; `math.AP` is an alternative.
- `hasDerivAt_volume_shell` is on an open interval `I`, with `r₀ < r`.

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

## Revision after the review, 28 December 2026

Compiled at Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`: no errors, 20 `sorry`, one
proved declaration. `check_sections.py --strict` reports nothing.

### Review items

- *§5.2, fixed content*: accepted, the old sentence was false with sources. There is a target for
  the balance between two surfaces with its source (`hasDerivAt_content_moving_shell`), and the
  corollary says that the relative flux is the integrated source plus the flux through the inner
  surface. Two Checks have a relative flux that is not zero: fixed circles with `Γ = x`, which is
  the review's example in periodic coordinates, and moving circles with `ρ = e^{−t}`.
- *§5.2, `∇r` and averages*: accepted, in §§5.1 and 5.2: `J ≠ 0` for the local inverse and
  `∫ J dz ≠ 0` for the average. The Lean statements have determinants and neither condition.
- *§2.1*: accepted. Constant volume on each connected component of `S`, with the example as a Check.
- *§5.1*: `r₀ < r` is now in the README. A signed volume was not introduced: the derivative at `r`
  does not depend on `r₀`, so nothing is lost.
- *§3.1*: accepted. `G` is a Banach space in the README, `[CompleteSpace G]` in Lean. For an
  incomplete `G` the old statement was true but said `0 = 0`.
- *§3.2*: accepted. The line integral is stated for every motion, and the curl only for a velocity
  that is the restriction of a `C¹` field on an open set.
- *Reuse*: `Matrix.sum_fderiv_adjugate_eq_zero_of_comm` is consumed, and `Suggested.lean` derives
  the form of §1.1 from it with a proof. `sum_fderiv_affineFluxPullback` is at the pin and is named
  by its module in Scope. `sum_fderiv_fderivCofactorRow_eq_zero` and
  `ContDiffOn.isSolenoidalOn_fderivCofactorRow` are not at the pin.
- *§4.1*: the route says what the coarea formula gives (almost every level) and what continuity
  adds.
- *Name*: `levelIntegral` stays here, and the wells draft uses `sublevelPowerIntegral`.

### Own findings

- Tau Ceti at the pin has the derivative of the distribution function at almost every level
  (`MeasureTheory/Function/Coarea/DistributionFunction`). Scope draws the boundary.
- The Summary listed topics. It now states the theorems.
- The closing catalogue of `#check`s is removed.

### Locators and numbers

- Jardin, pp. 153–155, was read again for §5.2: the source of particles is in (6.26), and (6.33)
  sets the averaged relative flux to zero. The other locators were not read again.
- The numbers in the new Checks were computed by hand, and the Checks of §§1.1, 3.3, 4.2, 4.3, 5.1
  and 5.2 were recomputed by hand.

### For the PR description

- Later Tau Ceti has the cofactor form of Piola's identity for maps
  (`Analysis/Calculus/FDeriv/Cofactor`, `sum_fderiv_fderivCofactorRow_eq_zero`) and its weak form
  (`Analysis/PDE/CompensatedCompactness/Jacobian`). The proved lemma in `Suggested.lean` can then be
  replaced.
- No open roadmap pull request with a transport theorem or a moving level set was found by title.

### Not checked

- Open Mathlib pull requests were searched by keyword on 28 December 2026 (Reynolds, Piola, coarea,
  transport theorem, level set, divergence theorem): none overlaps. The nearest is 45315,
  differential forms on manifolds.
- The routes of §§4.1 and 4.3 were reread but have no
  source.

## Pre-review and submission, 29 December 2026

Main is at `35371276c7f`, with Tau Ceti `9843f4f` (Lean and Mathlib unchanged). An independent
reviewer found no false headline and no wrong sign or number. All findings were applied:
- §2.1 no longer asks for a positive determinant; §5.1 (volume) asks for `J ≥ 0`;
- hypotheses of §4.3 and the bullet on whole sublevel sets in §4.1 agree with Lean;
- `∂ₜDX` is Tau Ceti's `TauCeti.hasDerivAt_fderiv_slice_of_contDiffAt_velocity` in §§2.1 and 3.3,
  but not in §3.1, where the velocity is not `C¹` in the time;
- Kelvin's and Cauchy's theorems for Euler flows are in Tau Ceti; consumers and Scope say so.

Not applied: the reviewer proved `dv_adjugate_mulVec` and `fluxDensity_comp_eq`, about 35 lines each.
They stay targets, since a proof in `Suggested.lean` does not put them in the library. The proofs are
in `proofs-short-targets.lean` here, for later use.

The cofactor form of Piola's identity (`FDeriv/Cofactor`) is still not at the pin.

## First review of pull request 9999, 29 December 2026

F01: §3.3 needs `det DX ≠ 0`, which was only in a proof route. §2.1 has three new targets (derivative
of the determinant along a `C¹` motion, exponential formula, positivity; the last is proved from the
second). C01 (hypotheses in §§3.3, 4.2) and N01 (docstrings) are fixed. Now 22 `sorry`, 2 proved.
