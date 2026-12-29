# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B12 of
`Topics.md`, Appendix A.2 (SUYDAM.1, TEAR.1, TEAR.2, ENERGY.5, ENERGY.6, LIN.4).

## Decision: a separate roadmap for the one-dimensional part only

- The first half of B12, closed forms, Friedrichs extensions and the representation theorem, needs
  no roadmap. It is owned by OperatorTheory/UnboundedOperators §§4.7, 4.8 and 4.10, and density of
  fields with a vanishing normal trace by SobolevDifferentialForms §§3.3, 3.6 and 5.3.
- Open pull request #3530, RegularSturmLiouvilleProblems, treats regular problems and excludes
  singular ones. The README does not name it; it belongs in the PR description.
- No roadmap has criteria for a double zero of the leading coefficient or a jump at a simple pole.

## What goes beyond lean-plasma

lean-plasma has §2.1 (first target), §2.2 for `σ = 1`, the limits of §4.1 and the example of
Harris. Beyond it are Layer 1, §§2.3, 3.1 to 3.3, existence in §4.2, and §§4.3 and 4.4.

## Locators

Printed page = page of the file minus: Freidberg 20, Goedbloed et al. 20, Giaquinta–Hildebrandt 24,
Biskamp 14, Van Brunt 8. The cited passages were read; Van Brunt is in
`~/lean-CKMA/ReferencesSuppl/`, Giaquinta–Hildebrandt in `~/lean-CKMA/References/`. Newcomb 1960, Suydam 1958 and Furth et al. 1963 are not available
here and are cited through these books.

## Own arguments, to be checked by a reviewer

- §2.2 for general `σ`; the check with `1/(log x)²` shows that a rate is needed.
- §3.2 with limits only, without a rate; the sources give the regular case and a description.
- §3.1, and §3.3 for a point inside.
- §§4.2 to 4.4 for a coefficient `c ≠ 0`. The sources treat the logarithm briefly.

## Numerical checks

- §4.1: Bessel functions. §§4.2, 4.3: a stiff integration from `10⁻⁷` for `q = 1/x`.
- §§4.3, 4.4: the example of Harris, with a quadrature of `y²`.
- §1.1: the energy of `sin(πx/4)`.

## Open points

- The title is a proposal.
- The target in §1.1 is an identity with a short proof. It is kept because the later layers use it.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review.
Layers 2 and 3 are for coefficients like `x^α` and `x^{α−2}`, with the threshold `(α − 1)²A = 4C`;
before, only `α = 2` was treated. The criterion for the whole interval is for principal solutions,
and Newcomb's criterion is a corollary with a repaired proof. §2.3 has the small solution under
limits only, §3.3 needs `f ≤ M|x − c|`, and Layer 4 is on `[−L₁, L₂]` with the minimum in a class
where it is attained.

Remaining: The review confirmed the general power for the threshold in §2.1 only. For §§2.2, 2.3 and
3.1 I derived it afterwards, and nobody else has checked it.

## Second review, December 2026

A second independent reader reviewed the parts that were rewritten after the first review: the
definition of a principal solution allowed `v(d) = 0`, which made the criterion in §3.2 false (`cos
x` on `(0, π)`); it now asks for `v ≠ 0` on `(a, d]`. The routes of §§4.3 and 4.4 were completed.
The general power was confirmed for every real `α`.

## Revision after the review, 28 December 2026

Pins: Lean 4.37.0-rc1, Mathlib 9a422c5, Tau Ceti f98bd9c. `Suggested.lean` elaborates there, with 25
`sorry` and one proved bridge (`isSolution_iff_isJacobi`). `check_sections.py --strict` on a copy of
the roadmap tree reports nothing. The scripts are in
`/export/scratch1/braams/claude-tmp/plasma/QuadraticFunctionalsWithSingularEndpoints/`.

### Review items

- §2.3, division by the solution: done. §§2.1, 1.3 and 1.1 give a positive solution near the singular
  point, so a nonzero solution has at most one zero there (step 1 of the route).
- §2.3, the branch with exponent `p₁` under limits only: done, without a trapping argument. The
  Riccati equation gives a dichotomy for `t → −∞`. Existence is by reduction of order from a solution
  of the other kind. Uniqueness is by the Wronskian, which is `x^{ν+o(1)}`. The dichotomy is a new
  headline, `isSmall_and_tendsto_or`.
- §2.3, asymptotic forms: the rate is kept. The contraction argument is replaced by one integration
  of the Riccati equation and reduction of order, so `ContractingWith` is no longer a supplier. A new
  check (`g = 1/log x`, solution `−log x`) shows that limits alone do not suffice.
- §3.1: done. The hypotheses of the Lean form are in the README. The target is density in the
  weighted norm (`exists_isTrial_weighted_lt`, replacing `exists_trial_sub_energy_lt`), and the
  corollary is `energy_nonneg_of_isNonneg`, which is what §4.3 uses.
- §4.1: done. The route passes from the pointwise equation to the integral system on `[ε, b']` with
  `integral_eq_sub_of_hasDerivAt`, and then uses `Analysis/ODE/Caratheodory`.
- Outer solution: called the normalized two-sided Dirichlet solution where it is introduced.
- Reuse: the names, exponents and constants of `hardy_rpow_weight_le` and `hardy_tail_rpow_weight_le`
  were checked at the pin (`p = 2`, `ε = α/2`, constant `4/(α − 1)²`). `radialHardy_weighted_remainder`
  exists at the pin and is for `α = m + 2`; it is named in the scope section, with its sharpness
  companion, and not used, since the general inequality is needed anyway.
  `mul_wronskian_eq_of_sturmLiouville` exists at the pin and needs a differentiable coefficient, as
  the review says.
- Citing #3530 as pending: not done in the README, by the rule that open PRs are not named there.
- UnboundedOperators is on main, not in `Completed/`. §4.8 has the half-line Hardy inequality, its
  failure below `−1/4`, and the comparison of the principal-solution boundary condition with the
  Friedrichs extension. It does not state a criterion for the sign of the form.

### Own findings

- §3.3 rested on §3.1, which needs `f > 0`, while §3.3 has only `f ≥ 0`. The route now uses a smooth
  logarithmic cutoff and needs no smoothing step.
- The smoothing of functions with a corner was used in §§1.2 and 3.1 without an owner. It is now the
  headline `exists_isTrial_approx` in §1.1.
- The route of §4.3 said that the terms `c/x` cancel. For `L₁ ≠ L₂` they leave `c log(L₂/L₁)`.
- §3.2 had a definition of principal solutions without existence and uniqueness; both are now the
  headline `exists_isPrincipal`.
- §4.4: that outer solutions exist for nearby parameters is now a headline,
  `eventually_exists_isOuterSolution`.
- The prose consequence in §1.1 had no hypotheses. The check on `(0, 4)` there now uses the closed
  interval, on which `sin(πx/4)` can be inserted in the identity.
- The closing list of Mathlib `#check`s was removed.
- Locators: Newcomb's criterion in Goedbloed et al. is on p. 289; Van Brunt, Theorems 10.4.3 and
  10.4.6, pp. 236 and 237.
- No statement of the draft was found to be false.

### For the PR description

- Open PR #3530, RegularSturmLiouvilleProblems (§§1.3–1.4 there: Sturm comparison and Picone's
  identity for regular equations, as the review reports). No target is shared; §§1.2 and 1.3 here are
  adjacent.
- Open Mathlib PRs: a search of titles and descriptions for "Sturm-Liouville", "Riccati", "Picone"
  and "second order linear ODE" on 28 December 2026 gave nothing.
- Tau Ceti after the pin (main at `5b28ce2a597`), related and not a target here:
  `Analysis/ODE/Sturm` (comparison, separation and simple zeros for a differentiable coefficient),
  `Analysis/Calculus/Hardy/Radial/LogProfile` (`TauCeti.radialLogProfile`, the test functions of
  §2.1), `Analysis/Calculus/Hardy/GroundState` and `Analysis/Calculus/Hardy/LogRemainder`
  (the exact inverse-square weight in `n` dimensions), and `Analysis/Inequalities/Hardy/Interval`
  (`TauCeti.hardy_integrableOn_Ioc_div_sq`, the step of §4.3 without extension by zero). Only the
  module descriptions were read.

### Not checked

- §§2.3, 3.1, 3.2, 3.3, 4.3 and 4.4 rest on own arguments, checked by hand; nothing is proved in Lean.
- The numbers were recomputed for §4.1 (Bessel functions), `q = 1/x`, the example of Harris, `e^{2π}`,
  the zero of `J₀` and the energy in §1.1. The Riccati identity of §2.3 was checked with sympy.
- #3530 itself was not read.

## Pre-review and submission, 29 December 2026

Main is at `35371276c7f`, with Tau Ceti `9843f4f` (Lean and Mathlib unchanged), and has
RegularSturmLiouvilleProblems (pull request 3530, merged). It owns no target of this roadmap; it is
named in the overview and in Scope. It has no Picone identity (the note above is wrong on this): its
§1.4 is a comparison theorem proved with Prüfer angles.

An independent reviewer found no false statement. Applied:
- solutions with given data are a target of §1.1 with a route; the later sections need only §1.1.
  The reviewer proposed to take uniqueness from RegularSturmLiouvilleProblems §1.1. Tau Ceti's linear
  theory, used anyway for existence, gives it, so there is no dependence on that roadmap;
- §3.3 asks for `|f| ≤ M|x − c|` near `c` only, without a sign of `f`;
- §4.3 uses Tau Ceti's Hardy inequality on a bounded interval.
