# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B11 of
`Topics.md`, Appendix A.2 (GC.2 to GC.5, ADIAB.1, ADIAB.2, DK.1).

## Decision: a separate roadmap

- PeriodicAveragingForODEs has a fixed period, first order, and excludes higher-order averaging. The
  frequency that depends on the slow variables needs a different corrector, and the remaining layers
  do not fit its scope.
- "Adiabatic invariant", "guiding centre", "nearly periodic" and "higher-order averaging" do not
  occur in the README files of main at `974480aa8` or in the open pull requests.
- Open pull request #480 (Hamiltonian systems and moment maps) and #3907 (periodic orbits and the
  Poincaré map) are neighbours without overlap.

## What goes beyond lean-plasma

lean-plasma has the algebra of the averages over a rotation and no estimate of an error. All targets
with estimates (Layers 1, 2, 4 and 5) are beyond it.

## Locators

Printed page = page of the file minus: Arnold–Kozlov–Neishtadt 11, Arnold 12,
Sanders–Verhulst–Murdock 19, Northrop 18; plus 692 for Cary–Brizard. The cited passages were read,
except the proof of Theorem 2.9.4 of Sanders–Verhulst–Murdock, which was read in part.

## Own arguments, to be checked by a reviewer

- §2.1 with a remainder instead of a formal series, and without inverting the change of variables.
- §3.1 by the trace of the equation for `ω`; §3.2, the determinant.
- §4.2: the locality of `w` in `λ`. It depends on the canonical construction with generating
  functions of mean zero. A construction order by order without it leaves an integral over `λ`.
- §4.3, the bound without a small parameter.
- §§5.1 and 5.2: the correctors as polynomials in `v`, and the constants uniform for `0 < ε ≤ 1`.
  `B` is assumed `C²`.

## Numerical checks

- §1.1, §4.3, §5.1 and §5.2: Runge–Kutta integrations with tolerances of `10⁻⁹` or less.
- §3.2: the determinant and the equations of motion for two nonconstant examples.
- §4.3: the function `k` compared with the derivative of the action at one point.

## Open points

- Filing order: after LinearFlowsOnToriAndSmallDivisors; see the last section.
- The title is a proposal. "Nearly periodic systems" is the usual name in plasma physics.
- The drifts of the guiding centre over the time `1/ε`, which plasma physics uses, are left to the
  section "Beyond this roadmap". They are the natural next layer.
- A field that is nonzero near the orbit suffices in Layer 5; the statement asks it everywhere. The
  second numerical example has zeros on the circle `x² + y² = 3`, `z = 0`, away from the orbit.
- In `Suggested.lean` the frequency is `w`, since `ω` is a token of the notation for `ContDiff`.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. All
data are on open sets, §2.2 is for every change of variables with the properties of §2.1
(`IsElimination`), including periodicity, and §3.1 is a statement at a point. §1.2 is a theorem on
fast motion along the orbits of a circle action, and Layer 5 is a corollary. The field in the
example of §5.1 was replaced, because the earlier one has zeros. Layer 5 and the Lean names have
mathematical names.

Remaining: §1.2 was proposed by the reviewer and derived again when it was written; it has no
independent check in its present form. PeriodAndActionIntegralsOfPotentialWells names this subject
as a consumer and is not cited here, as it is not submitted.

## Second review, December 2026

A second independent reader reviewed the parts that were rewritten after the first review: no Lean
statement was changed. The README now states the restriction to small `ε`, the routes of §§1.1, 1.2,
2.2 and 4.2 were completed, and two suppliers were corrected.

## Revision after the review, 28 December 2026

Pins: Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`. `Suggested.lean` compiles there with 12
`sorry`; `check_sections.py`, run in a copy of the upstream tree with both drafts, reports nothing.

Review items.

- *§5.2, reflection.* The claim was false. Now: `u = 0` exactly when `μ|B|` equals the energy; the
  motion reverses if `μ b · ∇|B| ≠ 0` there, and is at rest for all times if it is zero. Check added.
- *§2.2, `N = 0`.* The route was wrong as described. It now compares `y` first with the solution of the
  averaged system from `x(0)`. This gives `O(ε)` for every `N`, and also the compact set that the case
  `N ≥ 1` needs. The statement is unchanged; Check for `N = 0` added.
- *§4.3, `t ≥ 0`.* Added to the README.
- *§4.3, action in Tau Ceti.* `instantaneousAction w x t` is `oscillatorAction 1 (w t)` at `(x, x')`.
  The theorems are renamed accordingly.
- *Layer 3.* Kept, with its role and its independence of the other layers stated. §3.2 is a worked
  example. The term with the time derivative is named as what is added; Noether's theorem is
  disclaimed. §3.2 keeps its Lean name, since the determinant is not a one-line computation.
- *Reuse of `PeriodicAveraging.mean` and `centeredPrimitive`.* Done; `phaseMean` is gone.

The orbit integral of §1.2.

- The derivative identity is owned by LinearFlowsOnToriAndSmallDivisors §2.2 and cited here. Smooth
  dependence on the point and the error bound stay here.
- File this draft when that roadmap is on main. If it is still an open pull request, name it in prose
  and replace the citation in the route and in *Needs* by this argument, which uses only the pinned
  Tau Ceti: `m(z) = centeredPrimitive (2π) h_z 0`, an iterated integral that is `C¹` in `z`; by
  uniqueness of the primitive with mean zero, `m(Φ_t z) = centeredPrimitive (2π) h_z t`.

Own findings.

- §3.1 cited `second_derivative_symmetric`, which asks for differentiability everywhere. The data are
  `C²` near one point, so the supplier is `ContDiffAt.isSymmSndFDerivAt`.
- §1.2: the open set `P` with `ψ : O → P` was in Lean and not in the README.
- §4.2: the hypotheses on `K` and `I(0)` were missing in the README. §4.3: `w > 0` was missing in the
  second target, and `J(0) = 0` in the route.
- The overview now states the theorems with their hypotheses.
- All integrations in the Checks (§§1.1, 4.3, 5.1, 5.2) were repeated, and agree.

For the PR description.

- Open roadmap pull request #480 (Hamiltonian systems and moment maps) also has conservation laws and
  symplectic flows; the term here is the time derivative of the one-form.
- After the pin Tau Ceti has more of PeriodicAveragingForODEs (`BoundedCorrector`, `Comparison`,
  `Corrector`, `Limit`), first order with a given periodic dependence on time.
- Mathlib pull requests were not searched in this revision.

Not checked: the locators were not read again; nothing is proved in Lean. The order-by-order
canonical construction in §4.2, with the locality of `w` in `λ`, deserves a specialist's reading.

## Revision for submission, 29 December 2026

Pins: Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `9843f4f`; 12 `sorry`. An independent reader found
no false statement and recomputed all numbers.

- *LinearFlowsOnToriAndSmallDivisors is no longer a supplier.* §1.2 uses Tau Ceti's
  `centeredPrimitive`. The reader proved in Lean the shift identity and the `C¹` dependence on the
  point. A citation in *Needs* of a roadmap that is not on main fails the `sections` check.
- *§4.2.* The route by canonical maps used generating functions that no supplier has. It now uses Lie
  series, and does not need §2.1. Checked with sympy for `h = (2 + λ)I + I²/2`, a `k` with two
  coefficients, and `N = 2`.
- *§4.3.* The passage from `x` to a real angle is written out.
- *Locators.* Added: Sanders–Verhulst–Murdock §§7.8, 7.9; Arnold–Kozlov–Neishtadt Theorems 6.30 and
  6.32, §6.4.5 and Example 6.28; Northrop, pp. 42–44. All were read. Kruskal's paper of 1962 was not
  read, and is mentioned through Northrop.
- The overview has two hypotheses that it lacked. The docstrings state the mathematics.
