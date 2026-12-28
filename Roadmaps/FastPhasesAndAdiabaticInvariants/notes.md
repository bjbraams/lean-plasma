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
