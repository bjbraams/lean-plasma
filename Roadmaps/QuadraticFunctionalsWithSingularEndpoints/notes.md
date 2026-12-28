# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B12 of
`Topics.md`, Appendix A.2 (SUYDAM.1, TEAR.1, TEAR.2, ENERGY.5, ENERGY.6, LIN.4).

## Decision: a separate roadmap for the one-dimensional part only

- The first half of B12, closed forms, Friedrichs extensions and the representation theorem, needs
  no roadmap. It is owned by OperatorTheory/UnboundedOperators §§4.7, 4.8 and 4.10, and density of
  fields with a vanishing normal trace by SobolevDifferentialForms §§3.3, 3.6 and 5.3.
- Open pull request #3530, RegularSturmLiouvilleProblems, treats regular problems and excludes
  singular ones. It is cited by name. If it is not merged, the README has to be changed.
- No roadmap has criteria for a double zero of the leading coefficient or a jump at a simple pole.

## What goes beyond lean-plasma

lean-plasma has §2.1 (first target), §2.2 for `σ = 1`, the limits of §4.1 and the example of
Harris. Beyond it are Layer 1, §§2.3, 3.1 to 3.3, existence in §4.2, and §§4.3 and 4.4.

## Locators

Printed page = page of the file minus: Freidberg 20, Goedbloed et al. 20, Giaquinta–Hildebrandt 24,
Biskamp 14, Van Brunt 8. The cited passages were read, with two exceptions: of Van Brunt
§10.4 only the headings and pages were compared, and of Theorems 1 and 2 of Giaquinta–Hildebrandt,
pp. 283–284, only the first lines. Newcomb 1960, Suydam 1958 and Furth et al. 1963 are not available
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
