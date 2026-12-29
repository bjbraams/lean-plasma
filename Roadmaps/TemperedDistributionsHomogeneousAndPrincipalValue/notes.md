# Notes on the draft

Working notes, not part of the submission. This directory is an amendment of a roadmap on main
(TauCetiRoadmap `ece7efb6978`, 28 December 2026; the roadmap came with pull request 5880).
`README.md` and `Suggested.lean` are main's files plus the changes listed here; `metadata.toml` is
main's file. `fingerprint-changes.toml` goes to `goals/fingerprint-changes/`, under a name not used
there, for example `TemperedDistributionsHomogeneousAndPrincipalValue-critical-degree.toml`.

## Exact differences from main

README.md:
1. Summary: one new paragraph on 2.4–2.8 (the line it splits keeps its words); in the paragraph on
   sources, "the distributions of degree `−n`" and Hörmander are added.
2. How to read the build: the sentence on Layer 2 names 2.4–2.8. The paragraph on the order of the
   layers is unchanged, and still true.
3. New §§2.4–2.8 at the end of Layer 2.
4. Downstream consumers: "and its Laplacian (2.5)", and three new entries.
5. Scope and ownership: a clause for 2.4–2.8 in the owned list; five new entries under *Not owned
   here*, after the one on RelativisticQuantumFieldTheory §6.7.
6. Supplier contracts: four new entries under Mathlib and six under Tau Ceti.
7. Beyond this roadmap: the entry on degree `−n` is replaced by one on the degrees `−n − k`, since
   2.6–2.8 now build it. This is the only text of main that is removed.
8. Prior formalization: a paragraph on lean-plasma. References: Gilbarg–Trudinger, Hörmander.

The Conventions and the text of every existing section are identical to main's. The earlier draft had
reflowed about 25 passages of existing sections; all of that is undone.

Suggested.lean: names in the two lists of the module docstring; the reasons for the new prose
headlines there; the declarations of 2.4–2.8 before Layer 3; eleven `#check`s at the end. The new
`open scoped` commands are inside the new sections, because a command at the top of the file enters
the signature of every existing declaration.

## Fingerprints

- 21 units change, all through the opening material only (20 sections and layers, and Layer 2).
- `[[roadmap]]`, editorial, 20 units: the Summary and the guide name the new sections; what the
  existing sections require is unchanged.
- `[[section]]` Layer2, strengthened: the layer gains 2.4–2.8. Other amendments on main record an
  added section in the same way ("the layer gains …").
- With this file `check_fingerprint_changes.py` reports 0 unclassified and 0 problems. It must be
  run again if the opening material changes or main changes this roadmap: the digest depends on both.
- No entry at all would be needed if the Summary and the guide were left as on main. They would then
  not mention five sections, against "Open with an overview", so the opening was changed.

## Roadmaps on main that cite this one

FourierTransformPositivityInversionAndClassicalPairs (§§4.1, 4.2, 5.2),
FractionalIntegralsAndAbelIntegralEquations (§§2.3, 3.1), ConjugateFunctionAndFiniteHilbertTransform
(§3.1) and HilbertTransformOnTheLine (by name). All are remarks on ownership or consumers. The cited
sections keep number, heading and text. No goal file names this roadmap. `check_sections.py --base`
finds no new cycle or unresolved reference.

## Revision after the review, 28 December 2026

- *Measurability of `f` in 2.4*: correct; added to the first two statements, with a Check.
- *The last identity of 2.4*: correct; it is now a remark that names Tau Ceti's theorem, not a target.
- *First pole in 2.6*: correct; the limit is for `Re z > −n`, or for the continuation of 2.3. Check
  added.
- *Weighted integrability of the symbol in 2.8*: correct; almost everywhere convergence and weighted
  integrability are now part of the statement in the README and in Lean, with the route proposed.
- *RelativisticQuantumFieldTheory §6.7*: 2.6 has the change of the radius of subtraction, and
  *Scope and ownership* says how `W_Ω` compares on compactly supported tests.
- *Reuse*: `hasWeakFDerivOn_norm_rpow_mul_inner` does exclude the exponent `−n`. No target of main is
  removed because Tau Ceti implements it.
- *Mathlib #36595*: see below. The weighted condition is kept.

Found in this revision:
- 2.8 rested on 4.1, a later layer. The product rule of 1.3 gives the smoothness of the transform of
  the part cut off near `0`, so 2.8 needs Layers 1 and 2 only and the order of the layers stands.
- 2.4: the bounds for `f log f` were attached to `m − j` without the condition `m − j ≥ k`; now
  stated. A separate bound with an exponent `1 − δ` was not used and is removed.
- 2.7: the normalization of `G` for `n ≥ 3` was not fixed; the gradient of `G` for `n = 2` and the
  second derivatives of `G ∗ f` had no route.
- 2.8: `IsSmoothOffZero` had no bullet; `n ≥ 1` was missing from the third theorem in the README;
  the homogeneity of the symbol was attached to a Lean name that does not state it.
- The Check of the gradient in 2.5 ended in a truncated, not a rounded, digit.

## Ownership check

- Read: RelativisticQuantumFieldTheory §§6.7, 7.1, 7.3; GeneralEllipticBoundaryProblems §3.1;
  RealVariableHarmonicAnalysis §9.4; PDE §2.3; FluidMechanicsAndKineticTheoryDictionary §6.8. The
  earlier draft also read NewtonianPotentialAndKelvinTransform Layer 4, TimeHarmonicScattering §1.1
  and CapacityAndFinePotentialTheory §8.2.
- The screened kernel and its limit are RelativisticQuantumFieldTheory's, so nothing is proposed.
- The Hessian of `|x|`, as a weak derivative, is in Tau Ceti at the pin. The next degree is 2.6, 2.7.

## For the pull request description

- An amendment: main's targets are unchanged, 2.4–2.8 are new; 17 new theorems with `sorry` and
  4 new definitions, 42 theorems with `sorry` in all.
- Tau Ceti after the pin (seen at `5b28ce2a597`): `ofIntegrableWeighted`, `principalValueInv` and its
  transform, and the Dirac comb implement targets of main
  (`TauCeti/Analysis/Distribution/TemperedDistribution/{Weighted,DiracComb}.lean` and
  `PrincipalValue/`). A search by name and by content there found nothing of 2.4–2.8.
- The earlier draft listed open Tau Ceti pull requests 62530, 70336 and 70970 on other sections of
  this roadmap. Their state was not checked again.
- Mathlib pull request 36595 (from the review; not opened here): distributions of locally integrable
  functions of polynomial growth. The weighted condition of 2.1 and 2.4 is weaker.
- Open roadmap pull request 6098 (Radon transform) uses distributional Fourier theory and does not
  overlap. No title in the list of open pull requests suggests an overlap.
- lean-plasma `800389f` is public and pushed.

## Checked

- All numbers in the Checks of 2.4–2.8 were recomputed by quadrature on both sides.
- Dimension `0`: both sides of every Lean statement are `0`, or `n ≥ 1` is assumed.
- Locators read in the books: Grafakos (2.4.12), Propositions 2.4.7, 2.4.8 and 5.2.3, Lemma 5.2.5,
  (5.2.2), Exercise 5.1.10; Hörmander, Theorem 3.2.5 (the 1983 edition); Gilbarg–Trudinger, Lemma 4.2.
- `Suggested.lean` compiles at the pins with `sorry` warnings only.

## Not checked

- The locators of the sections that main already has.
- The routes marked "proved here" are our own: 2.4–2.7, and in 2.8 the bounds, the constant and
  `c = 0`. They were read again step by step, not formalized.

## Decision of the owner, 28 December 2026

The amendment may change the overview of the roadmap on main, so that the Summary and the layer guide
name §§2.4–2.8. `fingerprint-changes.toml` goes with it.

## Pre-review and submission, 29 December 2026

Main is at `35371276c7f`, with Tau Ceti `9843f4f` (Lean and Mathlib unchanged); main's copy of this
roadmap has not changed. An independent reviewer found no false statement and no wrong constant.
Applied:
- `IsSmoothOffZero` is removed. 2.8 uses Tau Ceti's `Distribution.singularSupport`, and the theorem
  is `IsHomogeneous.singularSupport_fourier_subset`;
- 2.7 uses integration by parts for a scalar and a vector-valued function;
- the constant in 2.8 also needs `Γ′(1/2)`;
- *Needs* of 2.4 without what no target uses.

GeneralEllipticBoundaryProblems §3.1 states the decomposition of a multiplier of degree `0` under
"prove", without a reference. Scope draws the boundary; that roadmap is not edited. A later edit there
could cite 2.8.

Tau Ceti at the new pin has `principalValueInv` and the Sokhotski–Plemelj limits
(`TemperedDistribution/PrincipalValue.lean`), which are targets of main's Layer 3.

There are now 17 new theorems with `sorry` and 3 new definitions.

## Scope flag on pull request 9997, 29 December 2026

The first review put the label `possibly-out-of-scope`: §2.4 (two densities) had no published source
and cited lean-plasma for special cases. With the owner's approval:
- §2.4 is removed; §§2.5–2.8 are now §§2.4–2.7 (section numbers above are the old ones). 13 new
  theorems with `sorry`, 38 in the file.
- Locators are added, read in the books: Mitrea (2nd ed. 2018), Duistermaat–Kolk, Problem 14.60,
  Hörmander, (3.2.24)′ and Theorems 3.2.4 and 7.1.18. "Proved here" no longer occurs; the README says
  where a target is more general than its source.
- Weighted Young inequality, if §2.4 is wanted later: Brandolese, IMRN, Proposition 3.2
  (arXiv 1202.0718). No source was found for the differentiation and integration by parts rules.
