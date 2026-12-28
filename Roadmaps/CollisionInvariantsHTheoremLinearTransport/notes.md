# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026.

## Plan

- Origin: tasks B1 (parallel differences) and B2 (rotations and constrained inverses) of
  `Topics.md`, Appendix A.1. B1 is Layer 1, B2 is Layers 5 and 6, and Layers 2 to 4 connect them.
- The draft was written from FluidMechanicsAndKineticTheoryDictionary in pull request 8428 at head
  `36458f8`, merged on 28 December 2026. The section references resolve on main; the text of
  §§6.1–6.8 there has not been reread since the merge.
- Pins of `Suggested.lean`: Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`.

## Beyond the plasma application

- §1.2 and §1.3: almost all pairs, any measure that charges no line, and families in which only
  different members are compared. lean-plasma assumes that each species collides with itself.
- §§2.4 and 2.5: measurable invariants, and integrable densities without other assumptions.
- Boltzmann operators, unequal masses, every dimension `d ≥ 2`, general weights.
- §§4.3 and 4.4: diagonalization and sharp gaps for Maxwell molecules. This takes in part of B5.
- §5.3: the maximum principle with a skew part. §6.1 and §6.2: dimensions other than three.

## Ownership check (upstream/main `9ba955ae5`, pull request 8428)

- Exact-phrase search of all README files on main. "Collision invariant": only
  HardSphereDynamicsAndKineticLimits. No match for "H-theorem", "linearized Boltzmann" or
  "linearised collision". "Onsager" occurs in four roadmaps on other subjects.
- Open pull requests were searched by title and text with five keywords; only 8428 is related.
- HardSphereDynamicsAndKineticLimits leaves the H theorem and the converse for collision invariants
  to a roadmap on the Boltzmann equation, together with the Cauchy problem. This draft takes the
  first two. Its sentence under Downstream consumers could name this roadmap in the same pull request.

## Locators read in the text

- Chapman–Cowling: §3.2, p. 50; §4.1, pp. 67–68; §4.41, p. 84.
- Lifshitz–Pitaevskii: §4, pp. 11–13; §9, pp. 27–28; §10, pp. 33–34; §13, pp. 44–46.
- Baranger–Mouhot: pp. 2–3, 5, 6, 7. Mouhot: pp. 5, 8, 10. Villani: p. 18.
- Proofs of the theorems of Baranger–Mouhot and Mouhot were not checked, only the statements.

## Numerical checks

All passed. Run with numpy, scipy and sympy.

- §2.1: conservation, involution, determinant and grazing derivative, `d = 2, 3, 4`, masses 1, 2.5.
- §1.3: dimensions of the solution spaces for finitely many pairs, and the circle example.
- §1.1: 8 maps over `𝔽₂`.
- §4.3, Landau: symbolic, `d = 2, 3, 4`, six polynomials each.
- §4.3, Boltzmann: quadrature at one point, `d = 3`, for `b = 1` and `b = 1 + c + c²`.
- §4.4: the inequality for `C^k P_l(C) + S^k P_l(S)` on a grid, `d = 2, 3`, `k ≤ 15`.
- §4.6: the coefficient of the Coulomb case at `|v| = 3, 6, 12, 24`.
- §5.3, §6.1, §6.2, §6.3, §6.4: random matrices, dimensions of commutants for `d = 2, …, 5`, the
  example `λ = 12`, `Ω = 5`, and the norms of the sources.

## Points to decide or verify

- §4.6, weighted coercivity: the theorem is stated in the source for the domain of the operator. It
  is a target in prose only; it has no statement in `Suggested.lean`.
- §4.1, completeness of the Landau form domain, and §4.6, absence of a gap, are own arguments. They
  deserve an independent reading.
- §6.4 excludes the Coulomb interaction with a magnetic field on the whole space, for lack of a gap.
  This is the case of most interest for plasma physics. For `Ω = 0` the energy space of §4.6 would do.
- Coercivity for several species of different masses is not a target. Daus, Jüngel, Mouhot and
  Zamponi (arXiv:1504.05416), Theorem 3, p. 8, treat several species.
- `core = true` follows the dictionary's `metadata.toml`; mathematical physics leaves the key out.
- Prior formalization: lean-plasma is five commits ahead of its remote. Push before submission.
- No `body.md` (pull request description) and no independent pre-review yet.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
connection hypothesis is symmetric in the pair, division rings replace fields in §1.1, §2.4 has the
target `ae_eq_const_of_ae_inner_mem`, and the H-theorem and the kernel of the linearized operator
need only a set of angles of positive measure. The constant in §4.5 depends on the bounds only, not
on the kernels.

Remaining: The draft cites HermiteExpansionsInPolarCoordinates §§2.2 and 3.2, so that draft has to
be submitted first. The statement on sets of angles was proposed by the reviewer and proved on paper
only.

## Second review, December 2026

A second independent reader reviewed the parts that were rewritten after the first review: no Lean
statement was changed. The Mathlib lemma in §1.1 is now the one for division rings, `0 · ∞ = 0` is a
convention, and the Landau case of §4.5 has a route through the Boltzmann case with `b = 1`. This
route was found after the second review and simplifies the reviewer's; the constant was derived by
hand, and nobody else has read it.
