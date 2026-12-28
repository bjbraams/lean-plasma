# Notes on the draft

Working notes, not part of the submission. This draft is one of the two parts into which
CollisionInvariantsHTheoremLinearTransport was split on 28 December 2026, by decision of the owner.
The other part is LinearizedCollisionOperatorsAndLinearTransport. The history before the split, with the two reviews and the full list of
locators and numerical checks, is at the end of this file; section numbers there are the old ones.

## The split

- This part has the old Layers 1 to 3 and §§4.1 and 4.2, with unchanged section numbers.
  `core = true`.
- The mathematical text and the Lean statements are those of the undivided draft. New are the
  overview, the conventions, Scope, consumers, supplier contracts and worked examples of each part.
- §2.4 now defines `P_l` itself, and §4.1 no longer points to the density of the finite-energy space.

## Submission

- Every supplier is on main. It does not need HermiteExpansionsInPolarCoordinates or LaguerreJacobi.
- HardSphereDynamicsAndKineticLimits could name this roadmap under Downstream consumers, where it
  leaves the converse for collision invariants to another roadmap.
- For the pull request description: the later Tau Ceti results `TauCeti.HardSphere.maxwellian`,
  `maxwellian_apply` and `maxwellian_scatter_mul`, which are not at the pin.

## Points to verify

- Own arguments: §4.1, completeness of the finite-energy space for the Landau form; §2.4, sets of
  angles; §1.3, two maps in dimension two; §2.4, the general measurable case.
- Locators read in the text: Chapman–Cowling §3.2, p. 50, §4.1, pp. 67–68, §4.41, p. 84;
  Lifshitz–Pitaevskii §4, pp. 11–13; Baranger–Mouhot, pp. 2–3; Villani, p. 18.

## Independent review after the split, 28 December 2026

A reader who had not seen the notes derived the routes of §§1.2, 1.3, 2.4 to 2.6, 3.3 and 4.1 by hand,
compared the Lean statements with the README and opened the suppliers. No Lean statement was false.
Corrected: the behaviour of `S_ω` under `O(d)` in §2.1, which was false for a fixed `ω`; symmetry of the
kernels in the linearization of §4.1; the last step for two maps in §1.3, and the step on zeros in §2.4;
the Gaussian integrals on `E`, for which a lemma in dimension one had been named; the boundary with
DifferentialEntropyAndEntropyPower; the hypotheses of the results in lean-plasma; the supplier contracts.
The Hilbert space of §4.1 is written `𝓗`, since `H` is the entropy functional.

## History before the split

This is the text of the notes of the undivided draft. Old and new section numbers: Layers 1 to 3 and §§4.1, 4.2 are unchanged, in
CollisionInvariantsAndHTheorem. In LinearizedCollisionOperatorsAndLinearTransport, §§4.3 to 4.7 are
§§1.1 to 1.5, §§5.1 to 5.5 are §§2.1 to 2.5, and §§6.1 to 6.4 are §§3.1 to 3.4.

Working notes, not part of the submission. Draft of 28 December 2026.

### Plan

- Origin: tasks B1 (parallel differences) and B2 (rotations and constrained inverses) of
  `Topics.md`, Appendix A.1. B1 is Layer 1, B2 is Layers 5 and 6, and Layers 2 to 4 connect them.
- The draft was written from FluidMechanicsAndKineticTheoryDictionary in pull request 8428 at head
  `36458f8`, merged on 28 December 2026. The section references resolve on main, and
  §§6.1–6.8 there were reread after the merge.
- Pins of `Suggested.lean`: Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`.

### Beyond the plasma application

- §1.2 and §1.3: almost all pairs, any measure that charges no line, and families in which only
  different members are compared. lean-plasma assumes that each species collides with itself.
- §§2.4 and 2.5: measurable invariants, and integrable densities without other assumptions.
- Boltzmann operators, unequal masses, every dimension `d ≥ 2`, general weights.
- §§4.3 and 4.4: diagonalization and sharp gaps for Maxwell molecules. This takes in part of B5.
- §5.3: the maximum principle with a skew part. §6.1 and §6.2: dimensions other than three.

### Ownership check (upstream/main `9ba955ae5`, pull request 8428)

- Exact-phrase search of all README files on main. "Collision invariant": only
  HardSphereDynamicsAndKineticLimits. No match for "H-theorem", "linearized Boltzmann" or
  "linearised collision". "Onsager" occurs in four roadmaps on other subjects.
- Open pull requests were searched by title and text with five keywords; only 8428 is related.
- HardSphereDynamicsAndKineticLimits leaves the H theorem and the converse for collision invariants
  to a roadmap on the Boltzmann equation, together with the Cauchy problem. This draft takes the
  first two. Its sentence under Downstream consumers could name this roadmap in the same pull request.

### Locators read in the text

- Chapman–Cowling: §3.2, p. 50; §4.1, pp. 67–68; §4.41, p. 84.
- Lifshitz–Pitaevskii: §4, pp. 11–13; §9, pp. 27–28; §10, pp. 33–34; §13, pp. 44–46.
- Baranger–Mouhot: pp. 2–3, 5, 6, 7. Mouhot: pp. 5, 8, 10. Villani: p. 18.
- Proofs of the theorems of Baranger–Mouhot and Mouhot were not checked, only the statements.

### Numerical checks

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

### Points to decide or verify

- §4.6, weighted coercivity: the source states it for the domain of the operator; the draft states it
  for all `h` with values in `[0, ∞]`, with own routes for the extension.
- Own arguments that deserve an independent reading: §4.1 (completeness of the Landau form domain),
  §4.5 (comparison of the forms), §4.6 (form core, absence of a gap), §4.7 (harmonic components).
- §6.4 excludes the Coulomb interaction with a magnetic field on the whole space, for lack of a gap.
  This is the case of most interest for plasma physics. For `Ω = 0` the energy space of §4.6 would do.
- Coercivity for several species of different masses is not a target. Daus, Jüngel, Mouhot and
  Zamponi (arXiv:1504.05416), Theorem 3, p. 8, treat several species.
- `core = true` follows the dictionary's `metadata.toml`; mathematical physics leaves the key out.
- Prior formalization: lean-plasma is five commits ahead of its remote. Push before submission.
- No `body.md` (pull request description) and no independent pre-review yet.

### Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
connection hypothesis is symmetric in the pair, division rings replace fields in §1.1, §2.4 has the
target `ae_eq_const_of_ae_inner_mem`, and the H-theorem and the kernel of the linearized operator
need only a set of angles of positive measure. The constant in §4.5 depends on the bounds only, not
on the kernels.

Remaining: The draft cites HermiteExpansionsInPolarCoordinates §§2.2 and 3.2, so that draft has to
be submitted first. The statement on sets of angles was proposed by the reviewer and proved on paper
only.

### Second review, December 2026

A second independent reader reviewed the parts that were rewritten after the first review: no Lean
statement was changed. The Mathlib lemma in §1.1 is now the one for division rings, `0 · ∞ = 0` is a
convention, and the Landau case of §4.5 has a route through the Boltzmann case with `b = 1`. This
route was found after the second review and simplifies the reviewer's; the constant was derived by
hand, and nobody else has read it.

### Revision after the review, 28 December 2026

#### Items of the review

- §6.4, span: confirmed, the statement was false. `𝒱_l` is now the space of sums `Σ g_i(|v|)Y_i(v)`
  over a fixed basis, equal to `P_l𝒱`. That `P_l` preserves the finite-energy space and splits the
  form is a target of the added §4.7. The rotation term acts on the angular factor only.
- §6.4, form domain: the kernels are now restricted. Maxwell molecules need a positive finite angular
  moment, hard potentials the finite-energy condition of §4.7. The example `Φ = 1`, `b = ∞` is a
  Check in §§4.7 and 6.4.
- §4.4: equality modes are `g(√β(v − u))`. The gap constant can be zero or infinite; both are said.
- §4.6, operator domain: removed by stating the inequalities for all `h` in `[0, ∞]`. The operator is
  defined in §4.7 through Tau Ceti's `closedFormOperator`, with its domain and the density of `𝓓`.
- §4.6, no gap: the route now has a nonzero bump and the split at `|w| = |v|/2`.
- §4.5: the comparison is a target of its own (`boltzmannForm_le_landauForm`) for `Φ ≤ α`, with the
  slicing and the approximation on the sphere.
- §§5.1–5.3: coercivity of the flip and of the sum is derived (`isCoercive_flip`, `isCoercive_add`,
  proved). `c > 0` is stated. The draft's `response` is gone; `IsCoercive.solutionOfInner` of Tau Ceti
  is the same map. `inner_response_flip` is then two lines and is proved in `Suggested.lean`.
- Reuse: §2.1 consumes `TauCeti.HardSphere.scatter` for equal masses (`postCollision_eq_scatter`,
  proved). The Maxwellian is related to HardSphereDynamicsAndKineticLimits §9.1, and the operators to
  the dictionary's in §4.7 and in Scope.
- Reuse, not followed in the README: `TauCeti.HardSphere.maxwellian`, `maxwellian_apply` and
  `maxwellian_scatter_mul` are not at the pin. Use them when the pin moves.
- Splitting, and `core`: see the recommendation below. Neither was changed.

#### Own findings

- §§6.1 and 6.2: the README says that the coefficients are unique; the Lean statements now have `∃!`.
- §3.1: a condition under which `Q_ij` is classical is given.
- §4.1: the Landau completeness route was incomplete; it now has the averaging against `χ`.
- §4.2: `ι` is nonempty in the dimension formula.
- §4.6: the weighted estimates need lower bounds of the kernels only. For `d = 2` the range of the
  statement without a gap is empty.
- §5.4: the reference to GalerkinMethodsAndLagrangeFiniteElements §1.1 was not needed and is gone.
- LaguerreJacobi is cited at §1.1, where the polynomials are defined.
- `*Needs:*` precedes the Checks in every section. The closing list of `#check`s is gone.

#### Recommendation on a split (for the owner)

Part A, "Collision invariants and the H-theorem" (`CollisionInvariantsAndHTheorem`): Layers 1 to 3
and §§4.1 and 4.2. It does not need HermiteExpansionsInPolarCoordinates or LaguerreJacobi, so it
can be filed at once.

Part B, "Linearized collision operators and linear transport"
(`LinearizedCollisionOperatorsAndLinearTransport`): §§4.3 to 4.7 and Layers 5 and 6. It needs Part A
§§2.1, 2.2, 3.1, 4.1 and 4.2, and HermiteExpansionsInPolarCoordinates §§2.2 and 3.2.

What a split changes:

- Section numbers of Part B, and the references between §6.4 and Layer 4.
- `Suggested.lean` of Part B needs copies of `postCollision`, `landauKernel`, `maxwellian`, the
  two forms and `IsOrthogonalPerturbation`, as roadmaps do not import each other.
- The Summary, Scope, consumers and supplier contracts are divided. Worked example 1 goes to A,
  example 3 to B, and example 2 is divided.
- Part B has to be filed after Part A and after HermiteExpansionsInPolarCoordinates.

Recommendation: split, A first. A is self-contained and is the strongest part, and B has all the
statements with own arguments listed above. A further separation of Layer 5 with §§6.1 to 6.3 is
possible, as they use no kinetic theory, but they are short and §6.4 is their only application here.

On `core`: the review would omit it for a single roadmap that ends in gas transport, and keeps it as
defensible for an analysis proposal. If the roadmap stays whole, omit it; after a split, keep it for A
and omit it for B.

#### For the pull request description

- No related open pull request was found in the list of 28 December 2026, by title.
- Later Tau Ceti results: the three on Maxwellians above, and
  `ContinuousLinearMap.exists_mem_sub_mem_orthogonal_of_coercive`.
- HermiteExpansionsInPolarCoordinates has to be on main first.

#### Checked

- `Suggested.lean` compiles at the pins with 25 `sorry` warnings and no other message.
- `check_sections.py --strict`, on a copy of main with this draft and
  HermiteExpansionsInPolarCoordinates added: no finding.
- Numerically: the bound `2S²|z|² sin²θ` of §4.7 at 200000 random collisions, `d = 2, 3, 4`; the
  constant of §4.5 on `𝓗_{0,2}` and `𝓗_{1,1}`, `d = 2, 3, 4`; the eigenvalues of `ā` for the Coulomb
  case at `|v| = 6, 12, 24, 48`.
- Statements and assumptions of Baranger–Mouhot, Theorems 1.1 and 1.2, and of Mouhot, Theorems 1.1
  and 1.3, were read again in the arXiv versions.

#### Not checked

- The own arguments listed under "Points to decide or verify" were derived by hand only. The
  extension of Mouhot's Theorem 1.1 to all `h` for `γ > 0` uses Grad's estimates for truncated
  kernels, with bounds uniform in the truncation; these were not looked up in a source.

Submitted as pull request 9846 on 28 December 2026.
