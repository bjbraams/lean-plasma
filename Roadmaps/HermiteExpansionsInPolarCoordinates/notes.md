# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers task B5 of `Topics.md`,
Appendix A.2, and records the decision on task B6.

## Task B6: no roadmap

The needs of B6 are owned by merged roadmaps, with `Z(z) = i√π w(z)` for the plasma dispersion
function `Z` and the function `w`, `faddeeva`, of SpecialFunctionsEiLiErfIncompleteGamma.

- Definition, entirety, symmetries: that roadmap, §11.1. Relation to Dawson's integral: §11.3
  (`dawson_eq_faddeeva`). Power series and derivatives: §11.4 (`hasDerivAt_faddeeva`).
- Cauchy integral for `Im z > 0`: §12.1 (`faddeeva_eq_integral`). The values on and below the real
  axis follow because `w` is entire, with the value `e^(−x²) + 2iF(x)/√π` on the axis (Layer 11,
  Examples).
- Asymptotic expansion: §13.1, for `erfc` in the sector `|ph z| ≤ 3π/4 − δ`. For `w(z) = e^(−z²)
  erfc(−iz)` this is `−π/4 + δ ≤ ph z ≤ 5π/4 − δ`, so it contains the real axis. Zeros: §13.3.
- Dawson's integral itself: SpecialFunctionsParabolicCylinder §5.1.
- Bessel functions: SpecialFunctionsBessel §4.1 (generating functions, DLMF 10.12 and 10.35, which
  give the sums over `e^(−b) I_n(b)`), §4.2 (`hasSum_besselJ_sq` and the addition theorems), §11.2
  (DLMF 10.22.67, the Gaussian times `J_ν(at)J_ν(bt)`). Tau Ceti has the generating function of `J`.

What is left is short and belongs in lean-plasma: the moments `∫ tⁿ e^(−t²)/(t − z) dt` by division
with remainder, and `Σ n² e^(−b) I_n(b) = b` by differentiating the generating function.

## Task B5: a separate roadmap

- The conversion with constants has no owner. SpecialFunctionsAffineHeisenbergGroups lists the
  relations between Hermite and Laguerre polynomials among the matters it leaves out, and
  QuantumHarmonicOscillator leaves out several dimensions.
- An amendment to SpecialFunctionsHigherSpheres was considered. That roadmap is about the sphere and
  its groups; Layers 1, 4 and 5 here would not fit. LaguerreJacobi is about one variable.
- The eigenvalues on the sphere, also asked for in B5, are in RiemannianGeometry R8.1 and R8.2. The
  polynomial form in §3.1 is what the application needs, and it does not need the sphere.

## Beyond the plasma application

- §1: a commutative `ℚ`-algebra, any finite number of variables, rectangular matrices.
- §3.2 Fourier transform; §3.3 Hille–Hardy and Mehler's kernel; §4.1 brackets; §5.2 projection.
- §4.3: matrix covariances, one of which may be singular, and the converse for scalar variances.

## Relation to draft 1

§4.3 of CollisionInvariantsHTheoremLinearTransport proves the basis statement of §2.2 as part of
another target ("The basis"). When both are submitted, that bullet can cite §§2.2 and 3.2 here.

## Ownership check (upstream/main `974480aa8`)

- Searched the README files on main for: Hille–Hardy, 18.18.27, 18.12.13, Moshinsky, Talmi, Burnett,
  Fischer pairing or product, harmonic projection, trace-free projection, relative velocity, centre
  of mass, normal ordering, heat operator. No owner of a target was found.
- Open roadmap pull requests read: 3282 and 3283 (one dimension), 7689 (no polar basis).
- Open Tau Ceti pull requests with near titles: 72834 (Laguerre eigenfunctions of the Hankel
  transform), 72733 (zonal addition theorem), 64690 (Hermite matrix elements). By their titles they
  implement other roadmaps; their contents were not read. Repeat the search before submission.

## Locators read in the text

- Dunkl–Xu, second edition: p. 43 (2.6.14); p. 117, Proposition 4.1.6; p. 140 (5.1.5)–(5.1.7);
  p. 214, Theorem 7.1.15; pp. 219–220, Lemma 7.2.6 and Theorem 7.2.7; pp. 251–252, Propositions
  7.7.2 and 7.7.4 and Theorem 7.7.5.
- Andrews–Askey–Roy (6.2.4), p. 283; (6.2.25), p. 288. Zhdanov (4.1.1)–(4.1.3), pp. 79–80.
  Chapman–Cowling §7.5, p. 127.
- Misprint: the constant after Dunkl–Xu (5.1.6), read on the page image. See §2.1.
- No source was read for Burnett's functions or for Moshinsky's brackets. The names are used without
  a reference. Grad's paper of 1949 is cited only through Zhdanov.

## Numerical checks

In exact arithmetic: §1.3 (`d ≤ 3`, `n ≤ 3`), §1.2, §1.4, §2.1, §3.1, §4.1, §4.2 (three cases), §4.3
and §5.2, and the example. In floating point: §3.2 and §3.3.

## Doubts

- Own arguments, without a source for the statement as given: §§3.1 (the equivalence), 4.2, 4.3 (the
  converse) and the third bullet of §3.3.
- `core = true` is a proposal. The title is a proposal.
- The third bullet of §5.1 is integration by parts; RandomMatrices §2.5 has the first-order case.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
scalars are `𝕜`, the Hille–Hardy formula is for all real parameters, §5.1 is for functions of class
`C^k` with polynomial growth, and weighted means replace the example with two species.

Remaining: CollisionInvariantsHTheoremLinearTransport cites §§2.2 and 3.2 of this draft, so this
draft has to be submitted first.

## Revision after the review, 28 December 2026

Section numbers are unchanged. This section supersedes the statements above where they differ.

- `Suggested.lean`: no copied definitions; `heatMap` and `hermiteMap` are linear maps; three statements
  are proved. The Fischer pairing is Tau Ceti's `MvPolynomial.jetPairing`.
- §2.3: the Lebesgue basis has a Lean form. §3.2: exponential moments for any polynomial and complex
  frequency. §3.3: convergence of both series is part of the statement, and the extension from `a > -1`
  to all real `a` has a route with estimates. §4.1: any commutative ring; the orthogonality has an
  algebraic proof by `jetPairing_subst_toMvPolynomial`. §4.3: the sum of the covariances may be
  singular (`Matrix.covariancePseudoInverse`), and independence follows from Tau Ceti's
  `indepFun_gaussianResidual`. The Check for `S₂ = 0` was wrong for singular `S₁` and is corrected.
- *Needs* paragraphs precede the Checks and hold only what is used; supplier contracts match them.
- Upstream main `ece7efb6978` and Tau Ceti main `5b28ce2a597` searched again: no owner of a target.
- All numbers recomputed (sympy, mpmath). `check_sections.py --strict` reports no errors.
- `body.md` is the PR description; `../filing1/push-and-open.sh` pushes and opens the PR.
- A second independent reading found no false headline. Its eight points are applied: the kernel in the
  route of §3.2, the last steps of the Hille–Hardy route, the factor in the check `d = 2` of §1.3,
  suppliers for §§1.1, 4.3 and 5.1, module paths, and three neighbours in Scope.

- Submitted as pull request 9844 on 28 December 2026.
