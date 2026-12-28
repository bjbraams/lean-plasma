# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Covers tasks B7 and B8 of
`Topics.md`, Appendix A.2.

## Decision: a new roadmap

Checked on `upstream/main` at `974480aa8`, in the open pull requests of both repositories, and in
Tau Ceti at the pin `f98bd9c`.

- Boundary values. HilbertTransformOnTheLine has Hölder points for the principal value (§1.1) and
  almost everywhere boundary values (§2.1). Open PR #6096 (Stieltjes transform) has the mean of the
  two boundary values at Lebesgue points for densities on the half-line (§3.2) and the jump (§3.1).
  SpecialFunctionsAiry §7.6 has the one-sided limit for a `C¹` density on the half-line, as an
  auxiliary result. TemperedDistributionsHomogeneousAndPrincipalValue §3.3 has the distributional
  limit. None has continuity on the closed half-plane, the limit at infinity, derivatives up to the
  line or the Hölder bound. An amendment to HilbertTransformOnTheLine for Layer 1 is possible, but
  Layer 5 needs all of it, and it is only four sections.
- Zero counts. ConformalMapping §§5.4–5.9 has Jordan domains, which are bounded. Open PRs #4688
  (Routh–Hurwitz) and #4789 (robust stability) treat polynomials only. No hit for "Nyquist" or
  "Penrose criterion"; the search "signed crossings" gives braids, spectral flow (HeegaardFloer) and
  the Cauchy index of rational functions (RealAlgebraicGeometry).
- #4688, #4789 and #6096 are open and are not named in the README. If #4688 is merged first, §2.4
  should mention it: for polynomials it gives the count of zeros by the change of the argument.

## Task B8: §§4.5, 4.6 and 5.5 of this roadmap

- The local zero theorem alone is too small for a roadmap. NewtonAndQuasiNewtonMethods has
  Newton–Kantorovich, and Tau Ceti has `ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`,
  with the condition `2Cc ≤ 1` and the error `2C‖f b‖`, without the first Newton step.
- AsymptoticExpansions Layer 2 (DLMF §2.2) is about real roots and expansions in powers. An amendment
  there was considered. The displacement across the line is the quantitative form of §4.2 here, and
  the application needs §5.4, so it was placed here.
- The function `w` and its expansion are owned by SpecialFunctionsEiLiErfIncompleteGamma. The zeros of
  `1 + i√π z w(z) + d²` are not treated there.
- §5.5 (first target) is `exists_zero_plasmaDispersion` of lean-plasma with `Z = i√π w`.

## What goes beyond lean-plasma

- §4.3 needs only a derivative within the closed half-plane at each point. lean-plasma assumes strict
  differentiability in `HalfPlaneRootCount`. The gain comes from half-discs and Rouché's theorem in
  §4.2 instead of local uniqueness of the zeros.
- §§5.2 (first target) and 5.3 allow degenerate critical points and need only a Dini condition on
  `F'`. lean-plasma assumes four integrable derivatives and simple zeros of `F'`.
- For the present files of lean-plasma §1.4 is sufficient.

## Arguments that are the draft's own and need an independent check

- §1.2: the uniform estimate on the line, and the limit at infinity for `Lᵖ` densities. Garnett
  proves the circle case for the boundary function only.
- §1.3: vanishing of the boundary terms along a sequence; the Hölder bound with a constant that
  depends on `α` only, for weighted integrable densities.
- §3.3: only a limit of `f(z)/(z − x)^m` is assumed, no regularity at the point.
- §4.2: Rouché's theorem on half-discs under differentiability at one point `(t₀, x)`.
- §4.4: the index difference for a half-disc, with a crossing of any order.
- §§4.5, 4.6: elementary; the sources (Nicholson) give the formula without a bound.
- §5.3: the conclusion that the top value of `P` among the critical points with a change of sign is
  attained only at minima. The sources assume nondegenerate critical points or two humps.

## Sources and locators

All read in the local copies, except as stated.

- Nicholson 1983, §6.9, pp. 97–105; (6.119) p. 97, (6.125)–(6.131) pp. 100–103, (6.132) p. 103,
  exercise and discussion p. 104. The text of the scan is poor, so equation numbers were read against
  the running text. Nicholson says that (6.132) is necessary and sufficient, after a discussion of
  two humps.
- Nicholson, §6.5: (6.42)–(6.43) and (6.49) p. 81, (6.51) p. 82, (6.53) p. 83.
- Stix 1992, §8-11, pp. 193–196, (65) p. 195.
- Mouhot–Villani, arXiv v5: Proposition 2.1 (c) and Remark 2.2 p. 16, (2.11) p. 17. The remark on
  sharpness there refers to unpublished work of Lin and Zeng.
- Garnett, Ch. III, Theorem 1.3 p. 101, remark p. 102, Corollary 1.4 p. 103.
- King, Volume 1: §3.4.1 p. 98 (statement for the line, attributed to Wood and Titchmarsh, without
  proof), §3.7 pp. 111–112, §6.16 pp. 316–317.
- Ablowitz–Fokas: Theorem 4.4.1 p. 259, Lemma 7.2.1 p. 518, (7.2.10) p. 520. Their proof of the
  lemma for Hölder densities is a sketch.
- Conway I: V.3.4 p. 123, V.3.8 pp. 125–126.
- O. Penrose, Phys. Fluids 3 (1960) 258, and C. S. Gardner, Phys. Fluids 6 (1963) 839, are not
  available locally and are not cited. Nyquist 1932 likewise.

## Numerical checks

Done with mpmath and by summing phase increments of the boundary curve on `x = tan(π(s − 1/2))`.

- §1.1: Cauchy integral of `1/(1 + t²)` by quadrature at `0.5 + 0.01 i`, and the boundary value.
- §1.3: difference quotients of the tent function. §1.4: both sides for the Gaussian.
- §2: indices of the rational examples; the increment for `z³ − i`.
- §3.1: the curve that touches the ray has index `0`.
- §5: the two-humped profile (`P(0)`, `P` at the maxima, the solution at `κ = 0.1`, indices at
  `0.05`, `0.1`, `0.119`, `0.121`, `0.2`); the profile with three humps (critical points, `P`, indices
  at eight levels); `v⁴ e^{−v²}` (`P(0)`, indices at `0.5`, `0.88`, `0.89`, `1`); marginals of a shell.

- §5.5: the root for `d` = 0.3, 0.2, 0.15, 0.1, 0.07 with 60 digits, both ratios, and the formula of
  §4.5.

## Open points

- Title, `topic = "math.CV"` and `core = true` are proposals.
- Layer 1 could be moved to HilbertTransformOnTheLine as an amendment if a reviewer prefers it.
- lean-plasma must be pushed before the roadmap is submitted, because the README cites it.
- No `body.md` yet.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
title in the README and the Lean names are mathematical: `HasDiniDeriv`, `cauchyDeriv`,
`finitePartIntegral`. §1.3 has a local target, and §§3.2 and 4.3 have general integration bounds and
real parameters.

The directory and the namespace were renamed from `HalfPlaneZeroCountingAndPenroseCriterion`.
