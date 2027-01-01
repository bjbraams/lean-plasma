# Notes on the draft

Working notes, not part of the submission. Draft of 1 January 2027.

## Decision: a new roadmap

- "Vlasov" occurs on main of the roadmap repository only in OptimalTransport, in a pointer to
  Miller's formalization. "Propagation of chaos" is in CoulombAndRieszGases for equilibrium measures
  only, and that roadmap leaves mean-field dynamics out of scope.
- Open pull requests found with the word "Vlasov": #10056 (our Volterra equations, a consumer) and
  #237 (incompressible flows). Neither owns a target.
- Tau Ceti at `cfcbe3fbcc2` has no Vlasov equation, no mean-field flow and no Dobrushin estimate for
  the Wasserstein distance. "Dobrushin" there is the coefficient of a Markov kernel.
- Left out on purpose: Landau damping (Bedrossian has formalized it), periodic domains,
  Vlasov–Maxwell, collisions.

## Before filing

- Write to Joseph Miller. CONTRIBUTING asks to coordinate first with the authors of existing work,
  and Layer 1 and §2.1 overlap with his repository (commit `16d4353`, Apache 2.0). A short message to
  Jacob Bedrossian would be a courtesy.

## Locators

- Read: Golse, arXiv:1301.5494v1, Theorems 1.3.1, 1.3.2, 1.4.3, 1.4.4, 1.4.5, 1.6.2, 1.6.3 and
  Proposition 1.3.3, with (HK1) and (HK2). Loeper, Theorem 1.1 and Proposition 3.1. Rein–Rendall,
  Lemma 4.2, Theorem 4.5 and the proof of Theorem 6.1 (arXiv version, no page numbers used).
  Lazarovici–Pickl, Theorems 3.1, 4.2 and 4.4.
- Statements read, proofs not checked: Holding–Miot, arXiv:1703.03046v1, Theorem 1.1, Remark 1.7 and
  (2.6). Crippa–Inversi–Saffirio–Stefani, arXiv:2306.00523v1, Theorem 1.6. Lazarovici,
  arXiv:1502.07047v3, Propositions 3.2 and 4.6.
- Not read: Dobrushin 1979, Pfaffelmoser 1992, Schaeffer 1991, Lions–Perthame 1991, Glassey 1996,
  Horst 1993 (the last two with bibliographic data from Crossref). They are cited
  without a locator, for what Rein–Rendall, Golse and Lazarovici–Pickl say about them. Volume and
  page numbers were taken from the bibliographies of these papers and should be checked.
- Rein–Rendall appeared in Arch. Rational Mech. Anal.; the volume was not verified, so the README
  cites the arXiv version.

## Own arguments, to be checked by a reviewer

- §1.1 without antisymmetry, with two constants and for a Lipschitz kernel. Golse assumes `C¹` and
  antisymmetric; his proof does not use the latter.
- §1.5 with a first moment only. The qualitative limit follows from Varadarajan's theorem.
- §3.3: the stability estimate in `W₁`, in the form given by Osgood's lemma. Published forms are
  Theorem 1.6 of Crippa–Inversi–Saffirio–Stefani and Theorem 1.1 of Holding–Miot, whose Remark 1.7 is
  stronger for bounded densities. The argument is the one known from bounded vorticity. The step from weak solutions to the flow by mollification
  on short time steps is written out here because the field is unbounded in `v`.
- §4.3: the exponent `33/17`. Rein–Rendall have other exponents in their setting, so it was derived
  again for the whole space: the terms `4α/3`, `β` and `4/3 − α − β` are equal for `α = 4/11` and
  `β = 16/33`, and `1/(1 − 16/33) = 33/17`. From memory this is the exponent of Schaeffer 1991,
  which should be confirmed in the paper.
- §5.2 and §5.3: a bootstrap in the supremum norm. Lazarovici–Pickl have the stronger result with a
  cut-off that is a power of `N`, for random initial data.

## Numerical checks

- The softening error `∫₀^∞ (1 − u³(1 + u²)^{−3/2}) du = 2`, and the largest absolute value of the
  negative eigenvalue, `0.2024/(4πε³)`, which is below `1/(4πε³)`.
- The field energy of the unit ball, `8π/15`, from the field and from the potential.
- The solution of `D′ = AD(1 − log D)` against the closed form.

## Independent review

An independent AI review of the draft was made on 1 January 2027. Corrected after it:

- `vlasovFlow_galilean` was false without the hypotheses that `F` is Lipschitz and that the first
  moment is finite, because of the value zero of an integral that does not exist.
- The balance laws of §2.2 are now on an interval of times, so that they cover §3.4.
- The joint `C¹` regularity of a flow is a target of its own in §2.2.
- Missing suppliers in §§1.5, 3.2, 3.3, 3.4 and 3.5; zero mass and negative times in §3.4; the
  constant in §5.3 for `γ = 0`; and the description of Miller's theorem on weak solutions.

It confirmed the three-region argument of §4.2 and the exponents of §4.3.

## Second review

A second AI review was made on 1 January 2027, with these changes:

- §§3.1 and 3.2 are for densities of either sign (`densityField`), since the routes of §§3.2 and 3.4
  apply the bounds to differences. The bound of `D𝓔[ρ]` has a free radius `r`.
- Liouville's formula, the regularity of flows and the mollification lemmas are taken from Tau Ceti;
  FlowMatching §1.2 is no longer a supplier.
- Conclusions that were missing from the Lean theorems were added there or moved to bullets without a
  Lean name. `HasDensityBoundOn` was written out.
- Sources for §§3.3, 5.2 and 5.3.

Open: the locator of §4.3 in Schaeffer 1991, and the message to Joseph Miller.
