# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026.

## Where task B3 belongs

- Task B3 of `Topics.md`, Appendix A.2, has two halves. The first, the composition of half-integrals
  and the inversion, is owned by FractionalIntegralsAndAbelIntegralEquations (pull request 5884,
  merged 15 December 2026), §§1.2, 2.1 and 3.1. No amendment is needed for it.
- AbelianAndTauberianTheoremsForLaplaceIntegrals (pull request 5881, merged the same day) concerns
  Laplace integrals at `0` and `∞` and is not related to B3 beyond the name of Abel.
- The second half, moving endpoints, separatrix and inversion for wells, had no owner. It is about
  potentials and periods and not about an integral transform, so it is a separate roadmap.

## Beyond the plasma application

- §1.2: any order and any measure space. lean-plasma has order `3/2` with the weight `1/u`.
- §2.2: class `C^n` of the period for class `C^(n+1)` of the potential, and weights.
- §3.1: analyticity at the bottom. §3.2: the constant term, on both sides. §3.3: other powers.
- Layer 4: the inverse problem, isochronous wells, existence. Layer 5: every dimension.

## Ownership check (upstream/main `974480aa8`)

- Exact-phrase search of the README files on main: "separatrix", "isochronous", "tautochrone" and
  "potential well" occur nowhere; "Abel inversion" only in the roadmap on fractional integrals.
- Neighbours read: EllipticIntegrals §§3.1 and 7.7, SymplecticGeometry/IntegrableSystems §§2.5 and
  4.2, TurningPointsAndUniformAiryExpansions §7.1, AsymptoticExpansions §5.8.
- Open pull requests: 3402 (Bertrand) has the near-circular limit of the apsidal angle, 3907
  periodic orbits, 3339 the separatrix of the Euler top. None has the general statements.
- Tau Ceti at the pin `f98bd9c` proves convergence, positivity and periodicity for radial motion
  (`Geometry/Symplectic/Hamiltonian/CentralForce`). The search of later Tau Ceti work was stopped
  because it was slow. Repeat it before submission.

## Locators read in the text

- Davidson §4.3, pp. 74–77, equations (90)–(93) on p. 76.
- Gorenflo–Kilbas–Mainardi–Rogosin §7.4, p. 187.
- Arnold–Gusein-Zade–Varchenko, Chapter 7, p. 217.
- The inversion of the period is in Landau–Lifshitz, *Mechanics*, and the formula of §5.2 for `d = 3`
  is known as Eddington's. No copy was at hand, so neither is cited. Add them with page numbers.

## Numerical checks

All passed: the first correction in §3.1; `J′ = T` and the parameter derivative; the width from the
period; the isochronous example; the constant of §3.2 on both sides for three values of `ε`; the
pendulum; the constants of §3.3 for `p = 1, 2, 3, 4`; the density formula for `d = 1, 2, 3, 5`; the sign
condition of the sinusoidal example; the coefficient `√(m/κ)` for a cubic well.

## Points to decide or verify

- The arguments for §2.2, §3.2 (constant term for class `C³`) and §4.4 (precise condition) are own
  arguments. They deserve an independent reading.
- The title and directory name are a proposal.
- `core = true` follows FractionalIntegralsAndAbelIntegralEquations and EllipticIntegrals.
- Prior formalization: lean-plasma must be pushed before submission.
- No `body.md` (pull request description) and no independent pre-review yet.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. The
mass was removed: the equation is `x″ = −U′(x)`. The hypotheses in Layer 4 are weaker, and §4.4 has
equality for every `s`. Layer 5 is about integrals over balls of functions of `|v|²`.
