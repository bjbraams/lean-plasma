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
  (`Geometry/Symplectic/Hamiltonian/CentralForce`). For later work
  see the last section.

## Locators read in the text

- Davidson §4.3, pp. 74–77, equations (90)–(93) on p. 76.
- Gorenflo–Kilbas–Mainardi–Rogosin §7.4, p. 187.
- Arnold–Gusein-Zade–Varchenko, Chapter 7, p. 217.
- Landau–Lifshitz, *Mechanics*, third edition, §12, pp. 27–29: the text runs from the foot of p. 27
  to the top of p. 29, with (12.1) on p. 28 and the symmetric case on p. 29. Read in
  `~/Drive/Books/` (Butterworth–Heinemann printing).
- The formula of §5.2 for `d = 3` is known as Eddington's. No copy of a source was at hand, so it is
  not cited.

## Numerical checks

All passed: the first correction in §3.1; `J′ = T` and the parameter derivative; the width from the
period; the isochronous example; the constant of §3.2 on both sides for three values of `ε`; the
pendulum; the constants of §3.3 for `p = 1, 2, 3, 4`; the density formula for `d = 1, 2, 3, 5`; the
sign condition of the sinusoidal example; the coefficient `√(m/κ)` for a cubic well.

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

## Revision after the review, 28 December 2026

Compiled at Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`: no errors, 22 `sorry`, three
proved interface lemmas. `check_sections.py --strict` reports nothing.

### Review items

- *`levelIntegral` in two roadmaps*: accepted. Here it is `sublevelPowerIntegral`; the transport
  draft keeps `levelIntegral`, which there is an integral over a level set.
- *Opening claim*: accepted. The Summary has the class `C¹` and nonzero derivatives at the two
  points.
- *Extended period*: accepted. `eWellPeriod` in `ℝ≥0∞` is defined at every energy, and is
  `√(2π) J_(1/2)`. `wellPeriod = toReal eWellPeriod` holds at every energy, and
  `ofReal wellPeriod = eWellPeriod` where the latter is finite. These three are proved in
  `Suggested.lean`. Finiteness at regular energies is `eWellPeriod_ne_top` (§2.2), at almost every
  energy `ae_eWellPeriod_ne_top` (§4.1).
- *Layer 4*: §4.1 has the formula in `[0, ∞]` and the one for the real period. The old real
  statements of §§4.1–4.3 were true: the energies with a junk value are a null set, and the infinite
  values occur at the same energies when the widths agree. They are replaced by equivalences of
  three statements (real almost everywhere, extended everywhere, widths), which say more. §4.4 now
  gives `eWellPeriod = ofReal (T s)`; Fatou's lemma is applied to the extended period first, as
  lower semicontinuity, a target of §1.1.
- *§3.3*: accepted. The route by scaling had a moving singularity. The new route uses `s = V(y)/ε`,
  with the majorant of the review. The bottom case has its hypothesis written out.
- *§2.4, reuse*: accepted. The route translates the well to positive radii and uses the two theorems
  of `CentralForce/Oscillation`. New target `wellPeriod_eq_radialPeriod`. What remains here is that
  the period is the least one, uniqueness and time averages.
- *Fractional integrals*: §1.1 is for measures and values in `[0, ∞]`, so it is not a special case
  of §1.2 there; it is proved directly and no longer lists that section as a need. §5.2 rests on
  §§1.2, 2.1 and 3.1 there.
- *§5.1*: uses `MeasureTheory.integral_fun_norm_addHaar`.
- *§5.2*: continuous and integrable inverses are distinguished. The review's affine density is a
  Check. The density in the sinusoidal Check is not affine: the total density `n(φ)` is, and the
  density of the constant distribution outside the well, with square roots, is subtracted from it.
  The Check now has all formulas (from lean-plasma, `SinusoidalWell`).
- *§3.1*: the limit is one-sided, and the value of the analytic function at the bottom is compared
  with the value `0` of the integral there.

### Own findings

- The last Check of §1.1 referred to a measure without an atom at `0`, for which it was false. It is
  now for `U = 0`.
- §3.3 listed §3.2 as a need and §3.2 listed EllipticIntegrals §3.1; neither is used by a target.
- The README named two roadmaps that are not on main (Bertrand, periodic orbits). They are removed.
- `*Needs:*` now precedes the Checks. The closing catalogue of `#check`s is removed.

### Numbers recomputed

The affine and sinusoidal densities at two values of `φ`, `G(ψ)` and the threshold; §5.1 for
`G = cos`, `d = 1, 2, 3`; the constants of §3.3 for `p = 3, 4`, and the convergence in `ε` for
`V = 3y⁴`; period, derivative of the action, width and first correction for the quartic well. The
other numbers were not recomputed in this revision.

### For the PR description

- Pull request 3402 (Bertrand and Kepler) has the near-circular limit of the apsidal angle, that is
  `T_f/T` for one weight `f`. Pull request 3339 has the separatrix of the Euler top, 3907 periodic
  orbits of flows, 3530 regular Sturm–Liouville problems. No statement is shared except the first.
- No later Tau Ceti result on wells, sublevel power integrals or isochronous potentials was found by
  keyword at `5b28ce2a597` (28 December 2026). `CentralForce` is the only neighbour.

### Not checked

- Open Mathlib pull requests were searched by keyword on 28 December 2026 (fractional integral,
  Riemann–Liouville, Abel integral equation, potential well, period): none overlaps.
- The arguments for §3.2 (class `C³`) and for the precise
  condition in §4.4 were reread but have no source.

## Pre-review and submission, 29 December 2026

Main is at `35371276c7f`, with Tau Ceti `9843f4f` (Lean and Mathlib unchanged). An independent
reviewer found no false Lean statement and no wrong number. All findings were applied:
- conclusions that the Lean theorems do not have are now bullets of their own (§§2.2, 2.3, 2.4, 3.1,
  5.1, 5.2); `exists_analyticAt_wellPeriod` has the value at the bottom as a conjunct;
- §2.3, area: for energies of the well only (`x²/(1+x²)` at `E = 2` is a Check);
- routes completed: the first correction (§3.1), the cut at `δ` in §3.2, analytic dependence (§2.2);
- suppliers: `ContDiffOn.parametric_integral`, `OpenPartialHomeomorph.analyticAt_symm`,
  `AnalyticAt.intervalIntegral_comp`, and the module `CentralForce/TurningPoint`;
- `#check` lines follow the theorem they serve.
