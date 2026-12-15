# Development plan

This document records the state of the formalization and the order of further work. It
changes as the work proceeds. The targets, their identifiers such as **GYRO.2** and the
section numbers marked § are those of the survey in [Topics.md](Topics.md). Entries B1 to
B12 are the mathematical developments in its
[Appendix A](Topics.md#appendix-a-libraries-and-mathematical-developments).

## 1. Status

*As of 15 December 2026.*

| Targets | Number | State |
|---|---|---|
| Difficulty 1 | 152 | Formalized |
| Difficulty 2 | 160 | Formalized, except the convention SCALE.2, which has nothing to prove |
| Difficulty 3, without **P** | 35 | LAND.3 and ENERGY.2 formalized, 33 open (Section 3) |
| Separate projects **P** | 14 | Open (Section 5) |

Some formalized targets are covered in part or under restrictions, listed in Section 2. The code
consists of 203 modules in `Plasma/` and 32 in `ForMathlib/`. The full build gives no errors
or warnings. There is no `sorry`, and no declaration uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

The joint import with all of Physlib and PhyslibAlpha has not been tested. No contribution
has been submitted upstream.

Two longer examples were planned as tests of several parts together.

- **Pinch.** Done. The Bennett column of PINCH.2 has its force balance, current and fusion
  power computed (PROFILE.6).
- **Resonance.** Open in part. A resonant source without a periodic response is formalized
  (MDE.2), with the source prescribed. It remains to compute the source of the parallel
  current from an angular perturbation of a toroidal field by PS.1.

## 2. Gaps in formalized targets

### 2.1. Partial coverage

| Target | What remains |
|---|---|
| LIN.1, LIN.2 | Extension from continuously differentiable functions to the full $L^2$ space |
| VAR.2, VAR.3 | Extension beyond finite dimension |
| DK.3 | Connection with the drift-kinetic equation, which is DK.2 |
| CGL.2, CGL.3 | Derivation of the linearized equations from the nonlinear model |
| SHIFT.2 | Derivation of the self-inductance of a thin ring |
| ENERGY.5 | Application of the abstract result to the ideal MHD operator |
| KINK.1 | Derivation of the reduced-MHD energy |
| SUYDAM.1 | Derivation of Newcomb's energy formula, and the case of equality |
| BALLOON.2 | Stability boundary, and the derivation of the equation, which is BALLOON.1 |
| TEAR.3 | Cylindrical geometry |
| TEAR.6 | Derivation of the bootstrap deficit, using BOOT.2 |
| ANGLES.1, ANGLES.3, ANGLES.4 | Smooth dependence on the surface label |
| BOOT.2 | Kinetic solution in place of the fluid closure, which needs BOOT.1 |
| HM.2 | Comparison of the dispersion relation with DW.2 |
| HM.5 | Comparison of solutions |
| MICRO.3 | Coupling to the gyrokinetic equation of GK.3 |
| BURN.4 | Nonlinear behavior |
| HEAT.4 | Pitch-angle scattering, using LIN.3 |
| BOHM.4 | Sufficiency of the criterion for warm fluid ions |

### 2.2. Restrictions

These results cover their targets under assumptions that could be weakened.

- **Moments and conservation laws (§§4, 5).** The distribution function vanishes above a
  fixed speed. An extension to decaying distributions would include Maxwellians.
- **Phase mixing (§13).** One space dimension.
- **Group velocity (§15).** The branch $\omega(\mathbf k)$ is assumed differentiable.
- **Weibel instability (§15).** The criterion covers purely growing waves. Growing waves
  that also oscillate are not excluded.
- **Bernstein modes (§15).** The dispersion function is derived, but the existence of its
  zeros between the harmonics is not proved.
- **Two streams (§14).** The threshold is computed for Lorentzian beams and does not use the
  general criterion PEN.2.
- **Rosenbluth potentials (§18).** The distribution functions are Schwartz functions.
- **Drifts (DRIFT.3).** The direction of the field is constant in time.
- **Gyrokinetic free energy (GK.3).** Electrostatic, in a periodic slab with constant field.
- **Helicity and relaxation (HEL.1 to HEL.4, RELAX.1) and MHD energy (ENERGY.2).** The
  domain is a box.
- **Small divisors (MDE.5).** The solution loses $\tau+3$ derivatives.
- **Shafranov shift and banana orbits (SHIFT.1, BANANA.2, BANANA.3).** Leading order in the
  inverse aspect ratio.
- **Omnigenity (OMNI.1, OMNI.5).** In OMNI.1 $\partial B/\partial\zeta\ne0$ at the turning
  points. OMNI.5 takes $I=0$.
- **Stochastic transport (CHAOS.2).** The diffusion coefficient of the field lines is given.
- **Quasilinear diffusion (QL.1).** A bounded velocity interval with zero flux at its ends.

## 3. Open targets of difficulty 3

Targets in the second column have the prerequisites they list among the targets, in full
or in part. Those in the third column wait for the targets in parentheses. Entries B name
the mathematics that is still needed.

| Area | Can start now | Later |
|---|---|---|
| Landau damping (§§12, 13) | ZFUN.5, LANDAU.5 | LANDAU.2 (ZFUN.5), LANDAU.3 (LANDAU.2), LANDAU.4 (LANDAU.2, LANDAU.3, B8) |
| Stability of Vlasov equilibria (§14) | PEN.1 (B7), EC.3 (B12) | PEN.2 (PEN.1) |
| Waves (§§11, 15) | MHDW.4, HOT.1 | |
| Collisional transport (§§18, 19) | LIN.4 (B12), BASIS.2 | TRANS.3 (BASIS.2) |
| Guiding centers and adiabatic invariants (§§20 to 22) | DK.2, GC.5, ADIAB.1, ADIAB.2 (B11) | |
| MHD (§§23, 26 to 28) | RMHD.4, BALLOON.1, TEAR.4 | CGL.4 (HOT.1) |
| Field lines and orbits (§§30, 31) | MDE.6 (B9), MDE.7, BANANA.4 | |
| Stellarators (§32) | QS.4, OMNI.3, OMNI.4 | |
| Neoclassical transport (§33) | TRAP.2, NEO.3, NEO.4, AMB.4 | BOOT.1 (NEO.3) |
| Microinstabilities (§35) | | MICRO.2 (BANANA.4) |

## 4. Order of work

1. **Prepare the first contributions** of Section 6. They are formalized, and an early review
   shows what the maintainers expect before more material is brought into final form.
2. **Connect existing results.** Begin with ENERGY.5, which joins the abstract energy
   principle to the symmetric force operator of ENERGY.2, then KINK.1 and SUYDAM.1. HM.2 is
   a short comparison. The extension of the moment equations to decaying distributions
   removes the main restriction in Part I.
3. **Landau damping.** ZFUN.5, then LANDAU.2 to LANDAU.4.
4. **Neoclassical transport.** NEO.3, then BOOT.1, which also serves BOOT.2 and TEAR.6.
   LIN.3 and TRAP.1 are available.
5. **Hot plasma waves.** HOT.1, then CGL.4.
6. **Independent results.** BANANA.4 followed by MICRO.2, TRAP.2, MDE.6, OMNI.3 and TEAR.4.
7. **Harder analysis.** PEN.1 and PEN.2, GC.5, ADIAB.1 and ADIAB.2, LIN.4 and EC.3.

The other open targets can be taken up when they are needed.

## 5. Separate projects

The targets tagged **P** need a plan of their own before work starts. They are CMA.4,
WAVE.5, LAND.5, RUN.4, MIRROR.1, GK.4, RELAX.2, ENERGY.6, MERCIER.1, SP.3, CHAOS.3, AXIS.1,
HEAT.6 and SOL.5.

## 6. First contributions

Begin with three small contributions. Each is recognizable textbook physics and fills a
place that a keyword search found empty in Physlib. All three are formalized here and
have to be brought into the form described in Section 8.

1. **Charged-particle motion.** ORBIT.1, ORBIT.2 and GYRO.1 to GYRO.5, with CONV.1 and
   CONV.2. The modules are in `Plasma/Species/` and `Plasma/ParticleMotion/`. This settles
   the species structure, the signed gyrofrequency and the use of Physlib's `Time`, `Space`,
   `ElectricField` and `MagneticField`.
2. **The Maxwellian.** MOM.1, MOM.2 and MAXW.1 to MAXW.4, with CONV.3. The modules are in
   `Plasma/VelocityDistribution/`. `Gaussian.lean` imports
   `TauCeti.Probability.Distributions.Gaussian.Moments`, which has to be replaced.
3. **Poynting's identity.** CALC.1 and BAL.2. The modules are
   `Plasma/ElectromagneticField/Energy.lean` and its prerequisites in
   `Plasma/VectorCalculus/`. Physlib
   [pull request 2237](https://github.com/leanprover-community/physlib/pull/2237), open on
   15 December 2026, proposes Poynting's theorem and the conservation of magnetic
   helicity. Await its outcome and offer only what it lacks.

Before preparing the first one, ask the Physlib maintainers where plasma physics should
live, and whether particle motion in a field belongs with electromagnetism or classical
mechanics. Submit one of the three and learn from its review before preparing the others
in final form.

### Collisions

The collision results of §§16 and 17 come after the Maxwellian, because they are stated with
it. [Ilin's library](Topics.md#ref-ilin) covers the same ground in part. Both have the Landau
operator, nonnegative entropy production and the step from zero entropy production to a
Maxwellian. This project adds several species. Ilin's library adds the dependence on position,
the fields on a torus and the convergence of the collision integrals for rapidly decaying
distribution functions, which RIGID.2 and RIGID.3 assume here. A single set of definitions in
PhyslibAlpha would serve both.

### Related libraries

The [Lean formalizations](Topics.md#lean-formalizations) in the bibliography are independent
of this project, and no module here depends on them. Where they overlap with this project,
their authors' versions would be equally welcome in Physlib or PhyslibAlpha in place of the
corresponding parts here. The main points of contact are these.

| Library | Subject | Related targets |
|---|---|---|
| Bedrossian | Nonlinear Landau damping, the Volterra equation of the density, Fourier analysis on $\mathbb T^d\times\mathbb R^n$ | MIX.1 to MIX.3, LANDAU.5 |
| Bekheet | Ideal and resistive MHD, Grad–Shafranov equilibria, electromagnetic waves, incompressible flow | IDEAL.1, GS.1 to GS.4 |
| Ilin | Landau operator, steady states of the Vlasov–Maxwell–Landau system | INV.2, RIGID.1 to RIGID.3 |

## 7. Standards of evidence

For each target record the identifier, source equation or theorem with checked page,
source convention, Lean statement, imported prerequisites and proof status. Distinguish a
definition, a conditional derivation, a verified instance of its assumptions and an
analytic justification of them. Keep unproved prerequisites visible as hypotheses.

Test each statement at a singular case, a nondegenerate example and one independent
limit, and check its units. For exact solutions verify all equations and boundary
conditions of the claimed model. Check transitive axioms before calling a result complete.

Begin with the synthesis or textbook that gives the clearest derivation under the intended
assumptions. Cite that account for the proof and the original work for the result. When
signs, units or hypotheses differ, record the change of convention.

## 8. Placement and submission

Physics is developed in `Plasma/` and general mathematics in `ForMathlib/`, which does not
import physics. A candidate for Mathlib needs a dependency path through Mathlib alone.

TauCeti may be imported freely during development. When PhyslibAlpha already has a copy of
a TauCeti module, physics code imports that copy, because Lean refuses to load both
versions when they declare the same names. Physlib does not depend on TauCeti, so before
submission each remaining TauCeti import is replaced by Mathlib or by a credited copy
placed in PhyslibAlpha. Check how long the chain of prerequisites is before building a
physics result on a TauCeti module. `AGENTS.md` gives the detailed rules.

Offer one coherent contribution at a time, organized around a physical object, with
names that a physicist recognizes. The short identifiers of the survey are for planning
and should not appear in Lean names or docstrings.
