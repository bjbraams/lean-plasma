# State of the project

This document describes the state of the formalization and the order of further work. The
targets, their identifiers such as **GYRO.2** and the section numbers marked § are those of
the survey in [Topics.md](Topics.md). Entries B1 to B12 are the mathematical developments in
its [Appendix A](Topics.md#appendix-a-libraries-and-mathematical-developments).

## 1. Status

*As of 31 December 2026.*

- **Difficulty 1.** 157 targets. Formalized.
- **Difficulty 2.** 162 targets. Formalized, counting the convention SCALE.2, which has nothing
  to prove.
- **Difficulty 3**, without **P**. 35 targets. 28 formalized, 7 in part (Section 3).
- **Separate projects**, tagged **P**. 15 targets. Open (Section 5).

Formalized targets can have partial coverage or restrictions, listed in Section 2. The code
consists of 360 modules in `Alpha/`, of which 56 are in `Alpha/Mathematics/`. Section 8
describes their organization. The full build gives no errors or warnings. There is no `sorry`,
and no declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Of these, 28 modules have a counterpart in PhyslibAlpha. Section 6 lists the contributions.

Two longer examples connect several parts of the project.

- **Pinch.** The Bennett column of PINCH.2 has its force balance, current and fusion power
  computed (PROFILE.6).
- **Resonance.** The parallel current driven by one harmonic of the field strength follows
  from the static equilibrium in Boozer coordinates. It diverges towards the resonant surface,
  where no periodic solution exists. This extends PS.1 and MDE.2.

## 2. Gaps in formalized targets

### 2.1. Partial coverage

The list gives for each target what remains to be done.

- **LIN.1, LIN.2.** Extension from weakly differentiable functions to the closure of the form.
- **VAR.2, VAR.3.** Extension beyond finite dimension.
- **SHIFT.2.** Corrections of relative order $a/R$ to the inductance of a thin ring.
- **ENERGY.5.** Existence of solutions of the linearized ideal MHD equation, which is assumed.
- **KINK.1.** Derivation of the vacuum energy and of the absence of a surface current.
- **SUYDAM.1.** A neighborhood of the magnetic axis, and a smooth displacement in three
  dimensions.
- **BALLOON.2.** Exact stability boundary and second region of stability.
- **TEAR.3.** Smooth current profiles with a gradient at the resonant surface in a cylinder.
- **TEAR.6.** Response of trapped particles to the island, and the polarization current.
- **ANGLES.4.** Smooth dependence of Hamada angles on the surface label, for which MDE.7 gives
  conditions.
- **BOOT.2.** Formal connection with the kinetic solution of BOOT.1.
- **HM.5.** Existence of the solutions, and the uniform bound for the divergence of the velocity.
- **BURN.4.** Nonlinear behavior.
- **HEAT.4.** Existence of the distribution function with pitch-angle scattering.

### 2.2. Restrictions

These results cover their targets under assumptions that could be weakened.

- **Phase mixing (§13).** Free streaming, without the self-consistent field.
- **Penrose criterion (PEN.1, PEN.2).** The derivative of the profile has finitely many zeros,
  all simple. The count is proved by continuity in $k^2$ and not by a contour integral.
- **Group velocity (§15).** The branch $\omega(\mathbf k)$ is assumed differentiable.
- **Mirror threshold (CGL.4).** One ion species and cold electrons without mass.
- **Two streams (§14).** The threshold is computed for Lorentzian beams and does not use the
  general criterion PEN.2.
- **Alfvén corrections (MHDW.4).** Cold ions and isothermal fluid electrons, without magnetic
  compression or Landau damping.
- **Rosenbluth potentials (§18).** The distribution functions are Schwartz functions.
- **Transport coefficients (TRANS.3).** Thirteen-moment electrons and infinitely heavy ions,
  without viscosity. The truncation is too low for accurate heat conduction.
- **Covariant equation (RELKIN.4).** Three space dimensions and fields from a differentiable
  potential. From the frame to the worldline, the proper-time clock with $dt/d\tau=\gamma$ is
  assumed to exist.
- **Drifts (DRIFT.3).** The direction of the field is constant in time.
- **Magnetic moment (ADIAB.1).** Static field without an electric field, to first order in
  $\rho/L$.
- **Bounce action (ADIAB.2).** The well has a regular coordinate in which the potential is
  quadratic. This is verified for quadratic wells only.
- **Gyrokinetic free energy (GK.3, MICRO.3).** Electrostatic, in a periodic slab with constant
  field and constant logarithmic gradients.
- **Reduced MHD (RMHD.4).** The equations are compared in the ordering, but not their solutions.
- **Resistive layer (TEAR.4).** The approximations of constant flux and of a thin layer are part
  of the model.
- **Helicity and relaxation (HEL.1 to HEL.4, RELAX.1) and MHD energy (ENERGY.2).** The
  domain is a box.
- **Small divisors (MDE.5).** The solution loses $\tau+3$ derivatives.
- **Dependence on the surface label (MDE.7).** The slope is the label, and the data are Fourier
  series with rapidly decreasing coefficients.
- **Shafranov shift and banana orbits (SHIFT.1, BANANA.2, BANANA.3).** Leading order in the
  inverse aspect ratio.
- **Quasisymmetry (QS.4).** The converse of the triple-product condition needs irrational
  $\iota$, nondegenerate extrema along the field lines and one contour that meets all of them.
- **Omnigenity (OMNI.1, OMNI.4, OMNI.5).** In OMNI.1 $\partial B/\partial\zeta\ne0$ at the
  turning points. In OMNI.4 $\iota$ is irrational, and the closed contour of nondegenerate
  maxima with a single well between them is assumed. OMNI.5 takes $I=0$.
- **Neoclassical transport (NEO.3, NEO.4, BOOT.1).** Lorentz collisions start from the averaged
  equation in the banana regime and from a formal expansion in the collisional regime. The
  plateau is derived with a Krook operator. BOOT.1 has one light species.
- **Ripple transport (AMB.4).** Existence of the solution with precession is not shown.
- **Stochastic transport (CHAOS.2).** The diffusion coefficient of the field lines is given.
- **Quasilinear diffusion (QL.1).** A bounded velocity interval with zero flux at its ends.

## 3. Targets of difficulty 3 that are covered in part

- **LANDAU.5.**
  - *Available:* Existence and uniqueness for general equilibria. For a Maxwellian, decay at every
    wavenumber and the expansion in residues.
  - *Remaining:* Simplicity of all zeros, identification of the least damped ones, and initial data
    for which the free-particle field decays exponentially.
- **EC.3.**
  - *Available:* Control in a weighted $L^2$ norm for uniform equilibria without particles above a
    fixed speed.
  - *Remaining:* Maxwellians, equilibria in an external potential, existence of solutions.
- **HOT.1.**
  - *Available:* Electrostatic response and the $E_y$ component, for growing waves.
  - *Remaining:* The complete dielectric tensor and its continuation to damped waves.
- **LIN.4.**
  - *Available:* The closed form and its self-adjoint, nonnegative operator.
  - *Remaining:* Agreement with the Landau differential operator, and the complete kernel.
- **GC.5.**
  - *Available:* Straight field lines with a transverse gradient, over the drift time
    $L^2/(\rho V)$.
  - *Remaining:* Curvature, parallel gradients and electric fields.
- **DK.2.**
  - *Available:* Gyrophase average, truncation, Jacobian, sources and collisions.
  - *Remaining:* Derivation of the conservation law in guiding-center variables and of the size of
    its remainders, for which DK.3 waits also.
- **BALLOON.1.**
  - *Available:* The equation from the leading-order energy along a field line, and the ballooning
    transform.
  - *Remaining:* Estimate of the neglected terms in the inverse mode number.

## 4. Order of work

1. **Contributions to PhyslibAlpha.** Section 6 lists them. They consist of formalized
   material that has to be brought into the form described in Section 9.
2. **Review of the physics.** Lean has checked the results of difficulty 3, but the physics in
   their definitions and hypotheses needs a reading by the author against the cited sources.
3. **Guiding centers.** Extend GC.5 to curved fields with the corrected moment of ADIAB.1. The
   near-identity transformation that this needs would also supply the remainders in DK.2.
4. **Landau damping.** Give a class of analytic initial data for LANDAU.5 and identify the least
   damped zeros at long wavelength.
5. **Collision operator.** Identify the operator of LIN.4 with the Landau operator on smooth
   functions and determine its kernel.
6. **Connections between results.** BOOT.2 with BOOT.1, ANGLES.4 with MDE.7, and the two-stream
   threshold with PEN.2.

The other gaps can be taken up when they are needed, and then the separate projects of
Section 5.

## 5. Separate projects

The targets tagged **P** need a plan of their own before work starts. They are RADN.4, CMA.4,
WAVE.5, LAND.5, RUN.4, MIRROR.1, GK.4, RELAX.2, ENERGY.6, MERCIER.1, SP.3, CHAOS.3, AXIS.1,
HEAT.6 and SOL.5.

## 6. Contributions to PhyslibAlpha

Each contribution is recognizable textbook physics and fills a place that is empty in Physlib.
These are the [Physlib](https://github.com/leanprover-community/physlib) pull requests from
this project.

- **[Pull request 2379](https://github.com/leanprover-community/physlib/pull/2379)**, merged.
  The charged particle, its momentum, the Lorentz force, the equation of motion and the energy
  laws. Targets: CONV.1, ORBIT.1, ORBIT.2.
- **[Pull request 2403](https://github.com/leanprover-community/physlib/pull/2403)**, merged.
  Velocity distributions and their moments. Targets: MOM.1, MOM.2.
- **[Pull request 2392](https://github.com/leanprover-community/physlib/pull/2392)**, merged.
  Relativistic kinematics: momentum, equation of motion, the energy
  `γ m c² + q φ(x)`, boosted momentum and four-velocity. Targets: RELKIN.1, RELKIN.2.
- **[Pull request 2421](https://github.com/leanprover-community/physlib/pull/2421)**, a draft.
  Nonrelativistic and relativistic gyration in a uniform field. It builds on 2392. Targets: GYRO.1
  to GYRO.5, RELKIN.3. It is to be revised: its `ChargedParticle.IsTrajectory`, Newton's equation
  for a general force, uses only the mass. It has been given up. Two local branches replace the
  nonrelativistic part and 2474. They take the magnetic field as a vector and use the merged
  `ChargedParticle.IsSolution`: `gyrocenter-uniform-field` and, built on it,
  `helical-motion-uniform-field`. Both build on 2444, which is merged.
- **[Pull request 2420](https://github.com/leanprover-community/physlib/pull/2420)**, merged.
  The Maxwellian, the bi-Maxwellian, the velocity ensemble and the speed moments. Targets:
  MAXW.1 to MAXW.4.
- **[Pull request 2440](https://github.com/leanprover-community/physlib/pull/2440)**, merged.
  Vector calculus with the cross product in PhyslibAlpha: derivatives of cross
  products, the curl of a cross product and of a scalar times a field, and the divergence of a
  scalar times a field. Part of CALC.1.
- **[Pull request 2441](https://github.com/leanprover-community/physlib/pull/2441)**, closed.
  The smoothness of the divergence, in any dimension, and of the curl: a field of class `n + 1` has
  a divergence and a curl of class `n`. Part of CALC.1. The lemmas are to be part of a pull
  request that uses them.
- **[Pull request 2442](https://github.com/leanprover-community/physlib/pull/2442)**, merged.
  The temperature at which `k_B T` equals a given energy, and the temperature of one electron volt,
  between 11604 and 11605 K.
- **[Pull request 2443](https://github.com/leanprover-community/physlib/pull/2443)**, closed.
  Newton's second law `m dv/dt = F(t, x, v)` in a force field, as
  `ClassicalMechanics.IsNewtonianTrajectory`, with the rate of change of the kinetic energy, and its
  agreement with the equation of motion of a charged particle under the Lorentz force. The general
  force law is to come with the kinetic equation. The local branch
  `charged-particle-newtonian-system` relates the motion of a charged particle to Physlib's
  `NewtonianSystem`. It builds on 2444, which is merged.
- **[Pull request 2444](https://github.com/leanprover-community/physlib/pull/2444)**, merged.
  Rules for time derivatives: a function of time with vanishing derivative is constant, the
  derivative of a function of the real time coordinate, the rate of change of a function of
  position along a path, and the velocity of a displaced path. Part of CALC.1.
- **[Pull request 2445](https://github.com/leanprover-community/physlib/pull/2445)**, merged.
  Cylindrical coordinates: the frame, the gradient, divergence and curl, and regularity on the
  axis. Target: CALC.2.
- **[Pull request 2446](https://github.com/leanprover-community/physlib/pull/2446)**, merged.
  Fields with symmetry about an axis, and the linear maps that commute with the rotations about
  an axis: parallel, perpendicular and cross-product parts, as in Braginskii's transport
  relations.
- **[Pull request 2447](https://github.com/leanprover-community/physlib/pull/2447)**, merged.
  The curvature `(b ⬝ ∇) b` of field lines and its relation to the curl. Part of CALC.1.
- **[Pull request 2461](https://github.com/leanprover-community/physlib/pull/2461)**, closed.
  The plasma frequency, the Debye length, the inertial length and the plasma beta, in a new
  directory `Plasma/`. Part of SCALE.1. The stated reason was that it was not well integrated, since
  the magnetic field was a real number. A later pull request, merged, replaces it, with the
  structure `PlasmaSpecies` and without beta.
- **[Pull request 2462](https://github.com/leanprover-community/physlib/pull/2462)**, merged.
  The screened potential of a point charge, with its equation as a distribution.
- **[Pull request 2463](https://github.com/leanprover-community/physlib/pull/2463)**, closed.
  The momentum transfer in Coulomb scattering: the deflection angle, the momentum-transfer cross
  section with cutoffs and the Coulomb logarithm. The derivation of the deflection from the
  orbit, `Scattering/CoulombOrbit.lean`, needs the general force law. To be revised later.
- **[Pull request 2464](https://github.com/leanprover-community/physlib/pull/2464)**, merged.
  Worldlines parametrized by proper time, with their four-velocity.
- **[Pull request 2466](https://github.com/leanprover-community/physlib/pull/2466)**, closed.
  Trapping in a magnetic mirror, for the motion along a field line with constant magnetic moment
  and energy. Target: BOUNCE.1. To be revised later.
- **[Pull request 2473](https://github.com/leanprover-community/physlib/pull/2473)**, merged.
  The relative entropy of velocity distributions, and the Maxwellian as the unique maximizer of
  the entropy at fixed density, momentum and energy. Targets: MAXW.5 and MAXW.6.
- **[Pull request 2474](https://github.com/leanprover-community/physlib/pull/2474)**, closed.
  The gyrofrequency, the gyroperiod and the gyroradius, and the thermal gyroradius. It takes
  `Gyrofrequency.lean` out of the draft 2421, which keeps the gyration in a uniform magnetic
  field. See 2421 for its replacement. The thermal gyroradius is to follow separately.
- **[Pull request 2475](https://github.com/leanprover-community/physlib/pull/2475)**, merged.
  Fields at a fixed time or position, the material derivative with its product and chain rules,
  the equation of continuity in convective form, and the pressure equation of the adiabatic law.
  Parts of HIER.5 and IDEAL.1.

The placement of these contributions is agreed with the Physlib maintainers: the motion of a
charged particle in `ClassicalMechanics/ChargedParticle/`, its relativistic kinematics in
`Relativity/Special/ChargedParticle/`, and the distributions in `KineticTheory/`, beside
`StatisticalMechanics`.

Two further contributions need an answer from the maintainers.

- **Radiation**, RADN.1 to RADN.3. The modules `Power`, `Reaction`, `Decay` and `Orbit` in
  `Alpha/Electromagnetism/PointParticle/Radiation/` build on the gyration. Open are the placement
  and the treatment of the radiated power and the Landau–Lifshitz force as a model. The port
  needs an entry `landau_fields` for Landau and Lifshitz, The Classical Theory of Fields, beside
  `landau_mechanics` in `docs/references.bib`.
- **Poynting's identity**, CALC.1 and BAL.2. The modules are
  `Alpha/Electromagnetism/ThreeDimension/Energy.lean` and its prerequisites in
  `Alpha/SpaceAndTime/`. Physlib
  [pull request 2237](https://github.com/leanprover-community/physlib/pull/2237), by another
  author and open, proposes Poynting's theorem and the conservation of magnetic helicity. This
  project would offer only what it lacks.

### Further pull requests for Part I

Beyond the open pull requests above, about 15 more are needed to bring Part I of
[Topics.md](Topics.md) into PhyslibAlpha, probably between 13 and 19. The estimate groups the
modules into pull requests of about 300 to 1,000 lines, some 8,000 to 9,000 lines in all. It
leaves out RADN.4, a separate project, and SCALE.2, which is a convention. The other targets of
Part I are formalized, so that the work is porting.

- **§1, Conventions and scales**, 1 pull request. The relation of the thermal gyroradius to
  beta; the remaining vector identities.
- **§2, Charged particles**, 4 pull requests. Canonical momentum and Lagrangian; covariant
  equation; radiated power and reaction; radiative decay and orbits.
- **§4, Kinetic equations and moments**, 4–5 pull requests. Kinetic equation and phase
  flow; moment equations; momentum and pressure equations of a species; closures; Vlasov–Maxwell
  and Vlasov–Poisson.
- **§5, Conservation laws**, 3–4 pull requests. Energy and momentum of the field; total
  energy, momentum and angular momentum; Casimir invariants and entropy growth.
- **§6, From two fluids to one**, 2 pull requests. Ohm's law and total momentum; reduced
  field equations and induction.

Order. The canonical momentum with the Lagrangian, and the kinetic
equation, both need the general force law. Sections 4 to 6 largely form a chain, from the kinetic
equation through the moments and the fluid equations to Ohm's law. Sections 1 and 2 are more independent
and can go alongside.

Open points:

- The entropy growth of CAS.2 uses the heat kernel of TauCeti, which Physlib cannot import.

### Questions for the maintainers

This project develops these points in the way it judges best. The questions are to be put to the
Physlib maintainers together with the preferred choice.

- **The kinetic equation of charged particles.** Decided on 31 December 2026: the equation is written
  for a `ChargedParticle` with the Lorentz force, and its characteristics are
  `ChargedParticle.IsSolution`. The predicate `IsNewtonianTrajectory` for a general force field, of the
  closed pull request 2443, is given up. A general force can be added when a neutral gas or a
  gravitational system needs it.
- **The place of scattering.** The general definition of a cross section could begin a new
  top-level subject `Scattering`, or begin in `ClassicalMechanics/Scattering/`. There is no
  preferred choice yet.
- **The variable of a cross section.** Kinetic theory uses the relative speed. For the general
  definition the relative speed and the energy of the relative motion are both open.
- **API maps.** The drafts are in directories of PhyslibAlpha, where Physlib has no map yet.
  Preferred: the map of kinetic theory first; for plasma physics an overview map that later
  refers to maps of its parts. Physlib has no example of an overview map.
- **The worldline.** Physlib has no structure for a worldline. `Alpha/Relativity/Special/Worldline/`
  proposes one, and its form and place are a question.
- **The fluid models.** The place of the fluid models in `Alpha/Plasma/FluidModel/`.
- **Radiation.** The placement of the radiated power and of the Landau–Lifshitz force, as described
  above.

### Coverage of the API maps

An API map is Physlib's plan of a subject: a short text in which every claim either cites Lean code
or carries the mark `[TODO]`. This project has drafts of three maps, for
[kinetic theory](Alpha/KineticTheory/API-map.md), the
[charged particle](Alpha/ClassicalMechanics/ChargedParticle/API-map.md) and
[plasma physics](Alpha/Plasma/API-map.md). A map may cite only code that is in the Physlib
repository. The mark `[TODO]` therefore means that a claim is not yet in Physlib or PhyslibAlpha,
and many of these claims are formalized here. The lists below give the state in this project of the
claims with that mark. The maps were checked against Physlib on 31 December 2026. When an open pull
request is merged, its claims lose the mark: 2577 and 2578 (electric drift, uniqueness), 2509
(Newtonian system) and 2589 (distributions of the energy, periodic potentials).

**Kinetic theory**

- *Formalized:*
  - The kinetic and Vlasov equations, the phase flow, stationary solutions, phase mixing, the moment
    equations and closures. They are stated for a `ChargedParticle` with the Lorentz force, and the
    map also allows other forces.
  - The relative velocity of two Maxwellians, and the rate coefficient with its integral over the
    energy. The cross section is a given function of the energy.
- *Formalized for the Landau operator only:* the conservation laws of collisions and the
  H-theorem, which the map states for the Boltzmann operator.
- *Not formalized:* detailed balance for rate coefficients, the Boltzmann operator, the
  Bhatnagar–Gross–Krook operator and the Chapman–Enskog expansion.

**Charged particle**

- *Formalized:* the Lagrangian with its gauge transformation, the canonical momentum, the gyration
  and the drift in uniform fields, the magnetic mirror, the relativistic gyration and the covariant
  form of the equation of motion.
- *Formalized with restrictions:*
  - The Euler–Lagrange equations are stated directly, and not with Physlib's Lagrangian mechanics.
  - The comparison of the drift motion with the exact orbit is for straight field lines (GC.5 in
    Section 3).

**Plasma physics**

- *Formalized:* the plasma beta, the Vlasov–Maxwell and Vlasov–Poisson systems with their
  conservation laws, cold plasma waves, the fluid equations and Ohm's law, the conservation of
  magnetic flux, the Grad–Shafranov equation, the Bohm criterion, the fusion power and the Lawson
  criterion.
- *Formalized with restrictions:*
  - The Weibel and mirror instabilities. The mirror threshold is for the long-wavelength limit.
  - The Landau collision operator, as described below.
  - Landau damping and the Penrose criterion, as described in Sections 2.2 and 3.
  - The energy principle: a displacement with negative energy makes the equilibrium unstable, given
    the existence of solutions (ENERGY.5 in Section 2.1).
  - Magnetic surfaces: their existence is assumed, except for the level sets of the flux in an
    axisymmetric field. Boozer and Hamada coordinates are constructed from given straight
    coordinates.
  - Neoclassical transport and the bootstrap current: diffusion coefficients in limiting regimes,
    and a fluid model of the current.
  - Reconnection and tearing modes: the standard reduced models.
  - Drift waves: linear dispersion relations and instabilities, and nonlinear model equations such
    as those of Hasegawa–Mima. Turbulent transport is not derived from them.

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

- **Bedrossian.** Nonlinear Landau damping, the Volterra equation of the density, Fourier
  analysis on $\mathbb T^d\times\mathbb R^n$. Related targets: MIX.1 to MIX.3, LANDAU.5.
- **Bekheet.** Ideal and resistive MHD, Grad–Shafranov equilibria, electromagnetic waves,
  incompressible flow. Related targets: IDEAL.1, GS.1 to GS.4.
- **Ilin.** Landau operator, steady states of the Vlasov–Maxwell–Landau system. Related targets:
  INV.2, RIGID.1 to RIGID.3.
- **Miller.** The Vlasov equation with a Lipschitz force, its flow, and the mean-field limit.
  Related targets: CHAR.2.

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

## 8. Organization of the code

The code is in `Alpha/`, which mirrors the layout of `PhyslibAlpha/`: the module `Alpha.X.Y` is
meant to become `PhyslibAlpha.X.Y`. The local directory has a different name because the Physlib
package provides a library `PhyslibAlpha`. The entry point `Alpha.lean` imports all modules.

Code that extends an object or area of Physlib is in the area of the same name, under the
namespace of the Physlib object. Code specific to plasma physics is in `Alpha/Plasma/`, and
general mathematics in `Alpha/Mathematics/`.

- **`SpaceAndTime/`** (12 modules). Cross products, derivatives, box integrals, cylindrical
  coordinates, axisymmetric fields, field-line curvature. Namespace: `Space`, `Time`,
  `TimeAndSpace`.
- **`Thermodynamics/`** (1 module). The temperature of a thermal energy, and that of one electron
  volt. Namespace: `Temperature`.
- **`ClassicalMechanics/`** (29 modules). Charged particles with gyration, guiding centers,
  magnetic mirrors and bounce motion; Coulomb scattering; a pendulum integral; Newtonian
  trajectories in a force field. Namespace:
  `ClassicalMechanics`, mostly `ClassicalMechanics.ChargedParticle`.
- **`Relativity/`** (8 modules). Relativistic motion of a charged particle, worldlines, the
  covariant equation of motion. Namespace: `ClassicalMechanics.ChargedParticle`,
  `SpaceTime.Worldline`.
- **`Electromagnetism/`** (10 modules). Fields of potentials, the magnetoquasistatic equations,
  energy and momentum of the field, the screened potential, radiation of a charge. Namespace:
  `Electromagnetism`; for the radiation `ClassicalMechanics.ChargedParticle`.
- **`KineticTheory/`** (26 modules). Velocity distributions, the Maxwellian, the kinetic equation
  and its moments, phase mixing. Namespace: `KineticTheory`,
  `ClassicalMechanics.ChargedParticle`.
- **`FluidDynamics/`** (20 modules). Material derivative, adiabatic law, the induction equation,
  ideal and resistive MHD, static equilibrium, energy principle, helicity. Namespace:
  `FluidDynamics`; for the induction equation `Electromagnetism.IsMagnetoquasistatic`.
- **`Plasma/`** (203 modules). The subjects listed below. Namespace: `Plasma`, and `PlasmaSpecies`
  for the properties of a species.
- **`Mathematics/`** (56 modules). Special functions in `SpecialFunctions/`, candidates for
  Mathlib or TauCeti in `ForMathlib/`. Namespace: that of the Mathlib object, if any.

These are the directories in `Alpha/Plasma/`.

- **`Plasma/`** itself (8 modules). The structure `PlasmaSpecies`; plasma frequency, Debye length,
  Debye wavenumber, inertial length and coupling parameter; Langmuir waves and waves in cold
  streams. Files that are in PhyslibAlpha or in a pull request have the same place here.
- **`ParticleMotion/`** (6 modules). Orbits in tokamaks and Boozer coordinates, toroidal
  precession, resonances.
- **`KineticEquation/`** (15 modules). Vlasov–Maxwell and Vlasov–Poisson systems, stability of
  equilibria, drift-kinetic, gyrokinetic and quasilinear models.
- **`FluidModel/`** (6 modules). Fluid equations of a species, closures, Ohm's law.
- **`Waves/`** (27 modules). Cold and hot plasma waves, ion sound, Landau damping, Penrose
  criterion, Bernstein modes, Weibel and mirror instabilities.
- **`Collisions/`** (16 modules). Coulomb logarithm, Landau operator, Rosenbluth potentials,
  entropy production, the linearized operator, runaway electrons.
- **`Equilibrium/`** (13 modules). Plasma beta, pinches, Grad–Shafranov equation, Harris sheet,
  hoop force, Shafranov shift.
- **`MagneticSurface/`** (18 modules). Surface averages, Boozer coordinates, quasisymmetry,
  omnigenity, resonant currents.
- **`Magnetohydrodynamics/`** (13 modules). Ballooning, kink, Suydam criterion, reduced and
  double-adiabatic MHD.
- **`Reconnection/`** (12 modules). Tearing modes, magnetic islands, Sweet–Parker layer.
- **`Transport/`** (33 modules). Classical and neoclassical transport, bootstrap current,
  ambipolarity, impurities, current drive.
- **`DriftWaves/`** (16 modules). Hasegawa–Mima and Hasegawa–Wakatani equations,
  temperature-gradient modes, zonal flows.
- **`Fusion/`, `Exhaust/`, `Sheath/`** (20 modules). Power balance, slowing down,
  parallel heat conduction, Bohm criterion.

### Intended layout of kinetic theory

`KineticTheory` is a top-level subject of PhyslibAlpha, beside `StatisticalMechanics`, and serves
neutral gases as well as plasmas. Its intended layout is the following.

- **`VelocityDistribution/`** Moments, Gaussian distributions, entropy. *In this project:*
  present.
- **`Maxwellian/`** Maxwellian and bi-Maxwellian, speed moments, relative velocity. *In this
  project:* present.
- **`KineticEquation/`** Kinetic and Vlasov equations, phase flow, moment equations. *In this
  project:* present.
- **`RateCoefficient/`** The average $\langle\sigma v\rangle$, reaction rates, detailed balance.
  *In this project:* `Reactivity`, `ReactivityBounds` and `ReactionRate`.
- **`CollisionOperator/`** Boltzmann and BGK operators, collision invariants, the H-theorem. *In
  this project:* not present.
- **`Transport/`** Chapman–Enskog expansion, viscosity, heat conduction, diffusion. *In this
  project:* only the case of a plasma, in `Plasma/Transport/`.

The modules `ThermalSpeed` and `ThermalGyroradius` are directly in `KineticTheory/`.

These rules decide the place of a result.

- Properties that follow from individual particles, their velocity distribution and their binary
  collisions belong to `KineticTheory`. Collective properties, such as self-consistent fields,
  shielding and magnetized transport, belong to `Plasma`.
- The orbit of a single particle belongs to `ClassicalMechanics` or `Relativity`, and an
  equilibrium ensemble to `StatisticalMechanics`.
- The derivation of a cross section from an interaction is scattering theory and belongs to
  `ClassicalMechanics` or `QuantumMechanics`. The general definition of a cross section does not
  belong to `KineticTheory` either, which only uses it. Averages of cross sections over velocity
  belong to `KineticTheory`.
- The Landau operator is a borderline case, and its place is open. It is in
  `Plasma/Collisions/`.

These conventions apply to the definitions.

- The kinetic equation takes a `ChargedParticle` and the electric and magnetic fields. The
  definitions `vlasovOperator`, `IsKineticSolution` and `IsVlasovSolution` contain the Lorentz force,
  and the characteristics are `ChargedParticle.IsSolution`. The velocity distributions and the
  Maxwellian still take a mass `m : ℝ`, so that they serve neutral particles too.
- The moment equations assume that the distribution function decays faster than each power of the
  velocity. Distributions with bounded velocities, with a bound that can depend on the time, are a
  special case.
- In kinetic theory a cross section is a function of the relative speed, as in the Boltzmann
  operator. Lemmas give the form as a function of the energy of the relative motion, which is usual
  for reaction data.

The definition of `reactivity` does not follow the third convention yet. Its cross section is a
function of the energy of the relative motion.

### Intended layout of scattering

Cross sections are used in kinetic theory, and also in the physics of beams, nuclei, particles and
radiation. Their calculation is a field of its own, and for atoms and molecules it rests on
electronic structure theory. The intended layout keeps the definition, the calculation and the
averages apart.

- **General definitions.** Differential, total and transport cross sections, elastic and inelastic
  channels, and detailed balance for cross sections. They do not depend on the method of
  calculation. *In this project:* not present.
- **`ClassicalMechanics/Scattering/`** Cross sections from classical orbits. *In this project:* the
  Coulomb orbit and the momentum-transfer cross section of Coulomb scattering. Physlib has a
  module there for the rigid sphere, in which the cross section is still to be derived.
- **`QuantumMechanics/Scattering/`** Scattering amplitudes, partial waves, the Born approximation,
  and collisions of atoms and molecules. *In this project:* not present.
- **`KineticTheory/RateCoefficient/`** Averages over velocity, as described above.

The place of the general definitions is open. One choice is a new top-level subject `Scattering`.
Another is to begin in `ClassicalMechanics/Scattering/`, until there is enough material for a
subject of its own. The variable of the general definition, relative speed or energy of the
relative motion, is open also.

### Definitions shared by many modules

- A plasma species is a `PlasmaSpecies`: a `ClassicalMechanics.ChargedParticle`, with a mass and a
  charge that is not zero, together with a positive number density. Properties of a species such as
  `plasmaFrequency` are declared in the namespace `PlasmaSpecies`. The temperature is a separate
  argument, because in kinetic theory a species need not be in thermal equilibrium. Properties of a
  single particle, which do not depend on the density, stay with `ChargedParticle`. The structure is
  merged in PhyslibAlpha, and `Alpha/Plasma/Basic.lean` is a copy. A result on a velocity
  distribution that need not have the density of the species, as in `LandauDielectric`, takes a
  `ChargedParticle`.
- The equations of the field at low frequency are `Electromagnetism.IsMagnetoquasistatic`: Faraday's
  law, Ampère's law without the displacement current, and `∇ ⬝ B = 0`.
- `ChargedParticle.IsSolution` states the motion of a charged particle under the Lorentz force.
  The module `ChargedParticle/NewtonianSystem` shows that a solution is a Newtonian system in the
  sense of Physlib.
- The equations of magnetohydrodynamics have one structure `MagnetohydrodynamicFlow` for the fields.
  Predicates state the laws: `IsPerfectlyConducting`, `SatisfiesBalanceLaws`, `IsIdeal`,
  `IsResistive`, `IsBarotropic` and `IsIncompressible`.
- The relativistic motion is linked to Physlib's `Lorentz.Velocity` in `FourVelocity.lean`.
  `CovariantEquation.lean` states the equation of motion with Physlib's field-strength tensor on
  a `SpaceTime.Worldline`, a curve in `SpaceTime d` parametrized by proper time.
- Velocity distributions and the Maxwellian take a mass `m : ℝ` and no species. The Maxwellian is
  `n` times the probability density of Physlib's canonical ensemble for the velocity of one
  particle (`Maxwellian/VelocityEnsemble.lean`).
- The magnetohydrodynamic models take a `FluidDynamics.FluidFlow 3` of Physlib and state the
  equation of motion with its material derivative. `Plasma.convectiveDeriv` is the convective
  derivative of a velocity field alone, used in `Alpha/Plasma/`, and equals the material
  derivative.
- The definition of a solution of a model contains the differentiability of the fields, because
  Lean gives the value zero to the derivative of a function that is not differentiable.
- A static equilibrium can be given on an open region (`FluidDynamics.IsStaticEquilibriumOn`),
  which the local results on parallel and resonant currents use.

### Dependencies

- `Alpha/Mathematics/` imports no physics, and `ForMathlib/` imports no other part of `Alpha/`. A
  candidate for Mathlib needs a dependency path through Mathlib alone.
- The other areas do not import `Alpha/Plasma/`.
- `Physlib.Mathematics.Calculus.Gradient` and `TauCeti.Analysis.Calculus.Gradient` declare the same
  name and cannot be loaded together. `Alpha/Plasma/PlasmaFrequency.lean` therefore leaves out the
  `plasmaOscillator` of PhyslibAlpha.
- TauCeti may be imported freely during development. When PhyslibAlpha has a copy of a TauCeti
  module, physics code imports that copy, because Lean refuses to load both versions when they
  declare the same names.

## 9. Submission

Offer one coherent contribution at a time, organized around a physical object, with names that a
physicist recognizes. The short identifiers of the survey are for planning and should not appear
in Lean names or docstrings. [AGENTS.md](AGENTS.md) gives the detailed rules.

Physlib does not depend on TauCeti, so in a submission each TauCeti import is replaced by Mathlib
or by a credited copy placed in PhyslibAlpha. Check how long the chain of prerequisites is before
building a physics result on a TauCeti module.

### State of preparation

The code follows the style rules of Physlib. Every module has a one-line summary below the
title, and every declaration and structure field has a docstring. Nearly all proofs have at most 50
lines. The longest is that of `IsCovariantTrajectory.exists_isRelativisticTrajectory` in
`CovariantEquation.lean`, with about 90. The physics code has been reviewed against the Physlib
handbook. The minor suggestions of that review have not been assessed. These points are open:

- **Modules that are also in PhyslibAlpha.** The modules `Basic`, `Momentum`, `LorentzForce`,
  `EquationOfMotion`, `KineticEnergy` and `Energy` in `ClassicalMechanics/ChargedParticle/` and
  `Basic`, `Moments` and `Gaussian` in `KineticTheory/VelocityDistribution/` are in the pinned
  PhyslibAlpha and differ from it at most in their imports. They can be replaced by imports of
  PhyslibAlpha. Until then they cannot be loaded together with the PhyslibAlpha versions.
- **Joint import.** The joint import of the other modules with all of Physlib, PhyslibAlpha and
  QuantumInfo has not been tested.
- **Linearized Landau operator.** The arguments of the definitions in
  `Plasma/Collisions/LinearizedLandau` should form a structure.
- **Local definitions with a counterpart in a library.** These are the weak gradient (TauCeti
  `HasWeakFDerivOn`), the Laplacian at a maximum (TauCeti `laplacian_nonpos_of_isLocalMax`, which
  needs a bridge to `Space.laplacian`), `pointOfCoord` (Physlib `Space.equivPi`), the complete
  elliptic integral of the second kind (TauCeti), the Lorentzian and Gaussian line shapes (Mathlib
  `cauchyPDFReal`, `gaussianPDFReal`) and `thermalGaussian` (the Gaussian of Physlib).
- **References.** Some lack a page or section. The author checks every reference.

Before a port:

- The modules of `Alpha/SpaceAndTime/` belong in the Physlib files on `Time` and `Space`. A general
  lemma for a separate pull request to core Physlib is the chain rule for a function on `Space`
  along a path. Three points concern the port of these modules.
  - *The divergence theorem on a box.* PhyslibAlpha proves it in any dimension as
    `Space.integral_div_box`, in `Electromagnetism/BoxChargeConservation.lean`. The result
    `integral_box_div_eq_boxFlux` of `Space/Integrals/Box` follows from it, with `boxFlux` as a
    name for its right side. The lemma would fit better in `SpaceAndTime/Space/Integrals/`.
  - *A function of time with zero derivative is constant.* Physlib has this on an open connected
    set as `Time.eq_of_deriv_eq_zero_on`. The version `Time.eq_of_deriv_eq_zero` of
    `Time/Derivatives`, for all of time, follows from it in one line. PhyslibAlpha has a private
    copy of it in `ClassicalMechanics/ChargedParticle/Energy.lean`.
  - *Dimension.* Physlib states results in `Space d` where it can, and this project fixes three
    dimensions. The cross product and the curl need three. The divergence theorem on a box and
    the results at a fixed time hold in every dimension, and should be stated so, as the
    smoothness of the divergence already is.
- Register the `theorem`s. There are 20 in `Alpha/`, each a result with an established name
  or role. None is in the pull requests of Section 6.
- Enter each `[ref: key]` in the upstream bibliography file.
- Avoid `change` and `unfold`, which the handbook discourages. None is in the files directly in
  `Plasma/`, in `ClassicalMechanics/ChargedParticle/` and in `SpaceAndTime/`.
