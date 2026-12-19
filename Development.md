# Development plan

This document records the state of the formalization and the order of further work. It
changes as the work proceeds. The targets, their identifiers such as **GYRO.2** and the
section numbers marked § are those of the survey in [Topics.md](Topics.md). Entries B1 to
B12 are the mathematical developments in its
[Appendix A](Topics.md#appendix-a-libraries-and-mathematical-developments).

## 1. Status

*As of 18 December 2026.*

| Targets | Number | State |
|---|---|---|
| Difficulty 1 | 157 | Formalized |
| Difficulty 2 | 162 | Formalized, counting the convention SCALE.2, which has nothing to prove |
| Difficulty 3, without **P** | 35 | 28 formalized, 7 in part (Section 3) |
| Separate projects **P** | 15 | Open (Section 5) |

Formalized targets can have partial coverage or restrictions, listed in Section 2. The code
consists of 348 modules in `Alpha/`, of which 53 are in `Alpha/Mathematics/`. The full build gives no errors
or warnings. There is no `sorry`, and no declaration uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

The joint import with all of Physlib, PhyslibAlpha and QuantumInfo works for the eight modules
of the trial port (Section 8) and has not been tested for the others. The first
contribution, on charged-particle motion, was merged upstream on 17 December 2026, and the
relativistic kinematics is under review (Section 6).

Two longer examples were planned as tests of several parts together. Both are done.

- **Pinch.** The Bennett column of PINCH.2 has its force balance, current and fusion power
  computed (PROFILE.6).
- **Resonance.** The parallel current driven by one harmonic of the field strength follows
  from the static equilibrium in Boozer coordinates. It diverges towards the resonant surface,
  where no periodic solution exists. This extends PS.1 and MDE.2.

## 2. Gaps in formalized targets

### 2.1. Partial coverage

| Target | What remains |
|---|---|
| LIN.1, LIN.2 | Extension from weakly differentiable functions to the closure of the form |
| VAR.2, VAR.3 | Extension beyond finite dimension |
| SHIFT.2 | Corrections of relative order $a/R$ to the inductance of a thin ring |
| ENERGY.5 | Existence of solutions of the linearized ideal MHD equation, which is assumed |
| KINK.1 | Derivation of the vacuum energy and of the absence of a surface current |
| SUYDAM.1 | A neighborhood of the magnetic axis, and a smooth displacement in three dimensions |
| BALLOON.2 | Exact stability boundary and second region of stability |
| TEAR.3 | Smooth current profiles with a gradient at the resonant surface in a cylinder |
| TEAR.6 | Response of trapped particles to the island, and the polarization current |
| ANGLES.4 | Smooth dependence of Hamada angles on the surface label, for which MDE.7 gives conditions |
| BOOT.2 | Formal connection with the kinetic solution of BOOT.1 |
| HM.5 | Existence of the solutions, and the uniform bound for the divergence of the velocity |
| BURN.4 | Nonlinear behavior |
| HEAT.4 | Existence of the distribution function with pitch-angle scattering |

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

| Target | Available | What remains |
|---|---|---|
| LANDAU.5 | Existence and uniqueness for general equilibria. For a Maxwellian, decay at every wavenumber and the expansion in residues | Simplicity of all zeros, identification of the least damped ones, and initial data for which the free-particle field decays exponentially |
| EC.3 | Control in a weighted $L^2$ norm for uniform equilibria without particles above a fixed speed | Maxwellians, equilibria in an external potential, existence of solutions |
| HOT.1 | Electrostatic response and the $E_y$ component, for growing waves | The complete dielectric tensor and its continuation to damped waves |
| LIN.4 | The closed form and its self-adjoint, nonnegative operator | Agreement with the Landau differential operator, and the complete kernel |
| GC.5 | Straight field lines with a transverse gradient, over the drift time $L^2/(\rho V)$ | Curvature, parallel gradients and electric fields |
| DK.2 | Gyrophase average, truncation, Jacobian, sources and collisions | Derivation of the conservation law in guiding-center variables and of the size of its remainders, for which DK.3 waits also |
| BALLOON.1 | The equation from the leading-order energy along a field line, and the ballooning transform | Estimate of the neglected terms in the inverse mode number |

## 4. Order of work

1. **Prepare the first contributions** of Section 6. They are formalized, and an early review
   shows what the maintainers expect before more material is brought into final form.
2. **Review the recent modules.** The results of difficulty 3 have been checked by Lean, but
   the physics in their definitions and hypotheses needs a reading by the author against the
   cited sources.
3. **Relativistic motion and radiation.** RELKIN.1 to RELKIN.4 and RADN.1 to RADN.3
   are formalized. The motion is in `Alpha/Relativity/Special/ChargedParticle/`, as Joseph
   Tooby-Smith advised on 2026-12-17, and the radiation in
   `Alpha/Electromagnetism/PointParticle/Radiation/`, both in the namespace
   `ClassicalMechanics.ChargedParticle` of the particle. The decay of the Lorentz factor
   is given for every velocity along the field, and the motion exists for every initial momentum.
   `RunawayElectrons.lean` and `RelativisticResonance.lean` are linked to the general definitions
   by lemmas. `FourVelocity.lean` links the momentum to Physlib's `Lorentz.Velocity`
   through `ofSpatialPart (p / (m c))` and gives the equation of motion under the Lorentz force
   in covariant component form. `CovariantEquation.lean` completes RELKIN.4 with Physlib's
   field-strength tensor on a worldline. The worldline is a curve in `SpaceTime d` parametrized
   by proper time, defined in `Alpha/Relativity/Special/Worldline/Basic.lean` in the namespace
   `SpaceTime.Worldline`. Its directory is proposed to the maintainers for Physlib, where there
   is no worldline yet.
4. **Guiding centers.** Extend GC.5 to curved fields with the corrected moment of ADIAB.1. The
   near-identity transformation that this needs would also supply the remainders in DK.2.
5. **Landau damping.** Give a class of analytic initial data for LANDAU.5 and identify the least
   damped zeros at long wavelength.
6. **Collision operator.** Identify the operator of LIN.4 with the Landau operator on smooth
   functions and determine its kernel.
7. **Connect existing results.** BOOT.2 with BOOT.1, ANGLES.4 with MDE.7, and the two-stream
   threshold with PEN.2.

The other gaps can be taken up when they are needed, and then the separate projects of
Section 5.

## 5. Separate projects

The targets tagged **P** need a plan of their own before work starts. They are RADN.4, CMA.4,
WAVE.5, LAND.5, RUN.4, MIRROR.1, GK.4, RELAX.2, ENERGY.6, MERCIER.1, SP.3, CHAOS.3, AXIS.1,
HEAT.6 and SOL.5.

## 6. First contributions

Begin with three small contributions. Each is recognizable textbook physics and fills a
place that a keyword search found empty in Physlib. All three are formalized here and
have to be brought into the form described in Section 8.

1. **Charged-particle motion.** ORBIT.1, ORBIT.2 and GYRO.1 to GYRO.5, with CONV.1 and
   CONV.2. The modules are in
   `Alpha/ClassicalMechanics/ChargedParticle/`. This settles
   the species structure, the signed gyrofrequency and the use of Physlib's `Time`, `Space`,
   `ElectricField` and `MagneticField`. Its module `NewtonianSystem` shows that
   a trajectory is a Newtonian system in the sense of Physlib.
2. **The Maxwellian.** MOM.1, MOM.2 and MAXW.1 to MAXW.4, with CONV.3. The modules are in
   `Alpha/KineticTheory/`, namespace `KineticTheory`, and take a plain mass `m : ℝ`
   instead of a species. They depend only on Mathlib and Physlib.
   `Maxwellian/VelocityEnsemble.lean` shows that the Maxwellian is `n` times the probability
   density of Physlib's canonical ensemble for the velocity of one particle. The maintainers
   affirmed on Zulip the placement in `PhyslibAlpha/KineticTheory/`, beside
   `StatisticalMechanics`. The submission is split in two. The velocity distributions and their
   moments are Physlib
   [pull request 2403](https://github.com/leanprover-community/physlib/pull/2403), of
   18 December 2026, now merged. The Maxwellian, the bi-Maxwellian, the velocity ensemble and the
   speed moments are [pull request 2420](https://github.com/leanprover-community/physlib/pull/2420),
   of 19 December 2026.
3. **Poynting's identity.** CALC.1 and BAL.2. The modules are
   `Alpha/Electromagnetism/ThreeDimension/Energy.lean` and its prerequisites in
   `Alpha/SpaceAndTime/`. Physlib
   [pull request 2237](https://github.com/leanprover-community/physlib/pull/2237), open on
   15 December 2026, proposes Poynting's theorem and the conservation of magnetic
   helicity. Await its outcome and offer only what it lacks.

The maintainers want particle motion in a field under classical mechanics (Section 8). Charged
particles therefore come in several steps.

1. The particle, its momentum, the Lorentz force, the equation of motion and the energy laws. This
   was merged on 2026-12-17 as Physlib PR #2379.
2. Relativistic kinematics: the momentum, the equation of motion, the energy `γ m c² + q φ(x)`,
   the boosted momentum and the four-velocity, in `PhyslibAlpha/Relativity/Special/ChargedParticle/`.
   This is [pull request 2392](https://github.com/leanprover-community/physlib/pull/2392).
3. Nonrelativistic and relativistic gyration in a uniform field, GYRO.1 to GYRO.5 and the gyration
   part of RELKIN.1 to RELKIN.3. This is
   [pull request 2421](https://github.com/leanprover-community/physlib/pull/2421), which builds on 2392.
4. Radiated power and radiation reaction in a uniform magnetic field, RADN.1 to RADN.3.
   The modules `Power`, `Reaction`, `Decay` and `Orbit` build on the gyration step. Their port
   can use `Time.deriv_inner` of current Physlib in place of the local copy, and needs a new
   entry `landau_fields` for Landau and Lifshitz, The Classical Theory of Fields, beside
   `landau_mechanics` in `docs/references.bib`. The placement and the treatment of the radiated
   power and the Landau–Lifshitz force as a model are to be asked on Zulip first.

Learn from the review of the first step before preparing the others in final form.

### Remaining pull requests for Part I

*Estimate of 19 December 2026.* Beyond the open pull requests 2392, 2420 and 2421, about 16 more
are needed to bring Part I of [Topics.md](Topics.md) into PhyslibAlpha, probably between 14 and 20.
The estimate groups the existing modules into pull requests of about 300 to 1,000 lines, some 8,000
to 9,000 lines in all. It leaves out RADN.4, a separate project, and SCALE.2, which is a
convention. The other targets of Part I are formalized, so that the work is porting.

| Section of Topics.md | Number | Content |
|---|---|---|
| 1. Conventions and scales | 2–3 | Plasma frequency, thermal gyroradius, thermal energy and beta; the remaining vector identities; cylindrical coordinates |
| 2. Charged particles | 4 | Canonical momentum and Lagrangian; worldline and covariant equation; radiated power and reaction; radiative decay and orbits |
| 3. Distributions and the Maxwellian | 1 | Entropy and relative entropy, prepared on the branch `velocity-entropy` of the Physlib fork |
| 4. Kinetic equations and moments | 4–5 | Kinetic equation and phase flow; moment equations; momentum and pressure equations of a species; closures; Vlasov–Maxwell and Vlasov–Poisson |
| 5. Conservation laws | 3–4 | Energy and momentum of the field; total energy, momentum and angular momentum; Casimir invariants and entropy growth |
| 6. From two fluids to one | 2 | Ohm's law and total momentum; reduced field equations and induction |

Order. The entropy follows once 2420 is merged. The canonical momentum with the Lagrangian, and the
kinetic equation, both need 2421. Sections 4 to 6 largely form a chain, from the kinetic equation
through the moments and the fluid equations to Ohm's law. Sections 1 and 2 are more independent and
can go alongside.

Open points:

- Pull request 2237 proposes Poynting's theorem and may reduce the part on the field energy.
- The placement of the radiation is to be asked on Zulip. The question on the worldline was asked on
  18 December 2026. The kinetic equation is now in `Alpha/KineticTheory/KineticEquation/`. The
  fluid models, still in the namespace `Plasma`, probably need a question.
- The entropy growth of CAS.2 uses the heat kernel of TauCeti, which Physlib cannot import.
- The entropy on the branch differs from the modules here. It is split into three files, and
  `entropy kB f₀ f` is called `entropyDensity f kB f₀`.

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

The code is developed in `Alpha/`, which mirrors the layout of `PhyslibAlpha/`. General
mathematics is in `Alpha/Mathematics/`, which does not import physics. A candidate for Mathlib needs a dependency path through Mathlib alone.

TauCeti may be imported freely during development. When PhyslibAlpha already has a copy of
a TauCeti module, physics code imports that copy, because Lean refuses to load both
versions when they declare the same names. Physlib does not depend on TauCeti, so before
submission each remaining TauCeti import is replaced by Mathlib or by a credited copy
placed in PhyslibAlpha. Check how long the chain of prerequisites is before building a
physics result on a TauCeti module. `AGENTS.md` gives the detailed rules.

Offer one coherent contribution at a time, organized around a physical object, with
names that a physicist recognizes. The short identifiers of the survey are for planning
and should not appear in Lean names or docstrings.

### State of preparation

The code was reviewed on 16 December 2026 against the instructions of current Physlib. It passes
the upstream style script, and versions of the module documentation check and the declaration
linters adapted to this project.

All of the physics code was then reviewed along the lines of the `handbook-alignment` skill. The review gave
359 suggestions, of which 38 were rated serious. The serious ones have been checked and the confirmed
ones corrected, except where noted below. The others have not been checked. The main corrections are:

- The definitions of solutions of a model contain the differentiability of the fields. Otherwise
  the derivatives in the equations would be zero by convention for fields that are not smooth.
- Static equilibria can be given on an open region, and the local results on parallel and resonant
  currents use this.
- The Hasegawa–Mima, Hasegawa–Wakatani and related equations contain the size of the periodic
  domain in units of the sound gyroradius. The quasilinear equations hold for times `t ≥ 0`.
- The ballooning transform includes the inertia and is stated for growing modes.
- Definitions that exist in Mathlib, Physlib or PhyslibAlpha are used directly or linked by a lemma.

Two of the serious points are open: the arguments of the linearized Landau operator in
`Collisions/LinearizedLandau` should form a structure, and `thermalGaussian` could be built on the
Gaussian of Physlib. Long proofs and references without a page or section also remain.

A trial port to Physlib at commit `9e41c325e7` of 15 December 2026 builds without errors or
warnings and passes the Alpha checks. It contains `Species/Basic`, `Species/Gyrofrequency` and the
modules `Basic`, `UniformField`, `TrajectoryCurve` and `NewtonianSystem` of `ParticleMotion/`,
with the rules for the cross product and the time derivative that they use. Only
`NewtonianSystem.lean` needed changes, because `ReferenceFrame`, `Particle` and
`NewtonianSystem` have new fields in current Physlib. No other module has been ported.

The maintainers asked on Zulip for the motion of charged particles to be placed under
`ClassicalMechanics`. The first submission is prepared in this form for the directory
`PhyslibAlpha/ClassicalMechanics/ChargedParticle/`, with the modules `Basic`, `Momentum`,
`LorentzForce`, `EquationOfMotion`, `KineticEnergy` and `Energy`. There `Plasma.Species` is called
`ClassicalMechanics.ChargedParticle`. `IsTrajectory` is called `IsSolution`, stated for the Lorentz
force, and `EquationOfMotion` is the equation without the differentiability conditions. The
`handbook-alignment` review was run twice with four agents for the twelve chapters, and the
corrections were made. It was submitted on 16 December 2026 as Physlib
[pull request 2379](https://github.com/leanprover-community/physlib/pull/2379)
and awaits review. The second contribution is to be the gyrofrequency together with the orbits in a
uniform field.

The local code is being reorganized by Physlib area, as set out in
[Reorganization.md](Reorganization.md). The first step is done: the six files of the pull request
are in `Alpha/ClassicalMechanics/ChargedParticle/` with their names. `Plasma.Species` was at
first an abbreviation of `ClassicalMechanics.ChargedParticle` and has since been removed. The mechanics of a charged particle,
including the guiding-center theory, is in that directory under the namespace
`ClassicalMechanics.ChargedParticle`. `IsTrajectory` stays for a general force, with
`isTrajectory_lorentzForce_iff` as the link to `IsSolution`; the results for the Lorentz force are
stated with `IsSolution`. The pendulum integral is in
`ClassicalMechanics/Pendulum/SimplePendulum/PeriodIntegral`. The file
`Electromagnetism/Kinematics/ElectricField` holds a lemma of current Physlib that the pinned
version lacks, and is deleted when the pin moves.

The second step moved `VectorCalculus/` to `SpaceAndTime/`, in the namespaces `Space`, `Time`
and `TimeAndSpace` of Physlib. The third step moved the energy and momentum of the field to
`Electromagnetism/ThreeDimension/` (namespace `Electromagnetism.ThreeDimension`), and the screened
potential of a point charge, with its equation as a distribution, to
`Electromagnetism/PointParticle/ScreenedPotential/` (namespace `Electromagnetism`). The Debye
shielding of a plasma stays in `Electrostatics/` and uses it.

The fourth step built the fluid models on `FluidDynamics.FluidFlow` of Physlib. The rules of the
material derivative and the components of the material acceleration are in
`FluidDynamics/FluidFlow/MaterialDerivative`, the equation of continuity in convective form and the
adiabatic law in `FluidDynamics/FluidFlow/AdiabaticLaw`, both for a `FluidFlow 3`.
`Plasma.convectiveDeriv` remains as the
convective derivative of a velocity field alone and equals the material derivative of Physlib.
`IsIdealMHD` and `IsResistiveMHD` take a `FluidFlow 3` and state the equation of motion with the
material acceleration, with lemmas for the equations in components. They and the modules on the
dynamics of magnetohydrodynamics (flux freezing, cross and magnetic helicity, Elsässer waves, the
relaxed state) are in `FluidDynamics/Magnetohydrodynamics/` under the namespace `FluidDynamics`.
The static equilibrium `FluidDynamics.IsStaticEquilibriumOn` moved there from `Equilibrium/Basic`
as `StaticEquilibrium`, followed by the force operator, the displacement energy, the energy
principle and the growth of instabilities. Lemmas about the equilibrium in other modules, such as
the virial theorem, are declared in its namespace. The moved modules use only the material
derivative of Physlib.
`IsBarotropicMHD` in `CrossHelicity` also takes a `FluidFlow 3`, and `IsIncompressibleMHD` in
`ElsasserWaves` states its equation of motion with the material derivative of the flow with the
uniform density. The modules outside `FluidDynamics/` still use `Plasma.convectiveDeriv`.

General lemmas left for a separate pull request to core Physlib are that a function of `Time` with
zero derivative is constant, and the chain rule for a function on `Space` along a path.

Before a port:

- Use the lemmas `Time.deriv_inner`, `Space.div_cross` and `Space.div_fun_smul` of current
  Physlib. The copies in `Alpha/SpaceAndTime/` have the same form and are then deleted. The
  rest of that directory belongs in the Physlib files on `Time` and `Space`.
- Register the `theorem`s. There are 20 in `Alpha/`, each a result with an established name
  or role. None is in the first two contributions.
- Enter each `[ref: key]` in the upstream bibliography file. The author checks every reference
  and adds the exact location where a header gives only the subject.
- Keep proofs within 50 lines, give every module a one-line summary below the title and every
  declaration and structure field a docstring. This now holds for all modules.
- Reduce the use of `change` and `unfold`, which the handbook discourages. None is left in
  `Species/`, `ClassicalMechanics/ChargedParticle/` and `SpaceAndTime/`.
- Prefer lemmas of Mathlib, TauCeti and Physlib to local copies. A review of 17 December 2026
  replaced some twenty local proofs this way, among them the parametric integral, the mixed partial
  derivatives, the gradient, the partial derivative rules of `Space` and the integrability of
  `1 / |x|`. Open items are the weak gradient (TauCeti `HasWeakFDerivOn`), the Laplacian at a
  maximum (TauCeti `laplacian_nonpos_of_isLocalMax`, which needs a bridge to `Space.laplacian`),
  `pointOfCoord` (Physlib `Space.equivPi`), the complete elliptic integrals and the Lorentzian and
  Gaussian line shapes (Mathlib `cauchyPDFReal`, `gaussianPDFReal`).
