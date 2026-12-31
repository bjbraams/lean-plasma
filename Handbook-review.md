# Review of Alpha against the Physlib Contribution Handbook

30 December 2026. Compared with Physlib master `cd4d4e0b`.

## 1. Summary

`Alpha` has 354 files with about 105,600 lines. Of these, 34 files are already in PhyslibAlpha under
the same path. The other 320 files were reviewed here, and each has a verdict in section 8.

- READY, 21 files: could go in with small edits, once their prerequisites are merged.
- REVISE, 151 files: sound content that needs definite changes.
- REDESIGN, 58 files: the central definition or the form of the statements has to change.
- MERGE, 31 files: belongs in another file.
- HOLD, 58 files: not worth submitting now, or waiting for something else.
- UPSTREAM, 1 file: `Plasma/Species/PlasmaFrequency` is merged apart from one lemma.

The mathematics is in good shape. No reviewer found a wrong main formula. There are four main
problems, in this order:

1. **Three results say almost nothing**, because their hypotheses exclude the case they are meant
   for: Rutherford's law, the cold-plasma resonance and the gyrokinetic injection (section 2).
2. **Some hypotheses are much stronger than the text says**, above all a velocity bound that holds
   for all time, and equations required in all of space (section 3).
3. **Many files are formulas in real numbers.** This is the form of the pull requests that were
   closed at first look (section 4).
4. **Common structures are missing** for magnetohydrodynamics, the kinetic equation, the cold plasma
   and magnetic surfaces. The same equations are written out again in each file (section 5).

My advice is to submit nothing from the files in section 2 until they are repaired, and to start
with the short series in section 6.

### How the review was done

- This was a review by reading. Nothing was compiled, and no suggested change has been tried in
  Lean.
- Agents read all 320 files in 19 batches, mostly in views with long proofs shortened. I checked
  most of the serious findings in the source, including everything in sections 2 and 3. Part of
  section 4 rests on the batch reports alone and says so.
- The full batch reports give line numbers and a proposed repair for each file. They are in
  `/export/scratch1/braams/review/alpha-handbook-20261230/reports`. That is scratch space, so copy
  them if they should be kept.
- Literature references were not checked. That remains with the author.

### Revision of 31 December 2026

The code was revised after this review. Sections 2 to 8 describe the state before the revision, and
their line numbers and file names refer to commit `90e2a29`. All 360 modules compile, one by one and
together. No statement about the present code follows from the verdicts in section 8.

Decided by the author:

- `IsNewtonianTrajectory` is given up. `ChargedParticle.IsSolution` is used everywhere.
- The kinetic equation is written for a `ChargedParticle` with the Lorentz force.
- The Landau operator waits for an answer from Ilin. Its files were not revised.
- `ThreeDimension/Energy` does not build on #2237. Mention the overlap when it is submitted.

Done:

- **Section 2.** The three results are repaired. In Rutherford's law, Ohm's law is assumed only away
  from the separatrix. There is no formal example of a growing island that satisfies the hypotheses.
- **Section 3.** The velocity bound can depend on time, and the moment equations need only decay.
  `PfirschSchluter` needs regularity only on the surface. The stability results hold for solutions on
  `t ≥ 0`. `Bmax` is the least upper bound. The ambipolarity needs only the averages of the torques to
  add up to zero. The texts that claimed too much are corrected.
- **Section 5.** The charged-particle motion, the kinetic equation and the magnetohydrodynamic
  structure are done. The pinch files share `pinchField`, but `ScrewPinch` is not converted.
- **Links to the equations.** Equilibria are related to `IsStaticEquilibrium` for the pinches, the
  Grad–Shafranov equation and the Harris sheet. The Weibel, electrostatic and double-adiabatic waves
  are stated for nonzero solutions of the linearized equations. The waves in an ideal fluid are linked
  to the force operator.

Not done:

- The Landau operator, and the files marked HOLD.
- One structure for the cold plasma, with a dielectric tensor from the equation of motion.
- A structure for toroidal surfaces, on which most of `MagneticSurface` and `Transport` depends.
- A definition of the tearing index `Δ'`.
- The Bernstein modes are zeros of a function on the real axis, without a link to the linearized
  equations. The kinetic mirror threshold is an equivalence only for the long-wavelength limit.
- Many formulas in real numbers (section 4), above all in `Transport`, `MagneticSurface` and the tokamak
  files of `ParticleMotion`.
- `PlasmaSpecies` is not used yet. The change is to be made when a file is submitted.
- `CrossHelicity`, `MagneticHelicity`, `NewcombEnergy` and `StraightFieldLine` still assume some
  equations or some regularity in all of space.

## 2. Results that are empty or nearly empty

These come first because a reviewer who notices one will doubt the rest. Each argument was checked
by hand, but not in Lean.

### Rutherford's law

`Plasma/Reconnection/RutherfordIsland`: `averaged_ohmsLaw` and `rutherford_growth`. The hypotheses
force `b' = 0`, so the theorem covers only an island that does not grow.

- Ohm's law is assumed for all `x` and `α`, so also at the X-point `x = 0`, `α = ±π`. There it gives
  `b' = η J(1)`.
- On the separatrix `x = w cos(α/2)`, with `w² = 4 b / a`, let `D(α) = φ(x(α), α)`. Ohm's law gives
  `D'(α) = -2 b' cos(α/2) / (a w)`.
- Integration from `-π` to `π` gives `φ(0, π) - φ(0, -π) = -8 b' / (a w)`. The periodicity of `φ`
  makes the left side zero.

`rutherford_growth_deficit` in `NeoclassicalTearing` and `rutherford_growth_bootstrap` in
`BootstrapDeficit` have the same hypotheses and the same defect. The formula and its constant are
right.

Repair: assume Ohm's law and differentiability only for `Ω ≠ 1`, and periodicity only for `x ≠ 0`.
The proof uses the averages only for `Ω ≠ 1`, but it needs a new continuity argument. An example with
`b' ≠ 0` should be added, since its existence is expected but not proved.

### Resonance of a cold plasma

`Plasma/Waves/CutoffResonance`: `ColdPermittivity.tendsto_resonantRoot` assumes that `B` tends to a
positive limit while `A → 0`. For bounded `R`, `L` and `P` this cannot happen: where `A = 0`, one has
`B ≤ 0`. A numerical check with 100,000 random cases agrees. Both hybrid resonances are excluded.

Repair: assume `B₀ ≠ 0`. For `B₀ < 0` the finite and the resonant root change places.

### Free energy from a temperature gradient

`Plasma/DriftWaves/GyrokineticInjection`, with `IsGyrokineticSlab` from `GyrokineticFreeEnergy`. The
field `bounded` asks for a bound on `h` and `∂h/∂t` that is uniform in the velocity. The drive grows
like the kinetic energy.

- Multiply the equation by `∂ψ/∂y`, where `ψ` is the gyroaveraged potential, and integrate over the
  plane. All terms are at most of order `v∥`, except the drive, which is of order
  `κ_T v∥² ∫ (∂ψ/∂y)²`.
- So `∂φ/∂y = 0` and all fluxes vanish, if `κ_T ≠ 0`, `E` is the kinetic energy and the collision
  term grows more slowly than `v∥²`.

Repair: replace the uniform bound by a growth condition that the weight can integrate.

## 3. Hypotheses that are stronger than the text says

- **Bounded velocities.** `HasBoundedVelocities` (`KineticTheory/KineticEquation/MomentEquations`:72)
  uses one speed limit for all time. With a uniform electric field and no magnetic field this forces
  `f = 0`. It is not empty for confining fields. Eleven files use it. Repair: a bound near each time,
  or `HasDecayingVelocities`, for which `DecayingMomentEquations` already has the better proofs.
- **All of space.** `EnergyPrinciple`, `CrossHelicity`, `MagneticHelicity`, `NewcombEnergy` and
  `PfirschSchluter` speak of a box, a shell or a surface but assume the equations or the regularity
  everywhere. For `PfirschSchluter` this excludes every tokamak with external toroidal field coils.
- **All time.** `Fusion/ThermalStability`, `Transport/AmbipolarField`, `SurfaceBalance` and
  `HasegawaMimaConvergence` need solutions for all real times, including the past.
- **Energy principle.** For most trial displacements no solution with the given start exists, because
  the initial force must be tangent to the walls. The docstring says that existence is not proved,
  but it does not mention this condition.
- **Trapped fraction.** `IsSurfaceFieldStrength` (`Transport/BounceAveragedResponse`:130) takes any
  upper bound as `Bmax`. A uniform field with a larger `Bmax` then has trapped particles.
- **Ambipolarity.** `isIntrinsicallyAmbipolar_of_axisymmetric` assumes that the other torques vanish
  at each point. The overview says that only their surface average does.
- **Wave heating.** `hspread` in `Transport/WaveHeating` allows no absorption on a surface that the
  ray crosses both inward and outward.
- **X-points.** `IsDiverted` in `Equilibrium/BoundaryProblem` needs two continuous derivatives at the
  edge, which excludes a jump of the current density there.
- **Straight field lines.** `StraightFieldLine` assumes angles that are smooth on all of space.

### Texts that claim more than the statement

- `ChildLangmuir`: "the largest current density" is not proved.
- `BallooningStability`: "the plasma is stable" is proved for `θ₀ = 0` only.
- `SuydamCriterion`: the criterion is not linked to the three-dimensional energy.
- `LyapunovStability`: the equilibrium `max (G ε) 0` has a kink and is not itself a solution in the
  sense of `IsVlasovSolution`. The estimates are right.
- `IonTemperatureGradient`: the key result "no instability without unfavorable curvature" holds only
  for `k = 0`.
- `ResistiveInstability` and `HasegawaWakatani`: the phase is reversed in the prose. The potential
  lags behind the density.
- Waves in general: "growing wave" or "unstable" stands for a zero of a dispersion function. A lemma
  "a nonzero solution exists if and only if the function is zero" would correct each case.
  `LongitudinalFluid` shows the right form.
- `CovariantEquation`: the equivalence assumes that a clock for the proper time exists.
- `BouncePeriod`: "never reaches the maximum in finite time" is not proved, only that an integral
  diverges.

## 4. Formulas in real numbers

A real magnetic field, or a species given as `n m q T : ℝ`, was the reason for closing earlier pull
requests. By pattern match, 62 files have `B` as a real number, 23 have `ε₀` or `μ₀` as real, and 145
definitions in 80 files have four or more real arguments.

The most affected files are:

- `Plasma/Exhaust`, most of `Plasma/Fusion` and `Plasma/Sheath`;
- `SweetParker`, `MagneticIsland`, `HoopForce`, `TokamakOrbit`, `BananaOrbit`, `ToroidalPrecession`;
- `MagnetohydrodynamicWaves`, `InductiveResponse`, `MirrorInstability`, `DreicerField`,
  `RunawayElectrons`, `TwoPointModel`, `ImpurityTransport`, `CurrentDrive`.

I did not open these files myself: `HoopForce`, `TokamakOrbit`, `BananaOrbit`, `ToroidalPrecession`,
`ImpurityTransport`, `CurrentDrive` and most of `Fusion`.

A related gap is a formula next to the file that could prove it. `OhmsLaw` assumes the electron
momentum equation that `MomentumEquation` proves. By the batch report, `TwoPointModel` assumes what
`ParallelConduction` proves.

## 5. Common structures to settle first

The batch reports contain Lean sketches of these. None has been compiled.

- **Charged-particle motion.** Nine files use `IsNewtonianTrajectory`, the predicate from a closed
  pull request. Use `ChargedParticle.IsSolution` everywhere.
- **Kinetic equation.** One operator `vlasovOperator m F f` and one structure
  `IsKineticSolution m F C f`. The Vlasov equation is the case `C = 0`.
- **Magnetohydrodynamics.** Four structures repeat the same equations. Use one
  `MagnetohydrodynamicFlow extends FluidFlow 3`, with separate predicates for perfect conduction,
  the balance laws and the ideal case. Flux conservation then assumes only what it uses.
- **Landau operator.** The coefficient `κ` is a free real number. Define it from the charges, `ε₀`
  and the Coulomb logarithm, and define the operator itself as well as its weak form.
- **Cold plasma.** Species, a field vector and neutrality in one structure, with a dielectric tensor
  derived from the equation of motion.
- **Toroidal surfaces.** A doubly periodic position `X(Φ, θ, ζ)`, on which straight field lines,
  Boozer coordinates and the field strength are defined. Without it most of `MagneticSurface` and
  `Transport` has no object to refer to.
- **Tearing index.** `Δ'` is a free real number in the layer and island files. It needs a definition.
- **Cylindrical pinch.** One structure for `CylindricalPinch`, `BennettPinch` and `ScrewPinch`.

### Placement of the mathematics

- `ForMathlib` may import only `ForMathlib`, and each file must be used outside it. Files that import
  TauCeti cannot go there, and a copy in `PhyslibAlpha/Mathematics/TauCeti` does not help.
- No file uses `LiouvilleTransport`, `GalerkinBound`, `RationalTransport`, `TorusShear` or
  `SonineMoments`.
- Already upstream: parts of `Space/Integrals/Box`, `Derivatives/ContDiff`, `FieldsOfPotentials`, the
  Bessel functions of `BesselJ` section B, `MixedPartials`:82, and a weak Poisson equation close to
  `NewtonPotential`. Mathlib has `ContDiff.parametric_integral`.
- Submit each mathematics file with the physics file that uses it, not alone.
- An error function of about 150 lines and Dawson's integral of about 120 lines would open the most
  physics: collisions, Landau damping and the Weibel instability.

## 6. Suggested order of submission

The pending work on charged particles comes first: #2577, #2578, #2580 and the local branches. Then I
would keep two or three pull requests open at a time, from different fields. Line counts are
estimates.

**Start here.** These need merged files only, after the imports are adjusted.

1. Canonical momentum of a charged particle, about 150 lines, on `IsSolution`. The Lagrangian
   (170 lines) and the axisymmetric case follow.
2. Relative velocity of two Maxwellians, about 250 lines, then reactivity and reaction rate, about
   330 lines.
3. The kinetic equation in the form of section 5, about 200 lines. Decaying distributions and the
   moment equations follow.
4. The Landau operator with its conservation laws, about 350 lines. The H-theorem and the collisional
   equilibrium follow. See the decision on Ilin's library in section 7.
5. Langmuir waves in a fluid model, about 130 lines on `PlasmaSpecies`, or the two-stream
   instability, about 200 lines.
6. No varying potential in a periodic plasma (`StationaryPeriodic`), about 220 lines.

**Next, as series.**

7. Magnetohydrodynamics: the induction equation, the core structure, static equilibrium, stress and
   momentum, Alfvén's theorem, the virial theorem.
8. The Hasegawa–Mima equation with the needed part of `PeriodicPlane`, about 530 lines. Then
   Hasegawa–Wakatani and zonal flows. Five of the 21 READY files are here.
9. Equilibria, after 7: cylindrical pinch, Grad–Shafranov, Harris sheet, kinetic Harris sheet.
10. Vlasov–Maxwell and the stability of decreasing energy distributions, after 3 and Poynting's
    theorem. This is one of the strongest results in Alpha.
11. The initial-value problem of Landau, and after Dawson's integral the dielectric function and
    Landau damping.

**Later:** magnetic surfaces, neoclassical transport, tearing modes and islands, ideal stability.
They depend on the structures above.

**Not first, although one batch report says so:** `Electromagnetism/ThreeDimension/Energy`. The open
pull request #2237 by another author defines the energy density and the Poynting flux and proves the
same conservation law. Wait for it or build on it. Section D, on the persistence of the constraints,
is not in #2237.

## 7. Decisions for the author

- **`IsNewtonianTrajectory`:** give it up, or raise it on Zulip. I would give it up.
- **Kinetic equation:** agree on the form in section 5 before any further work on the 11 files that
  depend on the velocity bound.
- **Landau operator:** contact Ilin before the first pull request, because of the overlap.
- **#2237:** decide whether the field energy and helicity files should build on it.
- **Specialist topics:** quasisymmetry, omnigenity and tokamak transport may be too special for
  Physlib. Ask before preparing them.
- **Viscosity coefficients:** the numbering looks reversed against Braginskii and the NRL Formulary,
  where `η₂ = 4 η₁`. This is from memory. Please check page 37 of the Formulary.

### Merged files that differ from Alpha

Of the 34 merged files, 29 agree in every statement. These five differ:

- `KineticTheory/ThermalSpeed`: Alpha has the extra lemma `thermalSpeed_ofEnergy_sq`.
- `KineticTheory/VelocityDistribution/RelativeEntropy`: the entropy part is a separate file upstream.
- `Relativity/Special/ChargedParticle/EquationOfMotion`: Alpha has the extra
  `IsRelativisticTrajectoryOn`.
- `Relativity/Special/.../FourVelocity`: two more lemmas upstream.
- `SpaceAndTime/Space/Axisymmetric`: upstream defines axisymmetry by invariance under rotations,
  while Alpha uses the angular derivative. `AxisymmetricMomentum` and `AxisymmetricConfinement`
  depend on the old form.

### Mechanical points

Counts by pattern match over all of Alpha:

- 94 declarations with more than 50 lines, in 71 files.
- 574 lemma docstrings with more than one sentence, and 540 that repeat a formula.
- 20 declarations are `theorem`; each must be listed in `Theorems.txt`.
- 108 bibliography keys are not upstream, and 74 files have no reference.
- No `erw`, and no definition without a docstring.

## 8. Verdict for each file

For each file: value for Physlib from 1 to 5, then the work needed from 1 to 5. "Serious" is the
number of serious findings that concern the file. These are the judgments of the batch reviewers.

### ClassicalMechanics/ChargedParticle

- `CanonicalMomentum`: REVISE, value 5, work 2.
- `Lagrangian`: REVISE, value 5, work 3.
- `AxisymmetricConfinement`: REVISE, value 4, work 3, serious 1.
- `AxisymmetricMomentum`: REVISE, value 4, work 3, serious 1.
- `BounceActionInvariance`: REDESIGN, value 4, work 5.
- `BouncePeriod`: REDESIGN, value 3, work 4, serious 1.
- `MagneticMirror`: REDESIGN, value 3, work 4, serious 1.
- `UniformMagneticField`: MERGE, value 2, work 2.
- `Gyrofrequency`: MERGE, value 1, work 1.
- `TrajectoryCurve`: MERGE, value 1, work 1.
- `Trajectory`: HOLD, value 1, work 1.

### ClassicalMechanics/ChargedParticle/GuidingCenter

- `AdiabaticMoment`: REVISE, value 5, work 3.
- `Drifts`: REVISE, value 4, work 3.
- `Liouville`: REVISE, value 4, work 3.
- `PolarizationDrift`: REVISE, value 4, work 3.
- `StraightFieldDrift`: REVISE, value 4, work 4.
- `Basic`: REDESIGN, value 5, work 4, serious 1.
- `Gyroaverage`: REDESIGN, value 3, work 3, serious 1.

### ClassicalMechanics/NewtonianTrajectory

- `NewtonianSystem`: MERGE, value 1, work 1.
- `Basic`: HOLD, value 2, work 3.

### ClassicalMechanics/Pendulum/SimplePendulum

- `PeriodIntegral`: REVISE, value 4, work 3, serious 1.

### ClassicalMechanics/Scattering

- `CoulombOrbit`: REDESIGN, value 4, work 4, serious 1.
- `CoulombScattering`: MERGE, value 2, work 3.

### Electromagnetism/Kinematics

- `FieldsOfPotentials`: MERGE, value 1, work 1, serious 1.

### Electromagnetism/PointParticle/Radiation

- `Power`: REVISE, value 4, work 2, serious 1.
- `Reaction`: REVISE, value 3, work 2.
- `Decay`: REVISE, value 3, work 3.
- `Orbit`: REVISE, value 2, work 3.

### Electromagnetism/ThreeDimension

- `Energy`: READY, value 5, work 1. Sections A to C wait for #2237.
- `Momentum`: REVISE, value 4, work 2, serious 1.

### FluidDynamics/Magnetohydrodynamics

- `StaticEquilibrium`: READY, value 5, work 1.
- `VirialTheorem`: READY, value 4, work 1.
- `ParallelCurrent`: READY, value 3, work 1.
- `Basic`: REVISE, value 5, work 3, serious 1.
- `FluxFreezing`: REVISE, value 5, work 3.
- `ForceOperator`: REVISE, value 4, work 2, serious 1.
- `DisplacementEnergy`: REVISE, value 4, work 3.
- `MagneticHelicity`: REVISE, value 4, work 3, serious 1.
- `Resistive`: REVISE, value 4, work 3, serious 1.
- `EnergyPrinciple`: REVISE, value 4, work 4, serious 2.
- `RelaxedState`: REVISE, value 3, work 2.
- `CrossHelicity`: REVISE, value 3, work 3, serious 2.
- `ElsasserWaves`: REVISE, value 3, work 3, serious 1.
- `MagnetohydrodynamicWaves`: REDESIGN, value 4, work 4, serious 1.
- `InstabilityGrowth`: HOLD, value 1, work 4, serious 1.

### KineticTheory

- `ThermalGyroradius`: REDESIGN, value 2, work 2, serious 1.

### KineticTheory/KineticEquation

- `Basic`: REVISE, value 5, work 2, serious 1.
- `MomentEquations`: REVISE, value 5, work 3, serious 1.
- `DecayingVelocities`: REVISE, value 4, work 3.
- `LocalMaxwellian`: REVISE, value 4, work 3.
- `Casimir`: REVISE, value 3, work 3, serious 1.
- `PhaseFlow`: REDESIGN, value 4, work 3, serious 2.
- `PhaseMixingTorus`: REDESIGN, value 3, work 4, serious 1.
- `LorentzForce`: MERGE, value 4, work 2.
- `PhaseMixing`: MERGE, value 2, work 2, serious 1.
- `PhaseSpaceCoordinates`: HOLD, value 2, work 4, serious 1.
- `VelocityDiffusion`: HOLD, value 2, work 4, serious 1.

### KineticTheory/Maxwellian

- `RelativeVelocity`: REVISE, value 4, work 2.

### KineticTheory/RateCoefficient

- `Reactivity`: READY, value 4, work 1.
- `ReactionRate`: REVISE, value 4, work 2.
- `ReactivityBounds`: REVISE, value 3, work 3.

### Mathematics/ForMathlib

- `ParallelIncrementsFamily`: READY, value 4, work 1.
- `FlowCarriedField`: READY, value 4, work 2, serious 1.
- `FunctionalDependence`: READY, value 3, work 1.
- `HalfPlaneRealValues`: READY, value 3, work 1.
- `PeriodicPlaneWave`: READY, value 3, work 1.
- `VolterraDecay`: READY, value 3, work 1.
- `CauchyKernel`: READY, value 2, work 1.
- `ParametricIntegral`: REVISE, value 4, work 2, serious 1.
- `PeriodicPlane`: REVISE, value 4, work 2.
- `VolumePreservingFlow`: REVISE, value 4, work 2, serious 1.
- `CauchyIntegralFourier`: REVISE, value 4, work 3.
- `NewtonPotential`: REVISE, value 4, work 3, serious 2.
- `Bathtub`: REVISE, value 3, work 2, serious 1.
- `ForcedOscillator`: REVISE, value 3, work 2.
- `QuantitativeZero`: REVISE, value 3, work 2.
- `TorusTransport`: REVISE, value 3, work 2.
- `HalfLineFourier`: REVISE, value 3, work 3.
- `InverseSqrtIntegral`: REVISE, value 3, work 3.
- `VolterraResidues`: REVISE, value 3, work 3.
- `GaussianFourierMoments`: REVISE, value 2, work 2.
- `MixedPartials`: MERGE, value 4, work 1, serious 1.
- `ParallelIncrements`: MERGE, value 3, work 1.
- `SkewResponse`: MERGE, value 3, work 1.
- `PlaneRotationAverage`: MERGE, value 3, work 4, serious 1.
- `AbelTransform`: HOLD, value 3, work 2.
- `PeriodicPlaneCircleAverage`: HOLD, value 2, work 3.
- `PeriodicPlaneTruncation`: HOLD, value 2, work 3.
- `PiolaIdentity`: HOLD, value 2, work 3, serious 1.
- `RationalTransport`: HOLD, value 2, work 3, serious 1.
- `ClosedForm`: HOLD, value 2, work 5, serious 1.
- `HalfPlaneRootCount`: HOLD, value 2, work 5, serious 1.
- `TorusShear`: HOLD, value 2, work 5, serious 2.
- `TorusSmallDivisor`: HOLD, value 2, work 5, serious 1.
- `AbelSublevel`: HOLD, value 1, work 2.
- `AnalyticMaximum`: HOLD, value 1, work 2.
- `GalerkinBound`: HOLD, value 1, work 2, serious 1.
- `LiouvilleTransport`: HOLD, value 1, work 2, serious 1.
- `MomentRelaxation`: HOLD, value 1, work 2.
- `WeakGradient`: HOLD, value 1, work 3.

### Mathematics/SpecialFunctions

- `PlasmaDispersionBoundary`: READY, value 4, work 1.
- `PlasmaDispersionHalfLine`: READY, value 4, work 1.
- `PlasmaDispersionFunction`: REVISE, value 5, work 3, serious 1.
- `BesselJ`: REVISE, value 4, work 2, serious 1.
- `PlasmaDispersionAsymptotics`: REVISE, value 4, work 2.
- `PlasmaDispersionImaginary`: REVISE, value 4, work 2.
- `BesselJIntegral`: REVISE, value 4, work 3, serious 1.
- `PlasmaDispersionRoot`: REVISE, value 4, work 4.
- `BesselWeight`: REVISE, value 3, work 3, serious 1.
- `EllipticIntegral`: MERGE, value 3, work 1.
- `PlasmaDispersionSquare`: MERGE, value 3, work 1.
- `PlasmaDispersionSeries`: MERGE, value 2, work 1.
- `SoninePolynomial`: HOLD, value 3, work 3, serious 1.
- `SonineMoments`: HOLD, value 2, work 2, serious 1.
- `BesselJGaussian`: HOLD, value 2, work 3.
- `BesselWeightTransverse`: HOLD, value 2, work 3, serious 1.

### Plasma/Collisions

- `LandauTensor`: READY, value 4, work 1.
- `MaxwellianRigidity`: REVISE, value 5, work 2, serious 1.
- `EntropyProduction`: REVISE, value 5, work 3, serious 3.
- `LandauOperator`: REVISE, value 5, work 3, serious 2.
- `SpeciesExchange`: REVISE, value 5, work 4.
- `PitchAngleScattering`: REVISE, value 4, work 2, serious 1.
- `LinearizedLandau`: REVISE, value 4, work 3.
- `MaxwellianPotentials`: REVISE, value 4, work 4.
- `RosenbluthPotentials`: REVISE, value 4, work 4.
- `TrialFunctions`: REVISE, value 3, work 3.
- `DreicerField`: REDESIGN, value 3, work 4, serious 1.
- `RunawayElectrons`: REDESIGN, value 3, work 4, serious 1.
- `WeakCollisionInvariants`: HOLD, value 2, work 3.
- `SonineMatrix`: HOLD, value 2, work 4, serious 1.
- `SelfAdjointOperator`: HOLD, value 2, work 5.

### Plasma/DriftWaves

- `HasegawaMima`: READY, value 5, work 1.
- `HasegawaMimaDerivation`: READY, value 4, work 1.
- `HasegawaWakatani`: READY, value 4, work 1, serious 1.
- `ResistiveInstability`: READY, value 4, work 1, serious 1.
- `ZonalFlow`: READY, value 4, work 1.
- `DiamagneticFlow`: REVISE, value 4, work 2.
- `HasegawaMimaConvergence`: REVISE, value 4, work 3, serious 1.
- `HasegawaMimaTruncation`: REVISE, value 3, work 2.
- `DriftWaveDispersion`: REDESIGN, value 4, work 3.
- `ShearedFlow`: REDESIGN, value 3, work 2, serious 1.
- `HasegawaMimaComparison`: REDESIGN, value 3, work 3.
- `GyrokineticInjection`: REDESIGN, value 3, work 5, serious 1.
- `ModeTransfer`: REDESIGN, value 2, work 3, serious 1.
- `FreeEnergyInjection`: MERGE, value 2, work 2.
- `IonTemperatureGradient`: HOLD, value 2, work 4, serious 1.
- `TrappedElectronMode`: HOLD, value 2, work 4.

### Plasma/Electrostatics

- `DebyeShielding`: REVISE, value 4, work 2.

### Plasma/Equilibrium

- `CylindricalPinch`: REVISE, value 5, work 2.
- `GradShafranov`: REVISE, value 5, work 2, serious 1.
- `KineticHarrisSheet`: REVISE, value 5, work 2.
- `FluxFunction`: REVISE, value 4, work 2, serious 1.
- `HarrisSheet`: REVISE, value 4, work 2.
- `RingInductance`: REVISE, value 4, work 2.
- `ShafranovShift`: REVISE, value 4, work 3.
- `BoundaryProblem`: REVISE, value 3, work 3, serious 2.
- `GradShafranovVariational`: REVISE, value 3, work 3, serious 1.
- `BennettPinch`: REDESIGN, value 4, work 3, serious 1.
- `HoopForce`: REDESIGN, value 3, work 4, serious 1.
- `PlasmaBeta`: MERGE, value 3, work 1.

### Plasma/Exhaust

- `FluxTube`: REDESIGN, value 2, work 4, serious 1.
- `TwoPointModel`: REDESIGN, value 2, work 4, serious 1.
- `ParallelConduction`: MERGE, value 2, work 2, serious 1.

### Plasma/FluidModel

- `Induction`: REVISE, value 5, work 2.
- `MomentumEquation`: REVISE, value 5, work 3, serious 1.
- `TotalMomentum`: REVISE, value 4, work 3, serious 1.
- `PressureEquation`: REVISE, value 4, work 4, serious 1.
- `Closures`: REVISE, value 3, work 3, serious 1.
- `OhmsLaw`: REDESIGN, value 4, work 3, serious 1.
- `ConvectiveDerivative`: MERGE, value 1, work 2.

### Plasma/Fusion

- `LawsonCriterion`: REVISE, value 4, work 2.
- `FuelMixture`: REDESIGN, value 3, work 2.
- `SlowingDown`: REDESIGN, value 3, work 3.
- `FastIonDrag`: REDESIGN, value 3, work 4.
- `FastIonCollisions`: HOLD, value 3, work 4.
- `FuelCycle`: HOLD, value 2, work 3.
- `PressureLimit`: HOLD, value 2, work 3.
- `ThermalStability`: HOLD, value 2, work 3, serious 1.
- `BurnStability`: HOLD, value 2, work 4.
- `PowerBalance`: HOLD, value 1, work 3.
- `PulsedBurn`: HOLD, value 1, work 3.

### Plasma/KineticEquation

- `VlasovMaxwell`: REVISE, value 5, work 3, serious 1.
- `LyapunovStability`: REVISE, value 5, work 4, serious 2.
- `StationaryPeriodic`: REVISE, value 4, work 2.
- `VlasovPoisson`: REVISE, value 4, work 2.
- `PeriodicEnergy`: REVISE, value 4, work 3, serious 1.
- `EnergyCasimir`: REVISE, value 3, work 3.
- `DriftKinetic`: REDESIGN, value 4, work 5, serious 1.
- `AvailableEnergy`: REDESIGN, value 3, work 3, serious 1.
- `GyrokineticFreeEnergy`: REDESIGN, value 3, work 5, serious 2.
- `DecayingMomentEquations`: MERGE, value 4, work 2, serious 1.
- `AngularMomentum`: MERGE, value 3, work 2, serious 1.
- `QuasilinearDiffusion`: HOLD, value 2, work 3, serious 1.
- `GyrokineticPolarization`: HOLD, value 2, work 4, serious 1.
- `QuasilinearRelaxation`: HOLD, value 2, work 4, serious 1.
- `TrappedParticles`: HOLD, value 2, work 4.
- `SinusoidalWell`: HOLD, value 1, work 4.

### Plasma/MagneticSurface

- `SurfaceDivergence`: REVISE, value 5, work 3, serious 1.
- `SurfaceAverage`: REVISE, value 4, work 2.
- `SurfaceVolume`: REVISE, value 4, work 2, serious 1.
- `ClebschChart`: REVISE, value 4, work 3.
- `Quasisymmetry`: REVISE, value 3, work 2.
- `ResonantCurrent`: REVISE, value 3, work 2.
- `Omnigenity`: REVISE, value 3, work 3, serious 1.
- `QuasisymmetryConditions`: REVISE, value 3, work 3, serious 2.
- `QuasisymmetryConverse`: REVISE, value 3, work 4, serious 1.
- `FieldLineHamiltonian`: REDESIGN, value 4, work 4, serious 1.
- `StraightFieldLine`: REDESIGN, value 4, work 4, serious 1.
- `BoozerCoordinates`: REDESIGN, value 3, work 4, serious 1.
- `SafetyFactor`: REDESIGN, value 3, work 4, serious 1.
- `BounceDrift`: REDESIGN, value 3, work 5, serious 1.
- `BoozerSurfaceDependence`: MERGE, value 2, work 3, serious 1.
- `ResonantSource`: MERGE, value 1, work 1.
- `AnalyticOmnigenity`: HOLD, value 3, work 4, serious 1.
- `OmnigenousExample`: HOLD, value 2, work 2.

### Plasma/Magnetohydrodynamics

- `Reduced`: READY, value 4, work 1.
- `NewcombEnergy`: REVISE, value 5, work 4, serious 2.
- `DoubleAdiabatic`: REVISE, value 4, work 2.
- `ReducedEnergy`: REVISE, value 4, work 2.
- `SuydamCriterion`: REVISE, value 4, work 3, serious 2.
- `Ballooning`: REVISE, value 3, work 2, serious 1.
- `BallooningStability`: REVISE, value 3, work 3, serious 1.
- `BallooningTransform`: REVISE, value 3, work 3.
- `KinkOrdering`: REVISE, value 3, work 3, serious 1.
- `ReducedOrdering`: REVISE, value 3, work 3, serious 1.
- `SuydamMarginal`: REVISE, value 3, work 3, serious 1.
- `ExternalKink`: REDESIGN, value 4, work 3, serious 2.
- `BallooningEquation`: REDESIGN, value 3, work 4, serious 2.

### Plasma/ParticleMotion

- `GuidingCenterFlux`: REVISE, value 4, work 2, serious 1.
- `BananaOrbit`: REDESIGN, value 4, work 4, serious 1.
- `BoozerGuidingCenter`: REDESIGN, value 4, work 4, serious 1.
- `TokamakOrbit`: REDESIGN, value 3, work 3, serious 1.
- `ToroidalPrecession`: REDESIGN, value 3, work 4, serious 1.
- `OrbitResonance`: REDESIGN, value 2, work 3, serious 1.

### Plasma/Reconnection

- `HarrisTearing`: REVISE, value 4, work 2, serious 1.
- `OuterEquation`: REVISE, value 4, work 2.
- `ResistiveLayer`: REVISE, value 4, work 3, serious 2.
- `RutherfordIsland`: REVISE, value 4, work 4, serious 2.
- `CylindricalOuterEquation`: REVISE, value 3, work 2.
- `CylindricalTearingIndex`: REVISE, value 3, work 3, serious 2.
- `TearingIndex`: REVISE, value 3, work 3, serious 1.
- `MagneticIsland`: REDESIGN, value 3, work 3, serious 1.
- `NeoclassicalTearing`: REDESIGN, value 2, work 3, serious 3.
- `BootstrapDeficit`: HOLD, value 2, work 4, serious 2.
- `SweetParker`: HOLD, value 2, work 4, serious 1.
- `IslandOverlap`: HOLD, value 1, work 3.

### Plasma/Sheath

- `FloatingWall`: REVISE, value 3, work 2.
- `BohmCriterion`: REDESIGN, value 4, work 3, serious 2.
- `ChildLangmuir`: REDESIGN, value 4, work 3, serious 1.
- `KineticEntry`: REDESIGN, value 4, work 3, serious 1.
- `SheathProfile`: REDESIGN, value 4, work 3, serious 1.
- `WarmFluidEntry`: HOLD, value 2, work 4, serious 1.

### Plasma/Species

- `PlasmaFrequency`: UPSTREAM, value 1, work 1.

### Plasma/Transport

- `LorentzConductivity`: REVISE, value 5, work 2.
- `IntrinsicAmbipolarity`: REVISE, value 4, work 2, serious 1.
- `Reciprocity`: REVISE, value 4, work 2.
- `ViscosityCoefficients`: REVISE, value 4, work 2.
- `PfirschSchluter`: REVISE, value 4, work 3, serious 2.
- `SurfaceBalance`: REVISE, value 4, work 3, serious 2.
- `BounceAveragedResponse`: REVISE, value 4, work 4, serious 2.
- `AmbipolarField`: REVISE, value 3, work 2, serious 1.
- `RadialBalance`: REVISE, value 3, work 2.
- `BananaDiffusion`: REVISE, value 3, work 3, serious 2.
- `CircularTrappedFraction`: REVISE, value 3, work 3.
- `PlateauRegime`: REVISE, value 3, work 3, serious 1.
- `BananaCurrent`: REVISE, value 3, work 4, serious 2.
- `MomentProjection`: REVISE, value 3, work 4, serious 1.
- `DragDiffusion`: REDESIGN, value 4, work 2.
- `PairCollisionTransport`: REDESIGN, value 4, work 3, serious 1.
- `BeamScattering`: REDESIGN, value 3, work 3.
- `WarePinch`: REDESIGN, value 3, work 3.
- `CurrentDiffusion`: REDESIGN, value 3, work 4, serious 1.
- `CurrentDrive`: REDESIGN, value 2, work 3, serious 1.
- `TrappedFraction`: MERGE, value 3, work 2.
- `ImpurityEquilibrium`: MERGE, value 2, work 2, serious 1.
- `BananaRegime`: MERGE, value 1, work 1.
- `ThirteenMoment`: HOLD, value 4, work 5.
- `StochasticField`: HOLD, value 2, work 2, serious 1.
- `BootstrapCurrent`: HOLD, value 2, work 3, serious 1.
- `PfirschSchluterRegime`: HOLD, value 2, work 3, serious 1.
- `WaveHeating`: HOLD, value 2, work 3, serious 1.
- `ImpurityTransport`: HOLD, value 2, work 4, serious 1.
- `RippleTransport`: HOLD, value 2, work 4.
- `ConfinementScaling`: HOLD, value 1, work 3.
- `RadiallyLocal`: HOLD, value 1, work 3.
- `SurfaceFluxes`: HOLD, value 1, work 3.

### Plasma/Waves

- `LandauDielectric`: REVISE, value 5, work 2, serious 2.
- `LandauInitialValue`: REVISE, value 5, work 2.
- `LandauAsymptotics`: REVISE, value 5, work 3.
- `LandauDamping`: REVISE, value 5, work 3, serious 1.
- `PenroseCriterion`: REVISE, value 5, work 3, serious 1.
- `WeibelInstability`: REVISE, value 5, work 3, serious 1.
- `AppletonHartree`: REVISE, value 4, work 2.
- `ColdStreams`: REVISE, value 4, work 2, serious 1.
- `LongitudinalFluid`: REVISE, value 4, work 2.
- `BernsteinSpectrum`: REVISE, value 4, work 3, serious 1.
- `ElectrostaticStability`: REVISE, value 4, work 3.
- `EnergyDensity`: REVISE, value 4, work 3.
- `DoubleAdiabaticLinearization`: REVISE, value 4, work 4.
- `RelativisticResonance`: REVISE, value 3, work 2.
- `CyclotronResonance`: REVISE, value 3, work 3.
- `DoubleAdiabaticWaves`: REVISE, value 3, work 3, serious 1.
- `FrequencyLimits`: REVISE, value 3, work 3, serious 1.
- `PenroseRootCount`: REVISE, value 3, work 4, serious 2.
- `ColdPlasma`: REDESIGN, value 5, work 4, serious 2.
- `BernsteinModes`: REDESIGN, value 4, work 5, serious 2.
- `MirrorInstability`: REDESIGN, value 4, work 5, serious 2.
- `CutoffResonance`: REDESIGN, value 3, work 3, serious 1.
- `InductiveResponse`: REDESIGN, value 3, work 4, serious 1.
- `HelicalOrbitResponse`: REDESIGN, value 3, work 5, serious 1.
- `ColdResponse`: MERGE, value 5, work 3, serious 1.
- `WeibelSpectrum`: MERGE, value 4, work 2, serious 1.
- `WaveEnergy`: MERGE, value 3, work 2, serious 1.
- `DispersiveAlfven`: HOLD, value 2, work 4, serious 1.

### Relativity/Special/ChargedParticle

- `CovariantEquation`: REVISE, value 5, work 3, serious 1.
- `UniformMagneticField`: REVISE, value 4, work 3, serious 1.

### SpaceAndTime/Space

- `AxisymmetricMap`: REVISE, value 3, work 3.

### SpaceAndTime/Space/Derivatives

- `ContDiff`: MERGE, value 2, work 1, serious 1.

### SpaceAndTime/Space/Integrals

- `Box`: MERGE, value 3, work 3, serious 1.

### SpaceAndTime/TimeAndSpace

- `BoxEvolution`: REVISE, value 3, work 3.
