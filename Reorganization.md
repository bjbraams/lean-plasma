# Reorganization by Physlib area

*Of 17 December 2026. The decisions of Section 2 were approved as proposed.*

Progress: steps 1 (charged-particle mechanics, with the pendulum integral), 2 (space and time),
3 (electromagnetism), 4 (fluid dynamics) and 5 (relativistic motion and radiation) of Section 5
are done. In step 5 the modules kept their declarations and moved to the namespace
`ClassicalMechanics.ChargedParticle`; `FourVelocity` joined the relativistic motion. The placement
of the relativistic motion in `Relativity/Special/ChargedParticle/` was confirmed by Joseph
Tooby-Smith on 2026-12-17. The placement of the radiation has not been discussed upstream. In step 3 the definition `screenedPotential` and
its radial equation moved from `Electrostatics/DebyeShielding` to
`Electromagnetism/PointParticle/ScreenedPotential/Basic`, and `ScreenedPointCharge` became
`ScreenedPotential/Distribution`. In step 4 `ConvectiveDerivative` kept `convectiveDeriv` for a
velocity field alone, with the general rules in the new `FluidDynamics/FluidFlow/MaterialDerivative`
and `FluidDynamics/FluidFlow/AdiabaticLaw`, and the modules in `FluidDynamics/Magnetohydrodynamics/`
were then written with material derivatives only;
and `IsTangentToBox` moved to `SpaceAndTime/Space/Integrals/Box`. Afterwards `Equilibrium/Basic`
became `FluidDynamics/Magnetohydrodynamics/StaticEquilibrium`, and `ForceOperator`,
`DisplacementEnergy`, `EnergyPrinciple` and `InstabilityGrowth` followed it to
`FluidDynamics/Magnetohydrodynamics/`.

On 19 December 2026 the directory `Plasma/` was renamed to `Alpha/`, so that the local layout is that
of `PhyslibAlpha/`. The areas of Physlib and `KineticTheory` are directly in `Alpha/`, and the
directories of Section 4 moved to `Alpha/Plasma/`. The namespace `Plasma.KineticTheory` became
`KineticTheory`. The name `PhyslibAlpha` itself cannot be used, because the Physlib package provides a
library of that name. The tables of Section 3 describe the earlier moves. Their new paths are now
relative to `Alpha/`, and their old paths to the former `Plasma/`.

Afterwards the abbreviation `Plasma.Species` was removed. A species is a
`ClassicalMechanics.ChargedParticle`, and the properties of a species, such as `plasmaFrequency`, are
declared in that namespace, also by modules in `Alpha/Plasma/`. The general kinetic equation moved
from `Plasma/KineticEquation/` to `KineticTheory/KineticEquation/` (Section 3.8), and
`MagnetohydrodynamicWaves`, `VirialTheorem` and `ParallelCurrent` moved to
`FluidDynamics/Magnetohydrodynamics/` under the namespace `FluidDynamics`. `ClassicalMechanics`,
`Relativity` and `KineticTheory` do not import `Plasma`. `FluidDynamics/Magnetohydrodynamics/Basic`
does so for `Plasma/FluidModel/Induction`.

The separate library `ForMathlib` was then merged into `Alpha/`. The Bessel functions, the plasma
dispersion function and `SoninePolynomial` are in `Mathematics/SpecialFunctions/`, the other modules
in `Mathematics/ForMathlib/`, with unchanged file names.

The following definitions and modules moved last.

| From | To | Namespace |
|---|---|---|
| `AxisymmetricMomentum` (`angularDeriv`, `IsAxisymmetricScalar`, `IsAxisymmetricVector`, `axialMoment`) | `SpaceAndTime/Space/Axisymmetric` | `Space` |
| `BoxEvolution` (`contDiff_space_curl`, `contDiff_space_div`) | `SpaceAndTime/Space/Derivatives/ContDiff` (`contDiff_curl`, `contDiff_div`) | `Space` |
| `ToroidalPrecession` (`completeEllipticE`) | `Mathematics/SpecialFunctions/EllipticIntegral` | `Real` |
| `KineticTheory/VelocityDistribution/SonineMoments` | `Mathematics/SpecialFunctions/SonineMoments` | none |
| `CanonicalMomentum` (`electricFieldOfPotentials`, `magneticFieldOfPotential`) | `Electromagnetism/Kinematics/FieldsOfPotentials` | `Electromagnetism` |
| `Plasma/Collisions/CoulombScattering`, `CoulombOrbit` | `ClassicalMechanics/Scattering/` | `ClassicalMechanics` |

## 1. Principles

- Code that extends an object Physlib already has goes beside that object. Its local path mirrors
  the Physlib path below `Alpha/`, and it uses the namespace of the Physlib object, as
  `VectorCalculus/CrossProduct` (namespace `Space`) and `Thermodynamics/Temperature/OfEnergy`
  (namespace `Temperature`) already do. The lakefile is unchanged: all modules stay in one library,
  now `Alpha`.
- Code without such an object stays in `Alpha/Plasma/` under the namespace `Plasma`. Upstream it
  would form a new area `PhyslibAlpha/Plasma/`.
- So a local path `Alpha/A/B.lean` corresponds upstream to `PhyslibAlpha/A/B.lean`, where `A` is a
  Physlib area (`ClassicalMechanics`, `Electromagnetism`, `FluidDynamics`, `Relativity`,
  `SpaceAndTime`, `Thermodynamics`, `Units`), `KineticTheory` or `Plasma`.
- A move is not finished until the module builds on the Physlib definitions listed in the last
  column. This is the point of the advice from the Physlib maintainers.

## 2. Decisions needed

1. **`Species` and `ChargedParticle`.** `Plasma.Species` has exactly the fields of
   `ClassicalMechanics.ChargedParticle` of PR #2379 (`mass`, `charge`, `mass_pos`), and its charge
   conjugate is the same. Proposal: add local copies of the six PR files under
   `Alpha/ClassicalMechanics/ChargedParticle/` with the PR's names, and make
   `abbrev Plasma.Species := ClassicalMechanics.ChargedParticle`. Dot notation on `s : Species`
   still finds `Species.thermalSpeed` and the like, so the plasma modules keep their statements.
   When the pinned Physlib contains the merged PR, the local copies are deleted (they would clash).
   The abbreviation was removed on 19 December 2026.
2. **Magnetohydrodynamics.** Physlib has `FluidDynamics` (`FluidFlow`, `CauchyFlow`) but no MHD.
   Proposal: the general theory goes to `FluidDynamics/Magnetohydrodynamics/` (namespace
   `FluidDynamics`), the stability theory of particular configurations stays in
   `Alpha/Plasma/Magnetohydrodynamics/`. The alternative is to keep all of it in `Alpha/Plasma/`.
3. **Relativistic motion and radiation.** Proposal: relativistic motion to
   `Relativity/Special/ChargedParticle/`, the radiation of an accelerated charge to
   `Electromagnetism/PointParticle/Radiation/`. Both areas in Physlib are thin, so this is the
   least certain placement. Asking the maintainers before moving it would be prudent.

## 3. Modules that move

New paths are relative to `Alpha/`. "Build on" names the Physlib definitions the module should use;
"already" means it does.

### 3.1. Charged-particle mechanics

Namespace `ClassicalMechanics.ChargedParticle`, upstream `PhyslibAlpha/ClassicalMechanics/ChargedParticle/`.

| Current module | New module | Build on |
|---|---|---|
| `Species/Basic` (structure, charge conjugate) | `ClassicalMechanics/ChargedParticle/Basic` | PR #2379 `Basic` |
| `ParticleMotion/Basic` (`lorentzForce`) | `…/ChargedParticle/LorentzForce` | PR #2379, `ElectricField`, `MagneticField` |
| `ParticleMotion/Basic` (`IsTrajectory`) | `…/ChargedParticle/EquationOfMotion` | PR #2379 `IsSolution` replaces `IsTrajectory` |
| `ParticleMotion/Basic` (energies) | `…/ChargedParticle/KineticEnergy`, `Energy`, `Momentum` | PR #2379 |
| `Species/Gyrofrequency` | `…/ChargedParticle/Gyrofrequency` | second contribution |
| `ParticleMotion/UniformField` | `…/ChargedParticle/UniformMagneticField` | second contribution |
| `ParticleMotion/NewtonianSystem` | `…/ChargedParticle/NewtonianSystem` | already `PointParticle.NewtonianSystem` |
| `ParticleMotion/TrajectoryCurve` | `…/ChargedParticle/TrajectoryCurve` | `ClassicalMechanics.PointParticle` |
| `ParticleMotion/Lagrangian` | `…/ChargedParticle/Lagrangian` | `ClassicalMechanics.Lagrangian`, `Electromagnetism.Kinematics.EMPotential` |
| `ParticleMotion/CanonicalMomentum` | `…/ChargedParticle/CanonicalMomentum` | already `MagneticField`; `HamiltonianMechanics` |
| `ParticleMotion/AxisymmetricMomentum` | `…/ChargedParticle/AxisymmetricMomentum` | `CanonicalMomentum` |
| `ParticleMotion/AxisymmetricConfinement` | `…/ChargedParticle/AxisymmetricConfinement` | as above |
| `ParticleMotion/PolarizationDrift` | `…/ChargedParticle/GuidingCenter/PolarizationDrift` | `EquationOfMotion` |
| `ParticleMotion/StraightFieldDrift` | `…/ChargedParticle/GuidingCenter/StraightFieldDrift` | `EquationOfMotion` |
| `ParticleMotion/GuidingCenter` | `…/ChargedParticle/GuidingCenter/Basic` | `EquationOfMotion` |
| `ParticleMotion/GuidingCenterDrifts` | `…/ChargedParticle/GuidingCenter/Drifts` | `GuidingCenter/Basic` |
| `ParticleMotion/GuidingCenterLiouville` | `…/ChargedParticle/GuidingCenter/Liouville` | `PhaseSpace` if usable |
| `ParticleMotion/AdiabaticMoment` | `…/ChargedParticle/GuidingCenter/AdiabaticMoment` | `GuidingCenter/Basic` |
| `ParticleMotion/Gyroaverage` | `…/ChargedParticle/GuidingCenter/Gyroaverage` | none |
| `ParticleMotion/MagneticMirror` | `…/ChargedParticle/MagneticMirror` | `GuidingCenter/AdiabaticMoment` |
| `ParticleMotion/BouncePeriod` | `…/ChargedParticle/BouncePeriod` | `MagneticMirror` |
| `ParticleMotion/BounceActionInvariance` | `…/ChargedParticle/BounceActionInvariance` | `BouncePeriod` |
| `ParticleMotion/PendulumIntegral` | `ClassicalMechanics/Pendulum/SimplePendulum/PeriodIntegral` | compare `SimplePendulum.PeriodFormula`, already `EllipticIntegral` |

### 3.2. Relativistic motion and radiation (decision 3)

| Current module | New module | Build on |
|---|---|---|
| `ParticleMotion/Relativistic/Momentum` | `Relativity/Special/ChargedParticle/Momentum` | already `LorentzGroup.Boosts`, `SpeedOfLight`; `ProperTime` |
| `ParticleMotion/Relativistic/Trajectory` | `Relativity/Special/ChargedParticle/EquationOfMotion` | `Momentum`, `lorentzForce` |
| `ParticleMotion/Relativistic/LongitudinalBoost` | `Relativity/Special/ChargedParticle/BoostedMomentum` | `LorentzGroup.Boosts` |
| `ParticleMotion/Relativistic/UniformMagneticField` | `Relativity/Special/ChargedParticle/UniformMagneticField` | `Gyrofrequency` |
| `ParticleMotion/Relativistic/RadiatedPower` | `Electromagnetism/PointParticle/Radiation/Power` | already `FreeSpace` |
| `ParticleMotion/Relativistic/RadiationReaction` | `Electromagnetism/PointParticle/Radiation/Reaction` | `Radiation/Power` |
| `ParticleMotion/Relativistic/RadiatingOrbit` | `Electromagnetism/PointParticle/Radiation/Orbit` | as above |
| `ParticleMotion/Relativistic/RadiativeDecay` | `Electromagnetism/PointParticle/Radiation/Decay` | as above |

### 3.3. Electromagnetism

Namespace `Electromagnetism`.

| Current module | New module | Build on |
|---|---|---|
| `ElectromagneticField/Energy` | `Electromagnetism/ThreeDimension/Energy` | already Alpha `BoxChargeConservation`; `ThreeDimension.MaxwellEquations` |
| `ElectromagneticField/Momentum` | `Electromagnetism/ThreeDimension/Momentum` | as above |
| `Electrostatics/ScreenedPointCharge` | `Electromagnetism/PointParticle/ScreenedPotential` | already `Space.DistOfFunction`; `PointParticle.ThreeDimension` |

### 3.4. Fluid dynamics (decision 2)

Namespace `FluidDynamics`.

| Current module | New module | Build on |
|---|---|---|
| `FluidModel/ConvectiveDerivative` | `FluidDynamics/FluidFlow/AdiabaticLaw` | replace `convectiveDeriv` by `FluidFlow.materialDerivative` |
| `Magnetohydrodynamics/Basic` | `FluidDynamics/Magnetohydrodynamics/Basic` | state `IsIdealMHD` for a `FluidFlow 3` |
| `Magnetohydrodynamics/Resistive` | `FluidDynamics/Magnetohydrodynamics/Resistive` | already `CauchyFlow` |
| `Magnetohydrodynamics/FluxFreezing` | `FluidDynamics/Magnetohydrodynamics/FluxFreezing` | `FluidFlow` |
| `Magnetohydrodynamics/CrossHelicity` | `FluidDynamics/Magnetohydrodynamics/CrossHelicity` | `FluidFlow` |
| `Magnetohydrodynamics/MagneticHelicity` | `FluidDynamics/Magnetohydrodynamics/MagneticHelicity` | `Electromagnetism.Kinematics.VectorPotential` |
| `Magnetohydrodynamics/ElsasserWaves` | `FluidDynamics/Magnetohydrodynamics/ElsasserWaves` | `FluidFlow.Incompressible` |
| `Magnetohydrodynamics/RelaxedState` | `FluidDynamics/Magnetohydrodynamics/RelaxedState` | `MagneticHelicity` |
| `Magnetohydrodynamics/ForceOperator` | `FluidDynamics/Magnetohydrodynamics/ForceOperator` | `Basic` |
| `Magnetohydrodynamics/DisplacementEnergy` | `FluidDynamics/Magnetohydrodynamics/DisplacementEnergy` | `ForceOperator` |
| `Magnetohydrodynamics/EnergyPrinciple` | `FluidDynamics/Magnetohydrodynamics/EnergyPrinciple` | `DisplacementEnergy` |
| `Magnetohydrodynamics/InstabilityGrowth` | `FluidDynamics/Magnetohydrodynamics/InstabilityGrowth` | `EnergyPrinciple` |

### 3.5. Space and time

Namespaces `Space` and `Time`. Upstream these become additions to existing Physlib files where
the form matches, as Development.md, Section 8, already plans.

| Current module | New module | Upstream target |
|---|---|---|
| `VectorCalculus/CrossProduct` | `SpaceAndTime/Space/CrossProduct` | `Space/CrossProduct`, `Space/Derivatives/Curl`, `Div` |
| `VectorCalculus/TimeDerivative` | `SpaceAndTime/Time/Derivatives` | `Time/Derivatives` |
| `VectorCalculus/FixedTime` | `SpaceAndTime/TimeAndSpace/FixedTime` | `TimeAndSpace` |
| `VectorCalculus/BoxIntegral` | `SpaceAndTime/Space/Integrals/Box` | `Space/Integrals` |
| `VectorCalculus/BoxEvolution` | `SpaceAndTime/TimeAndSpace/BoxEvolution` | `TimeAndSpace` |
| `VectorCalculus/Cylindrical` | `SpaceAndTime/Space/Cylindrical` | new file |
| `VectorCalculus/AxisymmetricMap` | `SpaceAndTime/Space/AxisymmetricMap` | new file |
| `VectorCalculus/FieldLineCurvature` | `SpaceAndTime/Space/FieldLineCurvature` | new file |

### 3.6. Already placed

`Thermodynamics/Temperature/OfEnergy` and `Units/WithDim/Energy`, moved on 17 December 2026.

### 3.7. Kinetic theory

Namespace `KineticTheory`, proposed upstream `PhyslibAlpha/KineticTheory/` beside
`StatisticalMechanics`. Moved on 18 December 2026. The modules take a plain mass `m : ℝ` instead
of a species, and plasma modules pass `s.mass`.

| Current module | New module | Build on |
|---|---|---|
| `Species/ThermalSpeed` (thermal speed) | `KineticTheory/ThermalSpeed` | `Temperature`, `BoltzmannConstant` |
| `Species/ThermalSpeed` (thermal gyroradius) | `Species/ThermalGyroradius` | stays, needs the charge |
| `VelocityDistribution/Moments` (type, density, mean velocity) | `KineticTheory/VelocityDistribution/Basic` | none |
| `VelocityDistribution/Moments` | `KineticTheory/VelocityDistribution/Moments` | `VelocityDistribution/Basic` |
| `VelocityDistribution/Gaussian` | `KineticTheory/VelocityDistribution/Gaussian` | Mathlib `gaussianReal` |
| `VelocityDistribution/RelativeEntropy` | `KineticTheory/VelocityDistribution/RelativeEntropy` | Mathlib `klFun` |
| `VelocityDistribution/SonineMoments` | `KineticTheory/VelocityDistribution/SonineMoments` | none |
| `VelocityDistribution/Maxwellian` | `KineticTheory/Maxwellian/Basic` | `Gaussian` |
| `VelocityDistribution/Maxwellian` (bi-Maxwellian) | `KineticTheory/Maxwellian/BiMaxwellian` | `Maxwellian/Basic` |
| new | `KineticTheory/Maxwellian/VelocityEnsemble` | `CanonicalEnsemble` |
| `VelocityDistribution/RelativeVelocity` | `KineticTheory/Maxwellian/RelativeVelocity` | `Maxwellian/Basic` |
| `VelocityDistribution/SpeedMoments` | `KineticTheory/Maxwellian/SpeedMoments` | `Maxwellian/Basic` |

### 3.8. The kinetic equation

From `Plasma/KineticEquation/` to `KineticTheory/KineticEquation/`, moved on 19 December 2026 with
unchanged file names: `Basic`, `PhaseFlow`, `MomentEquations`, `Casimir`, `DecayingVelocities`,
`LocalMaxwellian`, `VelocityDiffusion`, `PhaseMixing`, `PhaseMixingTorus` and
`PhaseSpaceCoordinates`. Definitions that concern a particle, such as `kineticDeriv` and
`IsVlasovSolution`, are in the namespace `ClassicalMechanics.ChargedParticle`, the others in
`KineticTheory`. The self-consistent systems (Vlasov–Maxwell, Vlasov–Poisson) with the modules that
build on them, and the drift-kinetic, gyrokinetic and quasilinear models, stay in `Plasma/`.

## 4. Directories that stay in `Alpha/Plasma/`

Namespace `Plasma`, upstream `PhyslibAlpha/Plasma/`.

| Directory | Modules | Build on |
|---|---|---|
| `Species` (`ThermalGyroradius`, `PlasmaFrequency`) | 2 | `ChargedParticle` |
| `ParticleMotion` (banana, tokamak and toroidal orbits, Boozer guiding centers, orbit resonance, guiding-center flux) | 6 | `ChargedParticle/GuidingCenter`, `MagneticSurface` |
| `Magnetohydrodynamics` (ballooning, kink, Suydam, Newcomb, reduced MHD, double-adiabatic) | 13 | `FluidDynamics/Magnetohydrodynamics` |
| `FluidModel` (species fluids, closures, Ohm's law, induction) | 6 | `FluidFlow` for each species fluid |
| `Electrostatics/DebyeShielding` | 1 | `ScreenedPotential` |
| `Collisions`, `DriftWaves`, `Equilibrium`, `Exhaust`, `Fusion`, `KineticEquation`, `MagneticSurface`, `Reconnection`, `Sheath`, `Transport`, `Waves` | 173 | unchanged; use the moved modules |

## 5. Order of work

1. Charged-particle mechanics (3.1) with decision 1, starting with the files of PR #2379 and the
   second contribution. This aligns the local code with what is under review.
2. Space and time (3.5), since everything else imports it.
3. Electromagnetism (3.3), then fluid dynamics (3.4), then relativistic motion and radiation (3.2).
4. After each step: full build, lint, style and docstring checks, entry point `Alpha.lean` sorted
   and complete, Development.md updated, one commit.
