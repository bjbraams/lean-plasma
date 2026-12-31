# Scan for integration with PhyslibAlpha, 23 December 2026

Scan by script of the 354 files in `Alpha/` at commit 0d52307, compared with the upstream master
branch of Physlib at commit 133f3179. The three modules on the reactivity have since moved from
`Plasma/Fusion` to `KineticTheory/RateCoefficient`, and `exists_heating_iff` is now
`lawson_criterion`. Otherwise not yet acted upon. The counts come from pattern matching on
the source text. They show where to look and do not replace a review.

The code was revised on 31 December 2026, and `IsNewtonianTrajectory` was removed. The counts below
are those of the earlier state.

The review of the content is in [Review-criteria.md](Review-criteria.md).

## 1. Summary

The formal state is good. There is no `sorry` and no `axiom`, every definition has a docstring, and
every file has the required headings with a table of contents that matches them. The style linter of
PhyslibAlpha reports one long line, `NewtonianTrajectory/NewtonianSystem.lean:108`.

What remains is integration with the definitions of Physlib. 28 files have a counterpart upstream.
Of the other 326 files, 126 have none of the issues of Section 2, neither directly nor through a
file that they import.

## 2. Issues

The first count includes files that inherit the issue from an imported file.

- **Magnetic field as a real number.** 111 files, from 62 files with an argument `B : ℝ` or
  `B₀ : ℝ`. Pull request #2461 was closed for this reason. Not every case is wrong. Some are
  bounds, or the field strength in a model with one dimension.
- **`IsNewtonianTrajectory`.** 53 files, from 9 files. Its pull request #2443 was closed. The
  equation of motion upstream is `ChargedParticle.IsSolution`. A general force law `F(t, x, v)` is
  to replace it.
- **`ε₀` or `μ₀` as a real number.** 27 files, from 23 files. Physlib has `FreeSpace`.
- **Many real arguments.** 133 of 767 definitions and structures have four or more arguments of
  type `ℝ`. Most are in Transport, Waves, DriftWaves and MagneticSurface.
- **TauCeti.** 112 files, from 25 files. This is not a defect. The project relies on TauCeti as a
  library, and a file of TauCeti is brought over to PhyslibAlpha only when a pull request requires
  it. PhyslibAlpha has such copies in `Mathematics/TauCeti`. Physlib does not have TauCeti as a
  dependency at present.

Smaller points: 91 proofs are longer than 50 lines, 20 results are declared as `theorem` and must be
listed in `Theorems.txt`, and 21 files outside `Mathematics` give no reference.

## 3. Files on which many others depend

The number of files that import the given file, directly or indirectly.

- `ChargedParticle/Gyrofrequency`: 67. The pending version takes the field vector.
- `NewtonianTrajectory/Basic`: 52.
- `ChargedParticle/Trajectory`: 48.
- `KineticTheory/ThermalGyroradius`: 38.
- `Equilibrium/PlasmaBeta`: 31.
- `Species/PlasmaFrequency`: 29. The pending version uses `PlasmaSpecies`.

## 4. Files without the issues

These 47 files have none of the issues of Section 2, except possibly many real arguments, and
import only files that have a counterpart upstream. Some are in pull requests that are open or were
closed.

The list is not a list of files that are ready. The scan does not see whether a file uses the
definitions of Physlib. The first three files that were reviewed, `Reactivity`, `FuelMixture` and
`LawsonCriterion` in `Plasma/Fusion`, all needed changes: a second definition of the Maxwellian, a
temperature as a real number, statements of algebra without a physical quantity, and a reactivity
that was not related to its definition. Each file needs such a review before a pull request.

The list can also miss files. `KineticTheory/Maxwellian/RelativeVelocity` builds on merged
definitions and is not in it.

- ClassicalMechanics/Scattering: CoulombScattering.
- Electromagnetism/Kinematics: FieldsOfPotentials.
- Electromagnetism/PointParticle/ScreenedPotential: Basic.
- KineticTheory/KineticEquation: PhaseMixing, PhaseMixingTorus.
- Plasma/Collisions: RunawayElectrons.
- Plasma/DriftWaves: FreeEnergyInjection, IonTemperatureGradient, ModeTransfer, ShearedFlow.
- Plasma/Equilibrium: HarrisSheet.
- Plasma/Exhaust: FluxTube, ParallelConduction.
- Plasma/FluidModel: ConvectiveDerivative, OhmsLaw.
- Plasma/Fusion: BurnStability, FuelMixture, LawsonCriterion, PulsedBurn, Reactivity, SlowingDown,
  ThermalStability.
- Plasma/MagneticSurface: Quasisymmetry, ResonantSource.
- Plasma/Magnetohydrodynamics: Ballooning, ExternalKink, SuydamCriterion.
- Plasma/ParticleMotion: OrbitResonance.
- Plasma/Reconnection: CylindricalTearingIndex, MagneticIsland, TearingIndex.
- Plasma/Sheath: BohmCriterion.
- Plasma/Transport: BananaRegime, ConfinementScaling, DragDiffusion, ImpurityEquilibrium,
  ImpurityTransport, PfirschSchluterRegime, PlateauRegime, RippleTransport, ViscosityCoefficients.
- SpaceAndTime/Space: Axisymmetric, AxisymmetricMap.
- SpaceAndTime/Space/Derivatives: ContDiff.
- SpaceAndTime/Space/Integrals: Box.
- SpaceAndTime/Time: Derivatives.
- Thermodynamics/Temperature: OfEnergy.

## 5. Files with the issues

### 5.1. Magnetic field as a real number

- ClassicalMechanics/ChargedParticle/GuidingCenter: AdiabaticMoment, PolarizationDrift,
  StraightFieldDrift.
- ClassicalMechanics/ChargedParticle: Gyrofrequency, MagneticMirror, UniformMagneticField.
- Electromagnetism/PointParticle/Radiation: Decay, Orbit, Power.
- FluidDynamics/Magnetohydrodynamics: MagnetohydrodynamicWaves.
- KineticTheory: ThermalGyroradius.
- Mathematics/ForMathlib: HalfLineFourier, TorusShear, VolterraDecay, VolterraResidues.
- Plasma/DriftWaves: DiamagneticFlow, DriftWaveDispersion, GyrokineticInjection,
  HasegawaMimaComparison.
- Plasma/Equilibrium: CylindricalPinch, PlasmaBeta.
- Plasma/Fusion: PressureLimit.
- Plasma/KineticEquation: DriftKinetic, GyrokineticFreeEnergy.
- Plasma/MagneticSurface: BounceDrift, SafetyFactor.
- Plasma/Magnetohydrodynamics: BallooningEquation, KinkOrdering, Reduced, ReducedEnergy,
  ReducedOrdering.
- Plasma/ParticleMotion: BananaOrbit, BoozerGuidingCenter, TokamakOrbit, ToroidalPrecession.
- Plasma/Reconnection: BootstrapDeficit, CylindricalOuterEquation, ResistiveLayer.
- Plasma/Species: PlasmaFrequency.
- Plasma/Transport: BananaDiffusion, BootstrapCurrent, CircularTrappedFraction,
  PairCollisionTransport, PfirschSchluter, ThirteenMoment, TrappedFraction, WarePinch.
- Plasma/Waves: AppletonHartree, BernsteinModes, ColdPlasma, ColdResponse, CutoffResonance,
  CyclotronResonance, DispersiveAlfven, DoubleAdiabaticLinearization, DoubleAdiabaticWaves,
  FrequencyLimits, MirrorInstability, PenroseCriterion, RelativisticResonance, WaveEnergy.
- Relativity/Special/ChargedParticle: UniformMagneticField.

### 5.2. `IsNewtonianTrajectory`

- ClassicalMechanics/ChargedParticle: CanonicalMomentum, Lagrangian, Trajectory,
  UniformMagneticField.
- ClassicalMechanics/NewtonianTrajectory: Basic, NewtonianSystem.
- KineticTheory/KineticEquation: Basic, PhaseFlow.
- Relativity/Special/ChargedParticle: UniformMagneticField.

### 5.3. `ε₀` or `μ₀` as a real number

- Plasma/Equilibrium: BennettPinch, BoundaryProblem, FluxFunction, GradShafranov,
  GradShafranovVariational, HoopForce, RingInductance, ShafranovShift.
- Plasma/MagneticSurface: SafetyFactor.
- Plasma/Magnetohydrodynamics: BallooningEquation, ReducedOrdering.
- Plasma/Reconnection: BootstrapDeficit, CylindricalOuterEquation, NeoclassicalTearing,
  ResistiveLayer, RutherfordIsland, SweetParker.
- Plasma/Sheath: ChildLangmuir.
- Plasma/Transport: CurrentDiffusion, LorentzConductivity, PfirschSchluter.
- Plasma/Waves: EnergyDensity, WaveEnergy.

### 5.4. Direct imports of TauCeti

- ClassicalMechanics/Pendulum/SimplePendulum: PeriodIntegral.
- KineticTheory/KineticEquation: VelocityDiffusion.
- Mathematics/ForMathlib: Bathtub, ClosedForm, HalfPlaneRootCount, MixedPartials, NewtonPotential,
  PiolaIdentity, TorusShear, TorusSmallDivisor, VolumePreservingFlow.
- Mathematics/SpecialFunctions: BesselJ, BesselJIntegral, BesselWeight, BesselWeightTransverse,
  PlasmaDispersionFunction.
- Plasma/Collisions: DreicerField, EntropyProduction, LandauTensor, MaxwellianPotentials,
  RosenbluthPotentials.
- Plasma/Fusion: FastIonDrag.
- Plasma/KineticEquation: AvailableEnergy.
- Plasma/MagneticSurface: ClebschChart.
- Plasma/Transport: StochasticField.

### 5.5. No reference

- ClassicalMechanics/ChargedParticle: Basic, CanonicalMomentum, Lagrangian, Momentum,
  TrajectoryCurve.
- ClassicalMechanics/NewtonianTrajectory: NewtonianSystem.
- Electromagnetism/Kinematics: FieldsOfPotentials.
- KineticTheory/KineticEquation: DecayingVelocities.
- KineticTheory/Maxwellian: RelativeVelocity.
- Plasma/Equilibrium: HarrisSheet.
- Plasma/Exhaust: ParallelConduction.
- Plasma/KineticEquation: StationaryPeriodic.
- Plasma/MagneticSurface: ResonantSource.
- Plasma/Reconnection: HarrisTearing, MagneticIsland.
- SpaceAndTime/Space: Axisymmetric, FieldLineCurvature.
- SpaceAndTime/Space/Derivatives: ContDiff.
- SpaceAndTime/Time: Derivatives.
- SpaceAndTime/TimeAndSpace: BoxEvolution, FixedTime.

### 5.6. Results declared as `theorem`

- `guidingCenter_liouville` in ClassicalMechanics/ChargedParticle/GuidingCenter/Liouville.
- `IsMaxwellEvolution.poynting` in Electromagnetism/ThreeDimension/Energy.
- `instability_of_displacementPotential_neg` in FluidDynamics/Magnetohydrodynamics/EnergyPrinciple.
- `IsIdealMHD.surfaceFlux_eq` in FluidDynamics/Magnetohydrodynamics/FluxFreezing.
- `IsIdealMHD.magneticHelicity_eq` in FluidDynamics/Magnetohydrodynamics/MagneticHelicity.
- `IsStaticEquilibrium.integral_box_virial` in FluidDynamics/Magnetohydrodynamics/VirialTheorem.
- `IsVlasovSolution.comp` in KineticTheory/KineticEquation/Basic.
- `bennett_relation` in Plasma/Equilibrium/BennettPinch.
- `force_balance_iff` in Plasma/Equilibrium/GradShafranov.
- `exists_heating_iff` in Plasma/Fusion/LawsonCriterion.
- `IsOmnigenous.isQuasisymmetric_of_analytic` in Plasma/MagneticSurface/AnalyticOmnigenity.
- `suydam` in Plasma/Magnetohydrodynamics/SuydamCriterion.
- `rutherford_growth` in Plasma/Reconnection/RutherfordIsland.
- `childLangmuir` in Plasma/Sheath/ChildLangmuir.
- `kineticBohm_necessary` in Plasma/Sheath/KineticEntry.
- `kineticBohm_sufficient` in Plasma/Sheath/KineticEntry.
- `transportCoefficient_casimir` in Plasma/Transport/Reciprocity.
- `appletonHartree` in Plasma/Waves/AppletonHartree.
- `exists_landauDielectric_eq_zero` in Plasma/Waves/LandauDamping.
- `exists_hasGrowingWave_iff` in Plasma/Waves/PenroseCriterion.

### 5.7. Longest proofs

Number of lines, for the ten longest.

- 95: `IsCovariantTrajectory.exists_isRelativisticTrajectory` in Relativity/Special/ChargedParticle/CovariantEquation.
- 74: `hasDerivAt_integral_sqrt_mul` in Plasma/MagneticSurface/BounceDrift.
- 70: `driftKineticOperator_gyrophaseAverage` in Plasma/KineticEquation/DriftKinetic.
- 68: `ballooningTransform_of_solution` in Plasma/Magnetohydrodynamics/BallooningTransform.
- 65: `integral_energyDensity_eq` in Plasma/Magnetohydrodynamics/NewcombEnergy.
- 63: `exists_localized_trial` in Plasma/Magnetohydrodynamics/SuydamCriterion.
- 62: `exists_landauDielectric_eq_zero` in Plasma/Waves/LandauDamping.
- 62: `exists_energyDensity` in Plasma/Magnetohydrodynamics/NewcombEnergy.
- 62: `conservation_movingCoordinates` in Plasma/MagneticSurface/SurfaceDivergence.
- 62: `IsAxisymmetricField.surfaceAverage_radialFlow` in Plasma/Transport/PfirschSchluter.
