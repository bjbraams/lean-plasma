# Kinetic theory

## Abstract (Alpha)

Kinetic theory describes a gas or a plasma by the distribution of its particles over velocity and
position. The distribution function determines the density, the mean velocity, the pressure and
the heat flux as integrals over velocity. It changes in time by the motion of the particles and by
their collisions, and the equations of fluid dynamics follow from the moments of this change. The
subject stands beside statistical mechanics, which describes thermal equilibrium by ensembles. The
two meet in the Maxwellian, the distribution of velocities in equilibrium. Binary collisions enter
through cross sections, which kinetic theory takes as given and averages over velocity.

## Content (Alpha)

### Velocity distributions and their moments

A velocity distribution {1} is a real function f of the velocity in three dimensions. Its integral
is the number density n, and its first moment determines the mean velocity u, which is zero by
convention where the density vanishes. [1] If a nonnegative integrable distribution has density
zero, it vanishes almost everywhere. [2]

For particles of mass m the second moments give the momentum flux and, relative to the mean
velocity, the pressure tensor, whose trace is three times the scalar pressure p. [3] The momentum
flux is the sum of m n u u and the pressure tensor. [4] The pressure tensor is symmetric, and it
is positive semidefinite for a nonnegative distribution. [5] The density of kinetic energy is the
energy m n |u|² / 2 of the mean motion plus 3 p / 2. [6] The third moments give the heat flux and
the energy flux. [7] The heat flux vanishes for a distribution that is symmetric about its mean
velocity. [8] The results assume that the moments in them are integrable, and the two
decompositions that the density is not zero.

A Gaussian distribution has a density, a mean velocity and a variance for each component of the
velocity. [9] If the density and the variances are not zero, its pressure tensor is diagonal, with
the mass density times the variances as entries, and its heat flux vanishes. [10]

### The Maxwellian

The Maxwellian is the Gaussian distribution whose three variances equal k T / m, with the absolute
temperature T {2} and the Boltzmann constant k. [TODO] Its pressure is p = n k T. [TODO] Divided
by the density, it is the probability density of the canonical ensemble {3} for the velocity of
one particle. [TODO] The thermal speed, the mean speed and the moments of the speed are functions
of k T / m. [TODO] In a bi-Maxwellian the temperatures along and across a given direction
differ. [TODO]

The entropy density is -k ∫ f log (f / f₀) dv with a constant reference value f₀. [TODO] Among the
distributions with given density, mean velocity and energy density the Maxwellian has the largest
entropy. [TODO]

### The kinetic equation

The distribution function f(t, x, v) satisfies ∂f/∂t + v · ∇f + (F / m) · ∂f/∂v = C, with the mass
m of the particles, the force F on a particle and the rate of change C by collisions. [TODO] The
equation holds for neutral and for charged particles, and a charge enters only through the force.
The left side is the rate of change of f along the trajectory of a particle. [TODO] Without
collisions this is the Vlasov equation, whose solutions are constant along trajectories. [TODO] A
differentiable function of first integrals of the motion solves the Vlasov equation. [TODO] If the
force has no divergence with respect to velocity, the motion preserves the volume of phase
space. [TODO]

The moments of the kinetic equation are the balance equations of particles, momentum and energy,
and each of them contains the next higher moment as a flux. [TODO] A closure expresses the highest
flux by lower moments, and gives the equations of fluid dynamics {4}. [TODO]

### Rate coefficients

The cross section of a binary collision measures its probability, as a function of the relative
speed of the two particles. Kinetic theory takes cross sections as given. Their definition and
their calculation from the interaction belong to scattering theory, in classical or quantum
mechanics.

The rate coefficient is the average of the cross section times the relative speed over the
velocity distributions of the two species. [TODO] The number of collisions per unit volume and
time is the product of the two densities and the rate coefficient. [TODO] The relative velocity of
two Maxwellians with equal temperatures has a Maxwellian distribution with the reduced
mass. [TODO] If their mean velocities are equal too, the rate coefficient is an integral over the
energy of the relative motion. [TODO] Detailed balance relates the rate coefficients of a process
and its inverse in thermal equilibrium. [TODO]

### Collision operators and transport

The Boltzmann collision operator is an integral over binary collisions with a given differential
cross section. [TODO] It conserves particles, momentum and energy. [TODO] It does not decrease the
entropy, which is the H-theorem, and the production of entropy vanishes for Maxwellians. [TODO]
The Bhatnagar–Gross–Krook operator replaces the integral by a relaxation to the local
Maxwellian. [TODO]

For collisions that are frequent the solution is close to a local Maxwellian, and the
Chapman–Enskog expansion {1} gives the viscosity, the thermal conductivity and the diffusion
coefficients. [TODO]

## Lean References

1. PhyslibAlpha/KineticTheory/VelocityDistribution/Basic.lean — `VelocityDistribution`, `density`,
   `meanVelocity`
2. PhyslibAlpha/KineticTheory/VelocityDistribution/Basic.lean — `ae_eq_zero_of_density_eq_zero`
3. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `momentumFlux`,
   `pressureTensor`, `pressure`
4. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `momentumFlux_eq`
5. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `pressureTensor_transpose`,
   `pressureTensor_posSemidef`
6. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `kineticEnergyDensity`,
   `kineticEnergyDensity_eq`
7. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `heatFlux`, `energyFlux`
8. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `heatFlux_eq_zero_of_symmetric`
9. PhyslibAlpha/KineticTheory/VelocityDistribution/Gaussian.lean — `gaussianDistribution`,
   `density_gaussianDistribution`, `meanVelocity_gaussianDistribution`
10. PhyslibAlpha/KineticTheory/VelocityDistribution/Gaussian.lean —
    `pressureTensor_gaussianDistribution`, `heatFlux_gaussianDistribution`

## References

1. S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*, 3rd ed.,
   Cambridge University Press, 1970.
2. Temperature API map — Physlib/Thermodynamics/Temperature/API-map.md
3. Canonical ensemble API map — Physlib/StatisticalMechanics/CanonicalEnsemble/API-map.md
4. Fluid API map — Physlib/FluidDynamics/API-map.md
