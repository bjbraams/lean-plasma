# Plasma physics

## Abstract (Alpha)

A plasma is a gas of charged particles whose motion is governed by the electric and magnetic fields
that the particles produce together. Plasma physics treats these collective properties. The motion
of one particle in given fields is part of mechanics, and its distribution over velocity is part of
kinetic theory. What is added here is the coupling of the particles to their own fields, and what
follows from it: the shielding of charges, waves and their damping or growth, equilibria that are
confined by a magnetic field, their stability, and the transport of particles and heat across
magnetic surfaces. An important application is the confinement of a fusion plasma.

## Content (Alpha)

### Species and characteristic scales

A plasma consists of species of charged particles {1}, such as the electrons and one or more kinds
of ions. A species is given by the mass m and the charge q of its particles and by its number
density n. [1] In plasma physics temperatures are often given as energies. The thermal energy k T is
one electron volt at a temperature between 11604 and 11605 kelvin. [2]

The plasma frequency of a species is ω, with ω² = n q² / (ε₀ m) {2}. A slab of the particles that is
displaced from a fixed neutralizing background is modeled by a harmonic oscillator with this
frequency. [3] The Debye length is λ, with λ² = ε₀ k T / (n q²). Its product with the plasma
frequency is the root mean square √(k T / m) of one component of the thermal velocity. [4] The
inertial length is c / ω. [5] Beta is the ratio of the plasma pressure to the pressure B² / (2 μ₀)
of the magnetic field. [TODO]

### Shielding of charges

In thermal equilibrium in an electric potential φ the charge density of a species is q n exp (-q φ /
(k T)), where n is the density at zero potential. For a small potential it changes at the rate -ε₀ /
λ² with φ. [6] The potential Q exp (-κ r) / (4 π ε₀ r) at the distance r from a point charge Q is
screened with the wavenumber κ. It satisfies κ² φ - Δφ = (Q / ε₀) δ, with the point charge at the
origin. [7] In a plasma κ² is the sum of 1 / λ² over the species that respond to the
potential. [TODO]

If the distribution function of every species is a decreasing function of the particle energy, a
plasma with a uniform background has no periodic potential that varies in space. [TODO] Waves with a
stationary potential, such as those of Bernstein, Greene and Kruskal {3}, need other
distributions. [TODO]

### Self-consistent fields

In the Vlasov–Maxwell system the distribution functions of all species {4} satisfy the Vlasov
equation in fields whose charge and current densities are the moments of these functions. [TODO] The
electrostatic limit is the Vlasov–Poisson system. [TODO] The total energy of particles and field is
conserved, and so is the total momentum. [TODO]

### Waves and kinetic stability

A cold plasma has a dielectric tensor, and its dispersion relation gives the waves with their
cutoffs and resonances. [TODO] In a plasma of finite temperature an electrostatic wave exchanges
energy with the particles that move near its phase velocity. If the velocity distribution decreases
there, the wave is damped without collisions, which is Landau damping. [TODO] The Penrose criterion
decides whether a homogeneous velocity distribution is unstable to electrostatic waves. [TODO]
Different temperatures along different directions can drive electromagnetic instabilities, such as
the Weibel and mirror instabilities. [TODO]

### Collisions

In a plasma most collisions are distant and change the velocity of a particle by a small amount. The
Landau collision operator describes their combined effect as friction and diffusion in
velocity. [TODO] It conserves particles, momentum and energy, and does not decrease the
entropy. [TODO] The friction on a fast electron decreases with its speed, so that a strong enough
electric field accelerates it without limit. [TODO]

### Fluid models and magnetohydrodynamics

The moments of the kinetic equation give fluid equations for every species, and the electron
equation gives Ohm's law. [TODO] For slow motion on large scales the plasma is one conducting
fluid {5}. [TODO] If the fluid carries p ρ^(-γ) unchanged, with pressure p, density ρ and ratio of
specific heats γ, the pressure changes along the motion at the rate -γ p ∇ · u with the velocity u.
The converse is also true, by the equation of continuity. [8] In ideal magnetohydrodynamics the
magnetic flux through a surface that moves with the fluid is constant. [TODO] A static equilibrium
satisfies J × B = ∇p, and its stability follows from the sign of the potential energy of small
displacements. [TODO]

### Magnetic confinement

The pressure of a static equilibrium is constant along the field lines, and on the magnetic surfaces
if the field lines lie on such surfaces. [TODO] Scalar and vector fields with symmetry about an axis
do not change under rotation about the axis. [9] With this symmetry a toroidal equilibrium is given
by the Grad–Shafranov equation for the poloidal flux. [TODO] Coordinates exist on nested toroidal
surfaces in which the field lines are straight, and quasisymmetry is a symmetry of the field
strength in such coordinates. [TODO] Collisions together with the drift of particles across the
surfaces cause neoclassical transport and the bootstrap current. [TODO]

### Resistive processes, drift waves and the boundary

Finite resistivity allows field lines to reconnect, and tearing modes form magnetic islands. [TODO]
Gradients of density and temperature drive drift waves, which cause turbulent transport. [TODO] At a
material wall a sheath forms, and the ions enter it with at least the speed of the Bohm
criterion. [TODO]

### Fusion plasmas

The density of fusion power is the product of the densities of the two reacting species, the rate
coefficient and the energy per reaction. [TODO] The balance of this power with the losses gives the
Lawson criterion. [TODO]

## Lean References

1. PhyslibAlpha/Plasma/Basic.lean — `PlasmaSpecies`
2. PhyslibAlpha/Thermodynamics/Temperature/OfEnergy.lean — `ofEnergy`,
   `ofEnergy_electronVolt_bounds`
3. PhyslibAlpha/Plasma/PlasmaFrequency.lean — `plasmaFrequency`, `plasmaOscillator`,
   `plasmaOscillator_ω`
4. PhyslibAlpha/Plasma/DebyeLength.lean — `debyeLength`, `debyeLength_mul_plasmaFrequency`
5. PhyslibAlpha/Plasma/InertialLength.lean — `inertialLength`
6. PhyslibAlpha/Plasma/DebyeLength.lean — `equilibriumChargeDensity`,
   `hasDerivAt_equilibriumChargeDensity`
7. PhyslibAlpha/Electromagnetism/PointParticle/ScreenedPotential/Distribution.lean —
   `screenedPotentialDistribution`, `screenedPotentialDistribution_equation`
8. PhyslibAlpha/FluidDynamics/FluidFlow/AdiabaticLaw.lean — `adiabatic_iff_pressure_equation`
9. PhyslibAlpha/SpaceAndTime/Space/Axisymmetric.lean — `IsAxisymmetricScalar`,
   `IsAxisymmetricVector`

## References

1. Charged particle API map — PhyslibAlpha/ClassicalMechanics/ChargedParticle/API-map.md
2. D. A. Gurnett and A. Bhattacharjee, *Introduction to Plasma Physics: With Space, Laboratory and
   Astrophysical Applications*, 2nd ed., Cambridge University Press, 2017.
3. I. B. Bernstein, J. M. Greene and M. D. Kruskal, *Exact Nonlinear Plasma Oscillations*, Physical
   Review 108, 546 (1957).
4. Kinetic theory API map — PhyslibAlpha/KineticTheory/API-map.md
5. Fluid API map — Physlib/FluidDynamics/API-map.md
