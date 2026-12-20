# Plasma physics

## Abstract (Alpha)

A plasma is a gas of charged particles whose motion is governed by the electric and magnetic
fields that the particles produce together. Plasma physics treats these collective properties. The
motion of one particle in given fields is part of mechanics, and its distribution over velocity is
part of kinetic theory. What is added here is the coupling of the particles to their own fields,
and what follows from it: the shielding of charges, waves and their damping or growth, equilibria
that are confined by a magnetic field, their stability, and the transport of particles and heat
across magnetic surfaces. An important application is the confinement of a fusion plasma.

## Content (Alpha)

### Characteristic scales

The electrons of a neutral plasma oscillate with the plasma frequency, whose square is n e² / (ε₀
m) for the electron density n and mass m {1}. [TODO] The Debye length is the thermal speed divided
by the plasma frequency, up to a numerical factor, and the potential of a charge in a plasma is
screened beyond this length. [TODO] Beta is the ratio of the plasma pressure to the pressure B² /
(2 μ₀) of the magnetic field. [TODO]

### Self-consistent fields

In the Vlasov–Maxwell system the distribution functions of all species {2} satisfy the Vlasov
equation in fields whose charge and current densities are the moments of these functions. [TODO]
The electrostatic limit is the Vlasov–Poisson system. [TODO] The total energy of particles and
field is conserved, and so is the total momentum. [TODO]

### Waves and kinetic stability

A cold plasma has a dielectric tensor, and its dispersion relation gives the waves with their
cutoffs and resonances. [TODO] In a plasma of finite temperature an electrostatic wave is damped
without collisions by the particles that move with its phase velocity, which is Landau
damping. [TODO] The Penrose criterion decides whether a homogeneous velocity distribution is
unstable to electrostatic waves. [TODO]

### Fluid models and magnetohydrodynamics

The moments of the kinetic equation give fluid equations for every species, and the electron
equation gives Ohm's law. [TODO] For slow motion on large scales the plasma is one conducting
fluid {3}. [TODO] In ideal magnetohydrodynamics the magnetic flux through a surface that moves
with the fluid is constant. [TODO] A static equilibrium satisfies J × B = ∇p, and its stability
follows from the sign of the potential energy of small displacements. [TODO]

### Magnetic confinement

In a toroidal equilibrium the field lines lie on magnetic surfaces, on which the pressure is
constant. [TODO] With axial symmetry the equilibrium is given by the Grad–Shafranov equation for
the poloidal flux. [TODO] Coordinates exist on these surfaces in which the field lines are
straight, and quasisymmetry is a symmetry of the field strength in such coordinates. [TODO]
Collisions together with the drift of particles across the surfaces cause neoclassical transport
and the bootstrap current. [TODO]

### Resistive processes, drift waves and the boundary

Finite resistivity allows field lines to reconnect, and tearing modes form magnetic
islands. [TODO] Gradients of density and temperature drive drift waves, which cause turbulent
transport. [TODO] At a material wall a sheath forms, and the ions enter it with at least the speed
of the Bohm criterion. [TODO]

### Fusion plasmas

The power of fusion reactions is the product of the densities, the rate coefficient and the energy
per reaction. [TODO] The balance of this power with the losses gives the Lawson criterion. [TODO]

## Lean References

## References

1. Charged particle API map — PhyslibAlpha/ClassicalMechanics/ChargedParticle/API-map.md
2. Kinetic theory API map — PhyslibAlpha/KineticTheory/API-map.md
3. Fluid API map — Physlib/FluidDynamics/API-map.md
