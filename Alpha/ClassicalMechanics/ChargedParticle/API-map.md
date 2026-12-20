# Charged particle

## Abstract (Alpha)

A charged particle has a mass and a charge, and moves in given electric and magnetic fields under
the Lorentz force. The magnetic force is perpendicular to the velocity and does no work, so that
the energy changes by the electric field only. In a uniform magnetic field the particle moves on a
helix, and slow variations of the fields add a drift of the center of this motion. The particle is
the common starting point for the kinetic theory of a plasma, for beams and for the confinement of
particles by magnetic fields.

## Content (Alpha)

### The particle and its equation of motion

A charged particle has a positive mass m and a charge q of either sign, and charge conjugation
reverses the charge. [1] The fields E and B are functions of time and position {1}. The Lorentz
force is q (E + v × B), [2] and its power is q E · v. [3] The equation of motion states that the
rate of change of the momentum m v is the Lorentz force, along a path with differentiable position
and velocity. [4][5] A particle of the opposite charge has the same trajectories in the reversed
electric and magnetic fields. [6]

### Energy

The kinetic energy is m |v|² / 2, and its rate of change along a solution is q E · v. [7] The
kinetic energy and the speed are constant in a purely magnetic field. [8] In a static electric
potential φ the energy m |v|² / 2 + q φ(x) is constant, also in the presence of a magnetic field.
[9]

### Lagrangian mechanics

The motion follows from the Lagrangian m |v|² / 2 + q A · v - q φ with the potentials φ and A, in
the sense of Lagrangian mechanics {2}. [TODO] The canonical momentum is m v + q A, and a component
of it is constant if the potentials do not depend on the corresponding coordinate. [TODO] A gauge
transformation adds a total time derivative to the Lagrangian. [TODO]

### Gyration and guiding centers

In a uniform magnetic field the velocity perpendicular to the field rotates with the gyrofrequency
q B / m, whose sign is that of the charge. [TODO] The orbit is a helix, and its radius is the
perpendicular speed divided by the magnitude of the gyrofrequency. [TODO] A uniform electric field
perpendicular to B adds the drift velocity E × B / B², which does not depend on the mass or the
charge. [TODO]

In a field that varies slowly in space the magnetic moment m v⊥² / (2 B) is an adiabatic invariant
{3}. [TODO] The center of the gyration moves along the field and drifts across it, because of the
gradient and the curvature of the field. [TODO] Particles are reflected where the field is strong
enough, which is the principle of the magnetic mirror. [TODO]

### Relativistic motion

The relativistic momentum is p = γ m v with the Lorentz factor γ, and the equation of motion with
the Lorentz force keeps its form dp/dt = q (E + v × B). [TODO] In a uniform magnetic field the
frequency of the gyration is q B / (γ m). [TODO] In covariant form the rate of change of the
four-momentum with proper time is given by the field-strength tensor and the four-velocity. [TODO]

## Lean References

1. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Basic.lean — `ChargedParticle`,
   `chargeConjugate`
2. PhyslibAlpha/ClassicalMechanics/ChargedParticle/LorentzForce.lean — `lorentzForce`
3. PhyslibAlpha/ClassicalMechanics/ChargedParticle/LorentzForce.lean —
   `inner_lorentzForce_velocity`
4. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Momentum.lean — `momentum`, `deriv_momentum`
5. PhyslibAlpha/ClassicalMechanics/ChargedParticle/EquationOfMotion.lean — `EquationOfMotion`,
   `IsSolution`
6. PhyslibAlpha/ClassicalMechanics/ChargedParticle/EquationOfMotion.lean —
   `isSolution_chargeConjugate_iff`
7. PhyslibAlpha/ClassicalMechanics/ChargedParticle/KineticEnergy.lean — `kineticEnergy`,
   `IsSolution.deriv_kineticEnergy`
8. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Energy.lean — `kineticEnergy_conserved`,
   `norm_velocity_conserved`
9. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Energy.lean — `energy`, `energy_conserved`

## References

1. Electromagnetic Potential API map — Physlib/Electromagnetism/Kinematics/API-map.md
2. Lagrangian mechanics API map — Physlib/ClassicalMechanics/Lagrangian/API-map.md
3. D. A. Gurnett and A. Bhattacharjee, *Introduction to Plasma Physics: With Space, Laboratory and
   Astrophysical Applications*, 2nd ed., Cambridge University Press, 2017.
