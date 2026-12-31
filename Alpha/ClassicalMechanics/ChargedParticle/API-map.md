# Charged particle

## Abstract (Alpha)

A charged particle has a mass and a charge, and moves in given electric and magnetic fields under
the Lorentz force. The magnetic force is perpendicular to the velocity and does no work, so that
only the electric field changes the kinetic energy. In a uniform magnetic field the particle moves
on a helix, and slow variations of the fields add a drift of the center of this motion. The motion
is treated here both for low speeds and for speeds near the speed of light. The particle is the
common starting point for the kinetic theory of a plasma, for beams and for the confinement of
particles by magnetic fields.

## Content (Alpha)

### The particle and its equation of motion

A charged particle has a positive mass m and a charge q, which may have either sign or be zero.
Charge conjugation reverses the charge. [1] The fields E and B are functions of time and
position {1}. The Lorentz force is q (E + v × B), and its power is q E · v. [2] The momentum is m
v. [3] The equation of motion states that the rate of change of the momentum is the Lorentz force. A
solution is a path with differentiable position and velocity that satisfies this equation. [4] A
particle of the opposite charge has the same trajectories in the reversed electric and magnetic
fields. [5]

The particle is also a Newtonian system {2} of one particle with an external force. [TODO] In fields
that are uniform in space a trajectory is determined by the position and the velocity at one
time. [TODO]

### Energy

The kinetic energy is m |v|² / 2, and its rate of change along a solution is q E · v. [6] The
kinetic energy and the speed are constant if there is no electric field. [7] In the electric field
of a static potential φ the energy m |v|² / 2 + q φ(x) is constant, also in the presence of a
magnetic field. [8]

### Lagrangian mechanics

The motion follows from the Lagrangian m |v|² / 2 + q A · v - q φ with the potentials φ and A, in
the sense of Lagrangian mechanics {3}. [TODO] The canonical momentum is m v + q A, and a component
of it is constant if the potentials do not depend on the corresponding coordinate. [TODO] In fields
with symmetry about an axis the canonical angular momentum about the axis is constant. [TODO] A
gauge transformation adds a total time derivative to the Lagrangian. [TODO]

### Gyration and guiding centers

In a uniform magnetic field the velocity perpendicular to the field rotates with the gyrofrequency q
B / m, whose sign is that of the charge. [TODO] The orbit is a helix, and its radius is the
perpendicular speed divided by the magnitude of the gyrofrequency. [TODO] A uniform electric field
perpendicular to B adds the drift velocity E × B / B², which does not depend on the mass or the
charge {4}. [TODO]

In a field that varies slowly in space the magnetic moment m v⊥² / (2 B) is an adiabatic
invariant {4}. [TODO] The center of the gyration moves along the field and drifts across it, because
of the gradient of the field strength and the curvature of the field lines. [TODO] The curvature is
the rate of change of the direction of the field along a field line. [9] Particles are reflected
where the field is strong enough, which is the principle of the magnetic mirror. [TODO]

### Relativistic motion

In relativistic motion the state is described by the momentum p. The Lorentz factor is γ = √(1 +
|p|² / (m c)²), and the velocity p / (γ m) is always slower than light. [10] For speeds below the
speed of light c the relation between velocity and momentum is one to one. The Lorentz factor agrees
with that of the Lorentz group {5}. [11] The kinetic energy is (γ - 1) m c². [12]

The equation of motion states that the rate of change of p is the force. [13] For the Lorentz force
the kinetic energy changes at the rate q E · v. Without an electric field the Lorentz factor and the
speed are constant. [14] In the electric field of a static potential φ the energy γ m c² + q φ(x) is
constant, also in the presence of a magnetic field. [15]

The four-velocity (γ, p / (m c)) of the particle is a vector of the hyperboloid of velocities. [16]
The equation of motion with the Lorentz force determines its rate of change in the time of the
inertial frame. [17] In covariant form the rate of change of the four-momentum with proper time is
given by the field-strength tensor and the four-velocity. [TODO]

A boost along a direction multiplies the Lorentz factor of a momentum perpendicular to that
direction by the Lorentz factor of the boost. Every momentum is obtained in this way. [18] In a
uniform magnetic field the frequency of the gyration is q B / (γ m). [TODO]

## Lean References

1. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Basic.lean — `ChargedParticle`,
   `chargeConjugate`
2. PhyslibAlpha/ClassicalMechanics/ChargedParticle/LorentzForce.lean — `lorentzForce`,
   `inner_lorentzForce_velocity`
3. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Momentum.lean — `momentum`
4. PhyslibAlpha/ClassicalMechanics/ChargedParticle/EquationOfMotion.lean — `EquationOfMotion`,
   `IsSolution`
5. PhyslibAlpha/ClassicalMechanics/ChargedParticle/EquationOfMotion.lean —
   `isSolution_chargeConjugate_iff`
6. PhyslibAlpha/ClassicalMechanics/ChargedParticle/KineticEnergy.lean — `kineticEnergy`,
   `IsSolution.deriv_kineticEnergy`
7. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Energy.lean — `kineticEnergy_conserved`,
   `norm_velocity_conserved`
8. PhyslibAlpha/ClassicalMechanics/ChargedParticle/Energy.lean — `potentialEnergy`, `energy`,
   `energy_conserved`
9. PhyslibAlpha/SpaceAndTime/Space/FieldLineCurvature.lean — `fieldLineCurvature`
10. PhyslibAlpha/Relativity/Special/ChargedParticle/Momentum.lean — `lorentzFactor`,
    `relativisticVelocity`, `norm_relativisticVelocity_lt`
11. PhyslibAlpha/Relativity/Special/ChargedParticle/Momentum.lean — `relativisticMomentum`,
    `relativisticVelocity_eq_iff`, `lorentzFactor_eq_γ`
12. PhyslibAlpha/Relativity/Special/ChargedParticle/Momentum.lean — `relativisticKineticEnergy`
13. PhyslibAlpha/Relativity/Special/ChargedParticle/EquationOfMotion.lean —
    `IsRelativisticTrajectory`
14. PhyslibAlpha/Relativity/Special/ChargedParticle/EquationOfMotion.lean —
    `deriv_relativisticKineticEnergy_lorentzForce`, `lorentzFactor_conserved`,
    `norm_velocity_conserved`
15. PhyslibAlpha/Relativity/Special/ChargedParticle/Energy.lean — `relativisticEnergy`,
    `relativisticEnergy_conserved`
16. PhyslibAlpha/Relativity/Special/ChargedParticle/FourVelocity.lean — `fourVelocity`,
    `timeComponent_fourVelocity`
17. PhyslibAlpha/Relativity/Special/ChargedParticle/FourVelocity.lean —
    `hasDerivAt_fourVelocity_lorentzForce`
18. PhyslibAlpha/Relativity/Special/ChargedParticle/BoostedMomentum.lean — `boostedMomentum`,
    `lorentzFactor_boostedMomentum`, `boostedMomentum_eq`

## References

1. Electromagnetic Potential API map — Physlib/Electromagnetism/Kinematics/API-map.md
2. Newtonian system API map — Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/API-map.md
3. Lagrangian mechanics API map — Physlib/ClassicalMechanics/Lagrangian/API-map.md
4. D. A. Gurnett and A. Bhattacharjee, *Introduction to Plasma Physics: With Space, Laboratory and
   Astrophysical Applications*, 2nd ed., Cambridge University Press, 2017.
5. Lorentz group API map — Physlib/Relativity/LorentzGroup/API-map.md
