/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
public import Plasma.Species.Basic
public import Plasma.VectorCalculus.CrossProduct
import Plasma.VectorCalculus.TimeDerivative
/-!

# The motion of a charged particle

Newton's equation with the Lorentz force and the conservation of energy.

## i. Overview

A particle of charge `q` and mass `m` at position `x` with velocity `v` obeys Newton's equation
`m dv/dt = q (E(t, x) + v ⨯ B(t, x))`, in SI units. The electric and magnetic fields are prescribed.
They are not affected by the particle, and they are not required to satisfy Maxwell's equations. The
motion is taken to be nonrelativistic, and radiation by the particle is neglected.

Physlib describes systems of point particles by `ClassicalMechanics.PointParticle.NewtonianSystem`,
where a force is a function of time only. Here a force is a function of time, position and velocity,
as the force in given fields is, and the predicate `IsTrajectory` selects the paths that satisfy
Newton's equation.

The magnetic force does no work. The rate of change of the kinetic energy is therefore the power
`q ⟪E, v⟫` delivered by the electric field. The kinetic energy is constant if there is no electric
field. The result does not require the magnetic field to be static, but by Faraday's law a magnetic
field that changes with time is accompanied by an electric field, which changes the kinetic energy.
The total energy is constant in an electrostatic field given by a potential that does not depend on
time.

## ii. Key results

- `Plasma.Species.IsTrajectory` : Newton's equation for a force that depends on time, position and
  velocity.
- `Plasma.Species.lorentzForce` : The Lorentz force.
- `Plasma.Species.IsTrajectory.deriv_kineticEnergy` : The rate of change of the kinetic energy is
  the power delivered by the force.
- `Plasma.Species.IsTrajectory.kineticEnergy_conserved_of_magnetic` : The kinetic energy is
  constant in a magnetic field without an electric field.
- `Plasma.Species.energy` : The sum of the kinetic energy and the potential energy `q φ(x)`.
- `Plasma.Species.IsTrajectory.energy_conserved_of_electrostatic` : The total energy is
  constant in a magnetic field and a static electrostatic potential.

## iii. Table of contents

- A. Newton's equation
- B. The Lorentz force
- C. The kinetic energy and the total energy
- D. Conservation of energy in an electrostatic potential

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  equations (3.1.1) and (3.1.2), for the motion in a magnetic field.
  [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 19, for the
  Lorentz force in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

namespace Species

variable (s : Species)

/-!

## A. Newton's equation

-/

/-- The path `x` is a trajectory of a particle of species `s` under the force `F t x v`, which may
depend on time, position and velocity. The path satisfies Newton's equation. -/
structure IsTrajectory (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The velocity is a differentiable function of time. -/
  differentiable_velocity : Differentiable ℝ (∂ₜᵥ x)
  /-- The product of the mass and the acceleration is the force. -/
  newton_second_law : ∀ t, s.mass • ∂ₜ (∂ₜᵥ x) t = F t (x t) (∂ₜᵥ x t)

/-!

## B. The Lorentz force

-/

/-- The Lorentz force `q (E(t, x) + v ⨯ B(t, x))`, in SI units, on a particle of species `s`. -/
noncomputable def lorentzForce (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  s.charge • (E t x + v ⨯ₑ₃ B t x)

/-- The power of the Lorentz force is the power `q ⟪E, v⟫` of the electric field, because the
magnetic force is perpendicular to the velocity. -/
lemma inner_lorentzForce_self (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.lorentzForce E B t x v, v⟫_ℝ = s.charge * ⟪E t x, v⟫_ℝ := by
  rw [lorentzForce, real_inner_smul_left, inner_add_left, inner_cross_left_self, add_zero]

/-!

## C. The kinetic energy and the total energy

-/

/-- The kinetic energy `m ‖v‖² / 2` of a particle of species `s` with velocity `v`. -/
noncomputable def kineticEnergy (v : EuclideanSpace ℝ (Fin 3)) : ℝ := s.mass * ⟪v, v⟫_ℝ / 2

/-- The kinetic energy in terms of the speed. -/
lemma kineticEnergy_eq_norm (v : EuclideanSpace ℝ (Fin 3)) :
    s.kineticEnergy v = s.mass * ‖v‖ ^ 2 / 2 := by
  rw [kineticEnergy, real_inner_self_eq_norm_sq]

/-- The energy `m ‖v‖² / 2 + q φ(x)` of a particle of species `s` with position `x` and velocity `v`
in the static electric potential `φ`. -/
noncomputable def energy (φ : Space → ℝ) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.kineticEnergy v + s.charge * φ x

namespace IsTrajectory

variable {s} {x : Time → Space}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {E : ElectricField} {B : MagneticField}

/-- The kinetic energy is a differentiable function of time along a trajectory. -/
lemma differentiable_kineticEnergy (h : s.IsTrajectory F x) :
    Differentiable ℝ fun t => s.kineticEnergy (∂ₜᵥ x t) := by
  have hv := h.differentiable_velocity
  simp only [kineticEnergy, div_eq_mul_inv]
  exact ((hv.inner ℝ hv).const_mul s.mass).mul_const _

/-- The rate of change of the kinetic energy is the power delivered by the force. -/
lemma deriv_kineticEnergy (h : s.IsTrajectory F x) (t : Time) :
    ∂ₜ (fun t => s.kineticEnergy (∂ₜᵥ x t)) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  have hv := h.differentiable_velocity
  simp only [kineticEnergy, mul_div_right_comm s.mass, mul_comm (s.mass / 2)]
  rw [Time.deriv_mul_const _ _ (hv.inner ℝ hv t), Time.deriv_inner (hv t) (hv t),
    ← h.newton_second_law t, real_inner_smul_left, real_inner_comm (∂ₜ (∂ₜᵥ x) t)]
  ring

/-- In electric and magnetic fields the kinetic energy changes at the rate `q ⟪E, v⟫`. -/
lemma deriv_kineticEnergy_lorentzForce (h : s.IsTrajectory (s.lorentzForce E B) x) (t : Time) :
    ∂ₜ (fun t => s.kineticEnergy (∂ₜᵥ x t)) t = s.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [h.deriv_kineticEnergy, inner_lorentzForce_self]

/-- The kinetic energy is constant in a magnetic field without an electric field. -/
lemma kineticEnergy_conserved_of_magnetic (h : s.IsTrajectory (s.lorentzForce 0 B) x)
    (t t' : Time) :
    s.kineticEnergy (∂ₜᵥ x t) = s.kineticEnergy (∂ₜᵥ x t') := by
  refine Time.eq_of_deriv_eq_zero h.differentiable_kineticEnergy (fun t => ?_) t t'
  rw [h.deriv_kineticEnergy_lorentzForce]
  simp

/-- The speed is constant in a magnetic field without an electric field. -/
lemma norm_velocity_eq_of_magnetic (h : s.IsTrajectory (s.lorentzForce 0 B) x) (t t' : Time) :
    ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ := by
  have hE := h.kineticEnergy_conserved_of_magnetic t t'
  rw [kineticEnergy_eq_norm, kineticEnergy_eq_norm, div_left_inj₀ two_ne_zero,
    mul_right_inj' s.mass_ne_zero] at hE
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hE

/-!

## D. Conservation of energy in an electrostatic potential

-/

/-- The energy `m ‖v‖² / 2 + q φ(x)` has zero rate of change in a magnetic field, which may depend
on time and space, and an electric field `-∇ φ` whose potential does not depend on time. The power
`q ⟪E, v⟫` of the electric field is the rate of decrease of the potential energy. -/
lemma deriv_energy_of_electrostatic {φ : Space → ℝ} (hφ : Differentiable ℝ φ)
    (h : s.IsTrajectory (s.lorentzForce (fun _ => -∇ φ) B) x) (t : Time) :
    ∂ₜ (fun t => s.energy φ (x t) (∂ₜᵥ x t)) t = 0 := by
  have hP : Differentiable ℝ fun t => φ (x t) := hφ.comp h.differentiable_position
  simp only [energy, mul_comm s.charge]
  rw [Time.deriv_add _ _ (h.differentiable_kineticEnergy t) (hP.mul_const _ t),
    Time.deriv_mul_const _ _ (hP t), h.deriv_kineticEnergy_lorentzForce,
    Time.deriv_comp_path (hφ _) h.differentiable_position, Pi.neg_apply, inner_neg_left]
  ring

/-- The energy `m ‖v‖² / 2 + q φ(x)` is constant in a magnetic field, which may depend on time and
space, and an electric field `-∇ φ` whose potential does not depend on time. -/
lemma energy_conserved_of_electrostatic {φ : Space → ℝ} (hφ : Differentiable ℝ φ)
    (h : s.IsTrajectory (s.lorentzForce (fun _ => -∇ φ) B) x) (t t' : Time) :
    s.energy φ (x t) (∂ₜᵥ x t) = s.energy φ (x t') (∂ₜᵥ x t') :=
  Time.eq_of_deriv_eq_zero (h.differentiable_kineticEnergy.add
    ((hφ.comp h.differentiable_position).const_mul _)) (h.deriv_energy_of_electrostatic hφ) t t'

end IsTrajectory

end Species

end Plasma
