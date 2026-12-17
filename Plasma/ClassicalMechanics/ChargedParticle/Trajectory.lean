/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.Energy
/-!

# The motion of a charged particle under a general force

Newton's equation for a force that depends on time, position and velocity.

## i. Overview

The equation of motion `ChargedParticle.IsSolution` concerns the Lorentz force of an electric and
a magnetic field. Some results need a more general force, for example a uniform force such as
gravity added to the magnetic force. This module states Newton's equation `m dv/dt = F(t, x, v)`
for a force `F` that depends on time, position and velocity. With the Lorentz force it is the
equation of motion of `ChargedParticle.IsSolution`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsTrajectory` : Newton's equation for a general force.
- `ClassicalMechanics.ChargedParticle.isTrajectory_lorentzForce_iff` : With the Lorentz force it is
  the equation of motion.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.deriv_kineticEnergy` : The rate of change of the
  kinetic energy is the power delivered by the force.

## iii. Table of contents

- A. Newton's equation
- B. The Lorentz force
- C. The kinetic energy
- D. Conservation laws for the Lorentz force

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  equations (3.1.1) and (3.1.2), for the motion in a magnetic field.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

variable {S : ChargedParticle}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : Time → Space}
  {E : ElectricField} {B : MagneticField}

/-!

## A. Newton's equation

-/

/-- The path `x` is a trajectory of the particle `S` under the force `F t x v`, which may depend on
time, position and velocity. The path satisfies Newton's equation `m dv/dt = F`. -/
structure IsTrajectory (S : ChargedParticle)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The velocity is a differentiable function of time. -/
  differentiable_velocity : Differentiable ℝ (∂ₜᵥ x)
  /-- The product of the mass and the acceleration is the force. -/
  newton_second_law : ∀ t, S.mass • ∂ₜ (∂ₜᵥ x) t = F t (x t) (∂ₜᵥ x t)

/-!

## B. The Lorentz force

-/

/-- Along a solution of the equation of motion the product of the mass and the acceleration is the
Lorentz force. -/
lemma IsSolution.mass_smul_acceleration (h : S.IsSolution E B x) (t : Time) :
    S.mass • ∂ₜ (∂ₜᵥ x) t = S.lorentzForce E B t (x t) (∂ₜᵥ x t) := by
  rw [← h.equationOfMotion, S.deriv_momentum h.differentiable_velocity]

/-- A path is a trajectory under the Lorentz force if and only if it is a solution of the equation
of motion. -/
lemma isTrajectory_lorentzForce_iff :
    S.IsTrajectory (S.lorentzForce E B) x ↔ S.IsSolution E B x :=
  ⟨fun h => ⟨h.differentiable_position, h.differentiable_velocity, fun t => by
      rw [S.deriv_momentum h.differentiable_velocity, h.newton_second_law]⟩,
    fun h => ⟨h.differentiable_position, h.differentiable_velocity, h.mass_smul_acceleration⟩⟩

/-- A solution of the equation of motion is a trajectory under the Lorentz force. -/
lemma IsSolution.isTrajectory (h : S.IsSolution E B x) : S.IsTrajectory (S.lorentzForce E B) x :=
  isTrajectory_lorentzForce_iff.mpr h

/-!

## C. The kinetic energy

-/

/-- The kinetic energy is a differentiable function of time along a trajectory. -/
lemma IsTrajectory.differentiable_kineticEnergy (h : S.IsTrajectory F x) :
    Differentiable ℝ fun t => S.kineticEnergy (∂ₜᵥ x t) :=
  (h.differentiable_velocity.norm_sq ℝ).const_mul _

/-- The rate of change of the kinetic energy is the power delivered by the force. -/
lemma IsTrajectory.deriv_kineticEnergy (h : S.IsTrajectory F x) (t : Time) :
    ∂ₜ (fun t => S.kineticEnergy (∂ₜᵥ x t)) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [S.deriv_kineticEnergy h.differentiable_velocity, S.deriv_momentum h.differentiable_velocity,
    h.newton_second_law]

/-!

## D. Conservation laws for the Lorentz force

These restate results of `ChargedParticle.IsSolution` for a trajectory under the Lorentz force.
They are transitional and are to be replaced by the results on `IsSolution` themselves.

-/

/-- The kinetic energy is `m ‖v‖² / 2`. -/
lemma kineticEnergy_eq_norm (v : EuclideanSpace ℝ (Fin 3)) :
    S.kineticEnergy v = S.mass * ‖v‖ ^ 2 / 2 := by
  rw [kineticEnergy]
  ring

/-- In electric and magnetic fields the kinetic energy changes at the rate `q ⟪E, v⟫`. -/
lemma IsTrajectory.deriv_kineticEnergy_lorentzForce (h : S.IsTrajectory (S.lorentzForce E B) x)
    (t : Time) : ∂ₜ (fun t => S.kineticEnergy (∂ₜᵥ x t)) t = S.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ :=
  (isTrajectory_lorentzForce_iff.mp h).deriv_kineticEnergy t

/-- The kinetic energy is constant in a magnetic field without an electric field. -/
lemma IsTrajectory.kineticEnergy_conserved_of_magnetic (h : S.IsTrajectory (S.lorentzForce 0 B) x)
    (t t' : Time) : S.kineticEnergy (∂ₜᵥ x t) = S.kineticEnergy (∂ₜᵥ x t') :=
  (isTrajectory_lorentzForce_iff.mp h).kineticEnergy_conserved t t'

/-- The speed is constant in a magnetic field without an electric field. -/
lemma IsTrajectory.norm_velocity_eq_of_magnetic (h : S.IsTrajectory (S.lorentzForce 0 B) x)
    (t t' : Time) : ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ :=
  (isTrajectory_lorentzForce_iff.mp h).norm_velocity_conserved t t'

/-- The energy has zero rate of change in a magnetic field and a static electric potential. -/
lemma IsTrajectory.deriv_energy_of_electrostatic {φ : Space → ℝ} (hφ : Differentiable ℝ φ)
    (h : S.IsTrajectory (S.lorentzForce (fun _ => -∇ φ) B) x) (t : Time) :
    ∂ₜ (fun t => S.energy φ (x t) (∂ₜᵥ x t)) t = 0 :=
  (isTrajectory_lorentzForce_iff.mp h).deriv_energy_eq_zero (fun _ => hφ _) t

/-- The energy is constant in a magnetic field and a static electric potential. -/
lemma IsTrajectory.energy_conserved_of_electrostatic {φ : Space → ℝ} (hφ : Differentiable ℝ φ)
    (h : S.IsTrajectory (S.lorentzForce (fun _ => -∇ φ) B) x) (t t' : Time) :
    S.energy φ (x t) (∂ₜᵥ x t) = S.energy φ (x t') (∂ₜᵥ x t') :=
  (isTrajectory_lorentzForce_iff.mp h).energy_conserved (fun _ => hφ _) t t'

end ChargedParticle

end ClassicalMechanics
