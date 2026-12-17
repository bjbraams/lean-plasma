/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.Trajectory
public import Plasma.Relativity.Special.ChargedParticle.Momentum
import Plasma.SpaceAndTime.Time.DerivativeIdentities
/-!

# Relativistic motion of a charged particle

Newton's equation for the relativistic momentum and the conservation of energy.

## i. Overview

In a fixed inertial frame a particle moves according to `dx/dt = v` and `dp/dt = F(t, x, v)`, where
the velocity `v = p / (γ m)` is a function of the momentum `p`. The equations differ from those of
nonrelativistic mechanics only in the relation between momentum and velocity. For a charged particle
`F` is the Lorentz force `q (E + v ⨯ B)`, in SI units. Radiation by the particle is neglected.

The motion is described by the position and the momentum together. The magnetic force does no work,
so that the kinetic energy `(γ - 1) m c²` changes at the rate `q ⟪E, v⟫`. The conservation laws are
those of nonrelativistic mechanics. In a magnetic field without an electric field the Lorentz factor
and the speed are constant. In a magnetic field and a static electric potential `φ` the energy
`(γ - 1) m c² + q φ(x)` is constant.

## ii. Key results

- `ChargedParticle.IsRelativisticTrajectory` : Solutions of the relativistic equation of motion.
- `ChargedParticle.IsRelativisticTrajectoryOn` : Solutions at the times in a given set.
- `ChargedParticle.IsRelativisticTrajectory.norm_velocity_lt` : The speed is less than the speed of
  light.
- `ChargedParticle.IsRelativisticTrajectory.deriv_kineticEnergy` : The kinetic energy changes at the
  rate given by the power of the force.
- `ChargedParticle.IsRelativisticTrajectory.lorentzFactor_conserved_of_magnetic` : The Lorentz
  factor is constant in a magnetic field without an electric field.
- `ChargedParticle.IsRelativisticTrajectory.energy_conserved_of_electrostatic` : The energy is
  constant in a magnetic field and a static electric potential.

## iii. Table of contents

- A. The equation of motion
- B. The kinetic energy
- C. Motion in a magnetic field
- D. Motion in a magnetic field and a static electric potential

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, sections 12.1 and 12.2,
  equation (12.1) on page 579 for the equation of motion and equation (12.37) on page 585 for the
  constant energy in a magnetic field. Gaussian units are used there. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma


open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

/-!

## A. The equation of motion

-/

/-- The position `x` and the momentum `p` are a relativistic trajectory of a particle of species `s`
under the force `F t x v`, which may depend on time, position and velocity. The velocity is that
of a particle with the momentum `p`, and the rate of change of the momentum is the force. -/
structure IsRelativisticTrajectory (s : ChargedParticle) (c : SpeedOfLight)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) (p : Time → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The momentum is a differentiable function of time. -/
  differentiable_momentum : Differentiable ℝ p
  /-- The rate of change of the position is the velocity `p / (γ m)`. -/
  velocity_eq : ∀ t, ∂ₜᵥ x t = s.relativisticVelocity c (p t)
  /-- The rate of change of the momentum is the force. -/
  newton_second_law : ∀ t, ∂ₜ p t = F t (x t) (∂ₜᵥ x t)

/-- The position `x` and the momentum `p` are a relativistic trajectory of a particle of species `s`
under the force `F t x v` at the times in the set `I`. This is needed for motion that cannot be
continued to all times. -/
structure IsRelativisticTrajectoryOn (s : ChargedParticle) (c : SpeedOfLight)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (I : Set Time)
    (x : Time → Space) (p : Time → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiableAt_position : ∀ t ∈ I, DifferentiableAt ℝ x t
  /-- The momentum is a differentiable function of time. -/
  differentiableAt_momentum : ∀ t ∈ I, DifferentiableAt ℝ p t
  /-- The rate of change of the position is the velocity `p / (γ m)`. -/
  velocity_eq : ∀ t ∈ I, ∂ₜᵥ x t = s.relativisticVelocity c (p t)
  /-- The rate of change of the momentum is the force. -/
  newton_second_law : ∀ t ∈ I, ∂ₜ p t = F t (x t) (∂ₜᵥ x t)

/-- A relativistic trajectory is a relativistic trajectory at all times. -/
lemma isRelativisticTrajectoryOn_univ {s : ChargedParticle} {c : SpeedOfLight}
    {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)} :
    s.IsRelativisticTrajectoryOn c F Set.univ x p ↔ s.IsRelativisticTrajectory c F x p :=
  ⟨fun h => ⟨fun t => h.1 t trivial, fun t => h.2 t trivial, fun t => h.3 t trivial,
    fun t => h.4 t trivial⟩, fun h => ⟨fun t _ => h.1 t, fun t _ => h.2 t, fun t _ => h.3 t,
    fun t _ => h.4 t⟩⟩

/-- The total energy `(γ - 1) m c² + q φ(x)`, without the rest energy, of a particle of species `s`
with the position `x` and the momentum `p` in the static electric potential `φ`. -/
noncomputable def relativisticEnergy (s : ChargedParticle) (c : SpeedOfLight) (φ : Space → ℝ)
    (x : Space) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.relativisticKineticEnergy c p + s.charge * φ x

namespace IsRelativisticTrajectory

variable {s : ChargedParticle} {c : SpeedOfLight} {x : Time → Space}
  {p : Time → EuclideanSpace ℝ (Fin 3)}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {E : ElectricField} {B : MagneticField}

/-- The speed along a relativistic trajectory is less than the speed of light. -/
lemma norm_velocity_lt (h : s.IsRelativisticTrajectory c F x p) (t : Time) : ‖∂ₜᵥ x t‖ < c := by
  rw [h.velocity_eq]
  exact s.norm_relativisticVelocity_lt c _

/-- The momentum along a relativistic trajectory is determined by the velocity. -/
lemma momentum_eq (h : s.IsRelativisticTrajectory c F x p) (t : Time) :
    p t = s.relativisticMomentum c (∂ₜᵥ x t) := by
  rw [h.velocity_eq, relativisticMomentum_relativisticVelocity]

/-!

## B. The kinetic energy

-/

/-- The rate of change of the relativistic kinetic energy is the power delivered by the force. -/
lemma deriv_kineticEnergy (h : s.IsRelativisticTrajectory c F x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticKineticEnergy c (p t)) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [deriv_relativisticKineticEnergy h.differentiable_momentum, h.newton_second_law,
    ← h.velocity_eq]

/-- In electric and magnetic fields the relativistic kinetic energy changes at the rate
`q ⟪E, v⟫`. -/
lemma deriv_kineticEnergy_lorentzForce
    (h : s.IsRelativisticTrajectory c (s.lorentzForce E B) x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticKineticEnergy c (p t)) t = s.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [h.deriv_kineticEnergy, inner_lorentzForce_velocity]

/-!

## C. Motion in a magnetic field

-/

/-- The relativistic kinetic energy is constant in a magnetic field without an electric field. -/
lemma kineticEnergy_conserved_of_magnetic
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    s.relativisticKineticEnergy c (p t) = s.relativisticKineticEnergy c (p t') := by
  refine Time.eq_of_deriv_eq_zero
    (differentiable_relativisticKineticEnergy h.differentiable_momentum) (fun t => ?_) t t'
  rw [h.deriv_kineticEnergy_lorentzForce]
  simp

/-- The magnitude of the momentum is constant in a magnetic field without an electric field. -/
lemma norm_momentum_conserved_of_magnetic
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) : ‖p t‖ = ‖p t'‖ :=
  (s.relativisticKineticEnergy_eq_iff c _ _).mp (h.kineticEnergy_conserved_of_magnetic t t')

/-- The Lorentz factor is constant in a magnetic field without an electric field. -/
lemma lorentzFactor_conserved_of_magnetic
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    s.lorentzFactor c (p t) = s.lorentzFactor c (p t') :=
  (s.lorentzFactor_eq_iff c _ _).mpr (h.norm_momentum_conserved_of_magnetic t t')

/-- The speed is constant in a magnetic field without an electric field. -/
lemma norm_velocity_conserved_of_magnetic
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ := by
  rw [h.velocity_eq, h.velocity_eq, relativisticVelocity, relativisticVelocity, norm_smul,
    norm_smul, h.lorentzFactor_conserved_of_magnetic t t',
    h.norm_momentum_conserved_of_magnetic t t']

/-!

## D. Motion in a magnetic field and a static electric potential

-/

/-- The energy `(γ - 1) m c² + q φ(x)` has zero rate of change in a magnetic field, which may depend
on time and space, and an electric field `-∇ φ` whose potential does not depend on time. The
potential has to be differentiable only at the points of the trajectory. -/
lemma deriv_energy_of_electrostatic {φ : Space → ℝ} (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (fun _ => -∇ φ) B) x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticEnergy c φ (x t) (p t)) t = 0 := by
  have hP : Differentiable ℝ fun t => φ (x t) :=
    fun t => (hφ t).comp t (h.differentiable_position t)
  simp only [relativisticEnergy, mul_comm s.charge]
  rw [Time.deriv_add _ _ (differentiable_relativisticKineticEnergy h.differentiable_momentum t)
      (hP.mul_const _ t), Time.deriv_mul_const _ _ (hP t), h.deriv_kineticEnergy_lorentzForce,
    Time.deriv_comp_path (hφ t) h.differentiable_position, Pi.neg_apply, inner_neg_left]
  ring

/-- The energy `(γ - 1) m c² + q φ(x)` is constant in a magnetic field, which may depend on time and
space, and an electric field `-∇ φ` whose potential does not depend on time. -/
lemma energy_conserved_of_electrostatic {φ : Space → ℝ} (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (fun _ => -∇ φ) B) x p) (t t' : Time) :
    s.relativisticEnergy c φ (x t) (p t) = s.relativisticEnergy c φ (x t') (p t') := by
  have hP : Differentiable ℝ fun t => φ (x t) :=
    fun t => (hφ t).comp t (h.differentiable_position t)
  exact Time.eq_of_deriv_eq_zero
    ((differentiable_relativisticKineticEnergy h.differentiable_momentum).add (hP.const_mul _))
    (h.deriv_energy_of_electrostatic hφ) t t'

end IsRelativisticTrajectory

end ChargedParticle

end ClassicalMechanics
