/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.TrajectoryCurve
public import Alpha.ClassicalMechanics.NewtonianTrajectory.Basic
public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Basic
import Alpha.SpaceAndTime.Time.Derivatives
/-!

# A Newtonian trajectory as a Newtonian system

The trajectory of a particle in a force field as a system of Newtonian point particles.

## i. Overview

Physlib describes point particles and the forces between them by a `NewtonianSystem`, with
coordinates in a reference frame. A `ClassicalMechanics.IsNewtonianTrajectory` is a path in `Space`
as a function of `Time`, because force fields such as the electric and magnetic fields are functions
on `Time` and `Space`. This module shows that the two descriptions agree. It defines a reference
frame at rest, in which the path of a particle of positive mass is the position of a point particle.
The force field acts as an external force, so that a trajectory gives a Newtonian system with one
particle and no internal forces.

## ii. Key results

- `ClassicalMechanics.laboratoryFrame` : The frame at rest with the standard axes of space.
- `ClassicalMechanics.IsNewtonianTrajectory.particle` : A trajectory as a point particle.
- `ClassicalMechanics.IsNewtonianTrajectory.mass_smul_deriv_derivVec` : Newton's second law for the
  point particle.
- `ClassicalMechanics.IsNewtonianTrajectory.newtonianSystem` : A trajectory as a Newtonian system.

## iii. Table of contents

- A. The laboratory frame
- B. The point particle
- C. The Newtonian system

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space ClassicalMechanics ReferenceFrame PointParticle
open scoped Classical

/-!

## A. The laboratory frame

-/

/-- The reference frame at rest at the origin of space, with the standard axes. -/
noncomputable def laboratoryFrame : ReferenceFrame 3 where
  timeOrigin := 0
  origin _ := 0
  origin_smooth := contMDiff_const
  basis _ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  basis_smooth _ := contMDiff_const
  gram_matrix_constant _ _ := rfl

/-- The laboratory frame is inertial. -/
lemma laboratoryFrame_isInertial : laboratoryFrame.IsInertial where
  velocity_constant _ _ := by
    simp only [ReferenceFrame.velocity, laboratoryFrame, mfderiv_const]
    rfl
  basis_constant _ _ := rfl

/-- The inertial property of the laboratory frame for use by type class inference. -/
instance : Fact laboratoryFrame.IsInertial := ⟨laboratoryFrame_isInertial⟩

/-- The axes of the laboratory frame are orthonormal. -/
lemma laboratoryFrame_orthonormal : laboratoryFrame.Orthonormal := fun _ => by
  simp [laboratoryFrame]

/-- The vector of the laboratory frame with the same components as a vector of space. -/
noncomputable def toLaboratoryFrame : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] laboratoryFrame.Vector :=
  (Vector.dispIsometry 0).symm.toContinuousLinearEquiv

namespace IsNewtonianTrajectory

variable {m : ℝ} {x : Time → Space}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-!

## B. The point particle

-/

/-- The derivative of the position in the laboratory frame is the velocity. -/
lemma hasDerivAt_toLaboratoryFrame_position (h : IsNewtonianTrajectory m F x) (t : ℝ) :
    HasDerivAt (fun t => toLaboratoryFrame (positionCurve x t)) (toLaboratoryFrame (∂ₜᵥ x ⟨t⟩)) t :=
  toLaboratoryFrame.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_positionCurve h.differentiable_position t)

/-- The derivative of the velocity in the laboratory frame is the acceleration. -/
lemma hasDerivAt_toLaboratoryFrame_velocity (h : IsNewtonianTrajectory m F x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => toLaboratoryFrame (∂ₜᵥ x ⟨t⟩))
      (toLaboratoryFrame (∂ₜ (∂ₜᵥ x) ⟨t⟩)) t :=
  toLaboratoryFrame.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_comp_toRealCLE_symm _ t (h.differentiable_velocity _))

/-- A particle of positive mass `m` on the trajectory `x`, as a point particle in the laboratory
frame. -/
noncomputable def particle (hm : 0 < m) (h : IsNewtonianTrajectory m F x) :
    laboratoryFrame.Particle where
  mass := ⟨m, hm⟩
  pos t := toLaboratoryFrame (positionCurve x t)
  pos_twice_differentiable := by
    have h1 : _root_.deriv (fun t => toLaboratoryFrame (positionCurve x t)) =
        fun t => toLaboratoryFrame (∂ₜᵥ x ⟨t⟩) :=
      funext fun t => (h.hasDerivAt_toLaboratoryFrame_position t).deriv
    exact ⟨fun t => (h.hasDerivAt_toLaboratoryFrame_position t).differentiableAt,
      h1 ▸ fun t => (h.hasDerivAt_toLaboratoryFrame_velocity t).differentiableAt⟩

/-- The velocity of the point particle is the velocity of the trajectory. -/
lemma particle_velocity (hm : 0 < m) (h : IsNewtonianTrajectory m F x) (t : ℝ) :
    (h.particle hm).velocity t = toLaboratoryFrame (∂ₜᵥ x ⟨t⟩) :=
  (h.hasDerivAt_toLaboratoryFrame_position t).deriv

/-- The acceleration of the point particle is the acceleration of the trajectory. -/
lemma particle_acceleration (hm : 0 < m) (h : IsNewtonianTrajectory m F x) (t : ℝ) :
    (h.particle hm).acceleration t = toLaboratoryFrame (∂ₜ (∂ₜᵥ x) ⟨t⟩) := by
  rw [Particle.acceleration, funext (h.particle_velocity hm)]
  exact (h.hasDerivAt_toLaboratoryFrame_velocity t).deriv

/-- Newton's second law for the point particle, with the force `F` at its position and velocity. -/
lemma mass_smul_deriv_derivVec (hm : 0 < m) (h : IsNewtonianTrajectory m F x) (t : ℝ) :
    m • (h.particle hm).acceleration t = toLaboratoryFrame (F ⟨t⟩ (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)) := by
  rw [particle_acceleration, ← map_smul, h.newton_second_law]

/-!

## C. The Newtonian system

-/

/-- A single external force is the net force on its target. -/
lemma _root_.ClassicalMechanics.ReferenceFrame.netForce_zero_singleton {d : ℕ}
    {frame : ReferenceFrame d} {Object : Type} (force : frame.Force Object) (t : ℝ) :
    netForce force.target 0 {force} t = force.value t := by
  rw [netForce, Finset.sum_filter, Finset.sum,
    Multiset.map_univ _ fun f : frame.Force Object => if f.target = force.target then f t else 0]
  simp

/-- The Newtonian system of one particle of positive mass `m` on the trajectory `x`. The force `F`
is an external force and there are no internal forces. -/
noncomputable def newtonianSystem (hm : 0 < m) (h : IsNewtonianTrajectory m F x) :
    NewtonianSystem 3 where
  frame := laboratoryFrame
  frame_inertial := laboratoryFrame_isInertial
  particles := {h.particle hm}
  internalForces := 0
  externalForces := {⟨fun t => toLaboratoryFrame (F ⟨t⟩ (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)),
    ⟨h.particle hm, ⟨0, by simp⟩⟩⟩}
  newton_second_law p := by
    have hp : p = ⟨h.particle hm, ⟨0, by simp⟩⟩ :=
      Fintype.card_le_one_iff.mp (by rw [Multiset.card_coe, Multiset.card_singleton]) _ _
    subst hp
    funext t
    exact (netForce_zero_singleton _ t).trans (h.mass_smul_deriv_derivVec hm t).symm
  newton_third_law := rfl

end IsNewtonianTrajectory

end ClassicalMechanics
