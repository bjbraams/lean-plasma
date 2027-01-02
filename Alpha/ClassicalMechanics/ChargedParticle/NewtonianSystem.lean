/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.TrajectoryCurve
public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Basic
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# A charged particle as a Newtonian system

The motion of a charged particle in given fields as a system of Newtonian point particles.

## i. Overview

Physlib describes point particles and the forces between them by a `NewtonianSystem`, with
coordinates in a reference frame. A solution of the equation of motion of a charged particle is a
path in `Space` as a function of `Time`, because the electric and magnetic fields are functions on
`Time` and `Space`. This module shows that the two descriptions agree. It defines a reference frame
at rest, in which the path of the charged particle is the position of a point particle. The Lorentz
force acts as an external force, so that a solution gives a Newtonian system with one particle and
no internal forces.

## ii. Key results

- `ClassicalMechanics.laboratoryFrame` : The frame at rest with the standard axes of space.
- `ClassicalMechanics.ChargedParticle.IsSolution.particle` : A solution as a point particle.
- `ClassicalMechanics.ChargedParticle.IsSolution.mass_smul_particle_acceleration` : Newton's
  second law for the point particle.
- `ClassicalMechanics.ChargedParticle.IsSolution.newtonianSystem` : A solution as a Newtonian
  system.

## iii. Table of contents

- A. The laboratory frame
- B. The point particle
- C. The Newtonian system

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space Electromagnetism ReferenceFrame PointParticle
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

namespace ChargedParticle.IsSolution

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField} {x : Time → Space}

/-!

## B. The point particle

-/

/-- The derivative of the position in the laboratory frame is the velocity. -/
lemma hasDerivAt_toLaboratoryFrame_position (h : S.IsSolution E B x) (t : ℝ) :
    HasDerivAt (fun t => toLaboratoryFrame (positionCurve x t)) (toLaboratoryFrame (∂ₜᵥ x ⟨t⟩)) t :=
  toLaboratoryFrame.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_positionCurve h.differentiable_position t)

/-- The derivative of the velocity in the laboratory frame is the acceleration. -/
lemma hasDerivAt_toLaboratoryFrame_velocity (h : S.IsSolution E B x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => toLaboratoryFrame (∂ₜᵥ x ⟨t⟩))
      (toLaboratoryFrame (∂ₜ (∂ₜᵥ x) ⟨t⟩)) t :=
  toLaboratoryFrame.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_comp_toRealCLE_symm _ t (h.differentiable_velocity _))

/-- A charged particle on the path `x`, as a point particle in the laboratory frame. -/
noncomputable def particle (h : S.IsSolution E B x) :
    laboratoryFrame.Particle where
  mass := ⟨S.mass, S.mass_pos⟩
  pos t := toLaboratoryFrame (positionCurve x t)
  pos_twice_differentiable := by
    have h1 : _root_.deriv (fun t => toLaboratoryFrame (positionCurve x t)) =
        fun t => toLaboratoryFrame (∂ₜᵥ x ⟨t⟩) :=
      funext fun t => (h.hasDerivAt_toLaboratoryFrame_position t).deriv
    exact ⟨fun t => (h.hasDerivAt_toLaboratoryFrame_position t).differentiableAt,
      h1 ▸ fun t => (h.hasDerivAt_toLaboratoryFrame_velocity t).differentiableAt⟩

/-- The velocity of the point particle is the velocity of the trajectory. -/
lemma particle_velocity (h : S.IsSolution E B x) (t : ℝ) :
    (h.particle).velocity t = toLaboratoryFrame (∂ₜᵥ x ⟨t⟩) :=
  (h.hasDerivAt_toLaboratoryFrame_position t).deriv

/-- The acceleration of the point particle is the acceleration of the trajectory. -/
lemma particle_acceleration (h : S.IsSolution E B x) (t : ℝ) :
    (h.particle).acceleration t = toLaboratoryFrame (∂ₜ (∂ₜᵥ x) ⟨t⟩) := by
  rw [Particle.acceleration, funext (h.particle_velocity)]
  exact (h.hasDerivAt_toLaboratoryFrame_velocity t).deriv

/-- Newton's second law for the point particle, with the Lorentz force at its position and
velocity. -/
lemma mass_smul_particle_acceleration (h : S.IsSolution E B x) (t : ℝ) :
    S.mass • (h.particle).acceleration t =
      toLaboratoryFrame (S.lorentzForce E B ⟨t⟩ (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)) := by
  rw [particle_acceleration, ← map_smul, h.mass_smul_deriv_derivVec]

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

/-- The Newtonian system of a charged particle on the path `x`. The Lorentz force is an external
force and there are no internal forces. -/
noncomputable def newtonianSystem (h : S.IsSolution E B x) :
    NewtonianSystem 3 where
  frame := laboratoryFrame
  frame_inertial := laboratoryFrame_isInertial
  particles := {h.particle}
  internalForces := 0
  externalForces := {⟨fun t => toLaboratoryFrame (S.lorentzForce E B ⟨t⟩ (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)),
    ⟨h.particle, ⟨0, by simp⟩⟩⟩}
  newton_second_law p := by
    have hp : p = ⟨h.particle, ⟨0, by simp⟩⟩ :=
      Fintype.card_le_one_iff.mp (by rw [Multiset.card_coe, Multiset.card_singleton]) _ _
    subst hp
    funext t
    exact (netForce_zero_singleton _ t).trans (h.mass_smul_particle_acceleration t).symm
  newton_third_law := rfl

end ChargedParticle.IsSolution

end ClassicalMechanics
