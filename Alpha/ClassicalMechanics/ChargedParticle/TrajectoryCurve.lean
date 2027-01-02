/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
public import Mathlib.Analysis.Calculus.Deriv.Mul
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# The motion of a particle as a curve in a vector space

The position vector and the velocity as functions of a real time coordinate.

## i. Overview

Estimates for the motion of a particle over an interval of time use the mean value inequality for
functions of a real variable. This module describes a path in space by its position vector as a
function of a real time coordinate. The derivative of the position vector is the velocity, and in a
static magnetic field without electric field the derivative of the velocity is
`(q / m) v ⨯ B(x)`.

## ii. Key results

- `ClassicalMechanics.positionCurve` : The position vector as a function of a real time coordinate.
- `ClassicalMechanics.hasDerivAt_positionCurve` : Its derivative is the velocity.
- `ClassicalMechanics.ChargedParticle.IsSolution.hasDerivAt_velocityCurve` : The equation of motion
  in a static magnetic field.

## iii. Table of contents

- A. Paths in space
- B. The equation of motion

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. Paths in space

-/

/-- The position vector of the path `x` as a function of a real time coordinate. -/
noncomputable def positionCurve (x : Time → Space) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Space.basis.repr (x ⟨t⟩)

/-- The path in terms of its position vector. -/
lemma basis_repr_symm_positionCurve (x : Time → Space) (t : ℝ) :
    Space.basis.repr.symm (positionCurve x t) = x ⟨t⟩ := by
  rw [positionCurve, LinearIsometryEquiv.symm_apply_apply]

/-- The derivative of the position vector is the velocity. -/
lemma hasDerivAt_positionCurve {x : Time → Space} (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (positionCurve x) (∂ₜᵥ x ⟨t⟩) t := by
  have h1 : HasDerivAt (fun τ : ℝ => x ⟨τ⟩) (∂ₜ x ⟨t⟩) t :=
    Time.hasDerivAt_comp_toRealCLE_symm x t (hx _)
  have h2 := (Space.basis (d := 3)).repr.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  ext i
  rw [derivVec_space hx, deriv_space hx]
  simp [Space.basis_repr_apply]

/-!

## B. The equation of motion

-/

/-- In a static magnetic field the velocity satisfies `dv/dt = (q / m) v ⨯ B(x)`. -/
lemma ChargedParticle.IsSolution.hasDerivAt_velocityCurve {s : ChargedParticle} {x : Time → Space}
    {B : Space → EuclideanSpace ℝ (Fin 3)}
    (h : s.IsSolution 0 (fun _ => B) x) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ∂ₜᵥ x ⟨τ⟩)
      ((s.charge / s.mass) • (∂ₜᵥ x ⟨t⟩ ⨯ₑ₃ B (x ⟨t⟩))) t := by
  refine (hasDerivAt_comp_toRealCLE_symm _ t (h.differentiable_velocity _)).congr_deriv ?_
  have h1 := h.mass_smul_deriv_derivVec (toRealCLE.symm t)
  simp only [lorentzForce, Pi.zero_apply, zero_add] at h1
  rw [← inv_smul_smul₀ s.mass_ne_zero (∂ₜ (∂ₜᵥ x) (toRealCLE.symm t)), h1, smul_smul,
    inv_mul_eq_div]
  rfl

end ClassicalMechanics
