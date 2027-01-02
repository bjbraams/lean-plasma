/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The fields of a scalar and a vector potential

The electric and the magnetic field in terms of the potentials in three dimensions.

## i. Overview

The electric and magnetic fields are given by potentials as `E = -∇ φ - ∂A/∂t` and `B = ∇ ⨯ A`. The
definitions do not contain the speed of light. They agree with the fields of the electromagnetic
potential of Physlib that has the components `φ` and `A`. The potentials `φ - ∂χ/∂t` and `A + ∇ χ`
give the same fields for every function `χ`.

## ii. Key results

- `Electromagnetism.electricFieldOfPotentials` : The electric field.
- `Electromagnetism.magneticFieldOfPotential` : The magnetic field.
- `Electromagnetism.ofPotentials_electricField_eq`,
  `Electromagnetism.ofPotentials_magneticField_eq` : The agreement with Physlib.
- `Electromagnetism.magneticFieldOfPotential_gauge`,
  `Electromagnetism.electricFieldOfPotentials_gauge` : The fields do not depend on the gauge.

## iii. Table of contents

- A. Fields from potentials
- B. Gauge transformations

## iv. References

* None.
-/

@[expose] public section

namespace Electromagnetism

open Time Space

/-!

## A. Fields from potentials

-/

/-- The electric field `-∇ φ - ∂A/∂t` of the scalar potential `φ` and the vector potential `A`. This
is the electric field of the electromagnetic potential of Physlib with these components, see
`Electromagnetism.ofPotentials_electricField_eq`. The speed of light does not occur in it. -/
noncomputable def electricFieldOfPotentials (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) : ElectricField :=
  fun t x => -(∇ (φ t) x) - ∂ₜ (fun t => A t x) t

/-- The magnetic field `∇ ⨯ A` of the vector potential `A`, see
`Electromagnetism.ofPotentials_magneticField_eq`. -/
noncomputable def magneticFieldOfPotential (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    MagneticField := fun t x => (∇ ⨯ (A t)) x

/-- The electric field of the electromagnetic potential with the components `φ` and `A`. -/
lemma ofPotentials_electricField_eq (c : SpeedOfLight) (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    (ElectromagneticPotential.ofPotentials c φ A).electricField c =
      electricFieldOfPotentials φ A := by
  rw [ElectromagneticPotential.electricField_eq,
    ElectromagneticPotential.ofPotentials_scalarPotential,
    ElectromagneticPotential.ofPotentials_vectorPotential]
  rfl

/-- The magnetic field of the electromagnetic potential with the components `φ` and `A`. -/
lemma ofPotentials_magneticField_eq (c : SpeedOfLight) (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    (ElectromagneticPotential.ofPotentials c φ A).magneticField c =
      magneticFieldOfPotential A := by
  rw [ElectromagneticPotential.magneticField_eq,
    ElectromagneticPotential.ofPotentials_vectorPotential]
  rfl

/-!

## B. Gauge transformations

-/

section Gauge

open TimeAndSpace

variable {φ χ : Time → Space → ℝ} {A : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-- The magnetic field does not change when the gradient of a function is added to the vector
potential. -/
lemma magneticFieldOfPotential_gauge (hA : Differentiable ℝ ↿A) (hχ : ContDiff ℝ 2 ↿χ) :
    magneticFieldOfPotential (fun t x => A t x + ∇ (χ t) x) = magneticFieldOfPotential A := by
  funext t x
  have hAx : Differentiable ℝ (A t) :=
    differentiable_fixedTime hA t
  have hχx : ContDiff ℝ 2 (χ t) := contDiff_fixedTime hχ _
  have hg : Differentiable ℝ (∇ (χ t)) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ (χ t) x (basis i) :=
      (hχx.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have h := curl_add (A t) (∇ (χ t)) hAx hg
  rw [curl_of_grad_eq_zero _ hχx, add_zero] at h
  exact congrFun h x

/-- The electric field does not change when the time derivative of a function is subtracted from
the scalar potential and its gradient is added to the vector potential. -/
lemma electricFieldOfPotentials_gauge (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (hχ : ContDiff ℝ 2 ↿χ) :
    electricFieldOfPotentials (fun t x => φ t x - ∂ₜ (fun t => χ t x) t)
      (fun t x => A t x + ∇ (χ t) x) = electricFieldOfPotentials φ A := by
  funext t x
  have hφx : DifferentiableAt ℝ (φ t) x :=
    (differentiable_fixedTime hφ t) x
  have hAt : DifferentiableAt ℝ (fun t => A t x) t :=
    (differentiable_fixedPosition hA x) t
  have hχt := time_deriv_differentiable_space hχ t
  have hgi (i : Fin 3) := space_deriv_differentiable_time (i := i) hχ x
  have hg : DifferentiableAt ℝ (fun t => ∇ (χ t) x) t :=
    (differentiable_euclidean.mpr hgi) t
  ext i
  have h1 : ∂[i] (fun x => φ t x - ∂ₜ (fun t => χ t x) t) x =
      ∂[i] (φ t) x - ∂[i] (fun x => ∂ₜ (fun t => χ t x) t) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_sub hφx (hχt x)]
    rfl
  have h2 : ∂ₜ (fun t => A t x + ∇ (χ t) x) t i =
      ∂ₜ (fun t => A t x) t i + ∂ₜ (fun t => ∂[i] (χ t) x) t := by
    have hgrad : ∂ₜ (fun t => ∇ (χ t) x) t i = ∂ₜ (fun t => ∂[i] (χ t) x) t :=
      (Time.deriv_euclid (fun t => (differentiable_euclidean.mpr hgi) t) t).symm
    rw [← hgrad, Time.deriv_eq, fderiv_fun_add hAt hg]
    rfl
  simp only [electricFieldOfPotentials, PiLp.sub_apply, PiLp.neg_apply, grad_apply, h1, h2,
    time_deriv_comm_space_deriv hχ]
  ring

end Gauge

end Electromagnetism
