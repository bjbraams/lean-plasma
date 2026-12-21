/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Trajectory
public import Alpha.Electromagnetism.Kinematics.FieldsOfPotentials
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import Alpha.SpaceAndTime.Space.Derivatives.Curl
import Alpha.SpaceAndTime.Space.CrossProduct
import Alpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The canonical momentum of a charged particle

The momentum of a particle in given potentials and its conservation by symmetry.

## i. Overview

The electric and magnetic fields are given by potentials as `E = -∇ φ - ∂A/∂t` and `B = ∇ ⨯ A`. The
canonical momentum of a particle is `p = m v + q A(t, x)`. A component of the canonical momentum
changes at a rate given by the derivative of the potentials in the direction of that component.
It is therefore constant if the potentials do not depend on the corresponding coordinate, even when
they depend on time and the fields accelerate the particle. In an axisymmetric torus
the analogous statement for the toroidal angle limits the departure of a particle from a magnetic
surface.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.canonicalMomentum` : The canonical momentum.
- `ClassicalMechanics.ChargedParticle.IsSolution.deriv_canonicalMomentum` : The rate of change of
  the canonical momentum.
- `ClassicalMechanics.ChargedParticle.IsSolution.canonicalMomentum_eq_of_symmetric` : A component of
  the canonical momentum is constant if the potentials do not depend on the corresponding
  coordinate.

## iii. Table of contents

- A. The derivative of a field along a trajectory
- B. The canonical momentum

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable {s : ChargedParticle} {x : Time → Space} {φ : Time → Space → ℝ}
  {A : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-!

## A. The derivative of a field along a trajectory

-/

/-- The rate of change of a time-dependent scalar field along a differentiable path. -/
lemma deriv_field_path {x : Time → Space} (hx : Differentiable ℝ x) {f : Time → Space → ℝ}
    (hf : Differentiable ℝ ↿f) (t : Time) : ∂ₜ (fun t => f t (x t)) t =
      ∂ₜ (fun t' => f t' (x t)) t + ∑ j, ∂ₜᵥ x t j * ∂[j] (f t) (x t) := by
  have hcomp : HasFDerivAt (fun t => ↿f (t, x t))
      ((fderiv ℝ ↿f (t, x t)).comp ((ContinuousLinearMap.id ℝ Time).prod (fderiv ℝ x t))) t :=
    (hf (t, x t)).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hx t).hasFDerivAt)
  have hsplit : ((1 : Time), fderiv ℝ x t 1) = (1, 0) + (0, fderiv ℝ x t 1) := by simp
  have hsum : fderiv ℝ (f t) (x t) (fderiv ℝ x t 1) =
      ∑ j, ∂ₜᵥ x t j * ∂[j] (f t) (x t) := by
    rw [Space.fderiv_eq_sum_deriv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivVec_space hx, deriv_space hx, smul_eq_mul, Time.deriv_eq]
  have hval : ∂ₜ (fun t => f t (x t)) t = fderiv ℝ ↿f (t, x t) (1, fderiv ℝ x t 1) := by
    rw [Time.deriv_eq]
    exact congrArg (fun L => L 1) hcomp.fderiv
  rw [hval, hsplit, map_add, ← fderiv_time_eq_fderiv_curry f t 1 (x t) hf,
    ← fderiv_space_eq_fderiv_curry f t (x t) _ hf, hsum, Time.deriv_eq]

/-- The rate of change of a time-dependent scalar field along a trajectory. -/
lemma _root_.ClassicalMechanics.IsNewtonianTrajectory.deriv_field
    {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsNewtonianTrajectory s.mass F x) {f : Time → Space → ℝ} (hf : Differentiable ℝ ↿f)
    (t : Time) :
    ∂ₜ (fun t => f t (x t)) t =
      ∂ₜ (fun t' => f t' (x t)) t + ∑ j, ∂ₜᵥ x t j * ∂[j] (f t) (x t) :=
  deriv_field_path h.differentiable_position hf t

/-!

## B. The canonical momentum

-/

variable (s) in
/-- The canonical momentum `m v + q A(t, x)` of a particle of species `s`. -/
noncomputable def canonicalMomentum (A : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  s.mass • v + s.charge • A t x

/-- The rate of change of a component of the canonical momentum is given by the derivatives of the
potentials in the direction of that component. -/
lemma IsSolution.deriv_canonicalMomentum (hA : Differentiable ℝ ↿A)
    (h : s.IsSolution (electricFieldOfPotentials φ A) (magneticFieldOfPotential A) x) (t : Time)
    (i : Fin 3) :
    ∂ₜ (fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i) t =
      s.charge * (∑ j, ∂ₜᵥ x t j * ∂[i] (fun x => A t x j) (x t) - ∂[i] (φ t) (x t)) := by
  have hv := h.differentiable_velocity
  have hvi : Differentiable ℝ fun t => ∂ₜᵥ x t i := by fun_prop
  have hAi : Differentiable ℝ ↿(fun t x => A t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA
  have hAx : Differentiable ℝ fun t => A t (x t) i :=
    hAi.comp (differentiable_id.prodMk h.differentiable_position)
  have hAt : Differentiable ℝ fun t' => A t' (x t) :=
    differentiable_fixedPosition hA _
  have hnewton := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) (h.mass_smul_deriv_derivVec t)
  simp only [lorentzForce, electricFieldOfPotentials, magneticFieldOfPotential, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, cross_curl_apply, smul_eq_mul] at hnewton
  have hgrad : (∇ (φ t) (x t)) i = ∂[i] (φ t) (x t) := rfl
  simp only [canonicalMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Time.deriv_eq, fderiv_fun_add ((hvi t).const_mul _) ((hAx t).const_mul _),
    fderiv_const_mul (hvi t), fderiv_const_mul (hAx t), _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, ← Time.deriv_eq, ← Time.deriv_eq, h.isNewtonianTrajectory.deriv_field hAi,
    smul_eq_mul, smul_eq_mul, Time.deriv_euclid hv, hnewton, hgrad, Time.deriv_euclid hAt]
  ring

/-- A component of the canonical momentum is constant if the potentials do not depend on the
corresponding coordinate. The potentials may depend on time. -/
lemma IsSolution.canonicalMomentum_eq_of_symmetric (hA : Differentiable ℝ ↿A) {i : Fin 3}
    (hAi : ∀ t x j, ∂[i] (fun x => A t x j) x = 0) (hφi : ∀ t x, ∂[i] (φ t) x = 0)
    (h : s.IsSolution (electricFieldOfPotentials φ A) (magneticFieldOfPotential A) x)
    (t t' : Time) :
    s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i =
      s.canonicalMomentum A t' (x t') (∂ₜᵥ x t') i := by
  refine Time.eq_of_deriv_eq_zero (f := fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i)
    ?_ (fun t => ?_) t t'
  · have hp : Differentiable ℝ fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) :=
      (h.differentiable_velocity.const_smul s.mass).add
        ((hA.comp (differentiable_id.prodMk h.differentiable_position)).const_smul s.charge)
    fun_prop
  · rw [h.deriv_canonicalMomentum hA]
    simp [hAi, hφi]

end ChargedParticle

end ClassicalMechanics
