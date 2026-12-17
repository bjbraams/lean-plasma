/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.GuidingCenter.Basic
import Plasma.VectorCalculus.TimeDerivative
/-!

# The canonical angular momentum in an axisymmetric field

The canonical angular momentum is constant in fields with rotational symmetry.

## i. Overview

In fields with rotational symmetry about the `z` axis the canonical angular momentum
`P = m R v_φ + q ψ` of a particle is constant. Here `R` is the distance from the axis, `v_φ` is the
azimuthal velocity and `ψ = R A_φ` is the poloidal flux function. The potentials may depend on time.

The constancy of `P` limits the excursion of the particle from a surface of constant `ψ`. If the
speed is at most `v` and the distance from the axis is at most `R`, then `ψ` differs from `P / q` by
at most `m R v / |q|`. In static fields the speed is bounded by the energy if the potential energy
has a lower bound.

The guiding center has a separate canonical angular momentum, the moment about the axis of
`q A + m u b`. It is an exact constant of the reduced motion.

## ii. Key results

- `ClassicalMechanics.IsAxisymmetricScalar`, `ClassicalMechanics.IsAxisymmetricVector` : Fields with
  rotational symmetry.
- `ClassicalMechanics.ChargedParticle.canonicalAngularMomentum` : The canonical angular momentum.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.canonicalAngularMomentum_eq` : It is constant.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.abs_poloidalFlux_sub_le` : The bound on the
  excursion.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.norm_velocity_le` : The bound on the speed.
- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.canonicalAngularMomentum_eq` : The
  canonical angular
  momentum of the guiding center is constant.

## iii. Table of contents

- A. Rotational symmetry
- B. The canonical angular momentum of a particle
- C. Excursions from a flux surface
- D. The guiding center

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. Rotational symmetry

-/

/-- The derivative `x ∂_y f - y ∂_x f` of a function with respect to the angle about the `z` axis.
-/
noncomputable def angularDeriv (f : Space → ℝ) (x : Space) : ℝ :=
  x 0 * ∂[1] f x - x 1 * ∂[0] f x

/-- The scalar field `f` has rotational symmetry about the `z` axis. -/
def IsAxisymmetricScalar (f : Space → ℝ) : Prop := ∀ x, angularDeriv f x = 0

/-- The vector field `v` has rotational symmetry about the `z` axis. Its Cartesian components rotate
with the angle. -/
structure IsAxisymmetricVector (v : Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The rotation of the first component. -/
  zero : ∀ x, angularDeriv (fun x => v x 0) x = -v x 1
  /-- The rotation of the second component. -/
  one : ∀ x, angularDeriv (fun x => v x 1) x = v x 0
  /-- The third component does not change. -/
  two : ∀ x, angularDeriv (fun x => v x 2) x = 0

/-- The moment `x v_y - y v_x` of a vector about the `z` axis. For the vector potential this is the
poloidal flux function `R A_φ`. -/
noncomputable def axialMoment (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * v 1 - x 1 * v 0

/-- The moment about the axis is at most the product of the distance from the axis and the length of
the vector. -/
lemma abs_axialMoment_le (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    |axialMoment x v| ≤ √(x 0 ^ 2 + x 1 ^ 2) * ‖v‖ := by
  have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_three]
    ring
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), h1, axialMoment]
  nlinarith [sq_nonneg (x 0 * v 0 + x 1 * v 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (v 2)),
    mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (v 2))]

/-- The time derivative of the axial moment `x P_y - y P_x` of a momentum along a path, by the
product rule. -/
private lemma deriv_axialMoment {x : Time → Space} (hx : Differentiable ℝ x)
    {P : Time → EuclideanSpace ℝ (Fin 3)} (hP : ∀ i, Differentiable ℝ fun t => P t i) (t : Time) :
    ∂ₜ (fun t => axialMoment (x t) (P t)) t =
      x t 0 * ∂ₜ (fun t => P t 1) t + ∂ₜᵥ x t 0 * P t 1 -
        (x t 1 * ∂ₜ (fun t => P t 0) t + ∂ₜᵥ x t 1 * P t 0) := by
  have hxi (i : Fin 3) : DifferentiableAt ℝ (fun t => x t i) t := by fun_prop
  have h := (((hxi 0).hasFDerivAt.mul (hP 1 t).hasFDerivAt).fun_sub
    ((hxi 1).hasFDerivAt.mul (hP 0 t).hasFDerivAt)).fderiv
  simp only [axialMoment]
  rw [Time.deriv_eq]
  refine (congrArg (fun L => L 1) h).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq,
    derivVec_space hx]
  ring

/-!

## B. The canonical angular momentum of a particle

-/

namespace ChargedParticle

variable {s : ChargedParticle} {φ : Time → Space → ℝ} {A : Time → Space → EuclideanSpace ℝ (Fin 3)}
  {x : Time → Space}

variable (s) in
/-- The canonical angular momentum `m R v_φ + q R A_φ` about the `z` axis. -/
noncomputable def canonicalAngularMomentum (A : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.mass * axialMoment x v + s.charge * axialMoment x (A t x)

namespace IsTrajectory

/-- The canonical angular momentum is constant if the potentials have rotational symmetry. -/
lemma canonicalAngularMomentum_eq (hA : Differentiable ℝ ↿A)
    (h : s.IsTrajectory (s.lorentzForce (electricFieldOfPotentials φ A)
      (magneticFieldOfPotential A)) x)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hAs : ∀ t, IsAxisymmetricVector (A t)) (t t' : Time) :
    s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) =
      s.canonicalAngularMomentum A t' (x t') (∂ₜᵥ x t') := by
  have hx := h.differentiable_position
  have hv := h.differentiable_velocity
  have hAi (i : Fin 3) : Differentiable ℝ fun t => A t (x t) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA).comp (differentiable_id.prodMk hx)
  have hPi (i : Fin 3) : Differentiable ℝ fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i := by
    have hvi : Differentiable ℝ fun t => ∂ₜᵥ x t i := by fun_prop
    simp only [canonicalMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (hvi.const_mul _).add ((hAi i).const_mul _)
  have heq : (fun t => s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t)) =
      fun t => axialMoment (x t) (s.canonicalMomentum A t (x t) (∂ₜᵥ x t)) := by
    funext t
    simp only [canonicalAngularMomentum, axialMoment, canonicalMomentum, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hd : Differentiable ℝ fun t => s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) := by
    rw [heq]
    have hxi (i : Fin 3) : Differentiable ℝ fun t => x t i := by fun_prop
    exact ((hxi 0).mul (hPi 1)).sub ((hxi 1).mul (hPi 0))
  refine Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t'
  rw [heq, deriv_axialMoment hx hPi, h.deriv_canonicalMomentum hA, h.deriv_canonicalMomentum hA]
  have h0 := (hAs t).zero (x t)
  have h1 := (hAs t).one (x t)
  have h2 := (hAs t).two (x t)
  have h3 := hφs t (x t)
  simp only [angularDeriv] at h0 h1 h2 h3
  simp only [canonicalMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  linear_combination s.charge * (∂ₜᵥ x t 0 * h0 + ∂ₜᵥ x t 1 * h1 + ∂ₜᵥ x t 2 * h2 - h3)

/-!

## C. Excursions from a flux surface

-/

/-- The poloidal flux at the position of the particle differs from `P / q` by at most `m R v / |q|`,
where `R` is a bound on the distance from the axis and `v` is a bound on the speed. -/
lemma abs_poloidalFlux_sub_le (hq : s.charge ≠ 0) {Rmax vmax : ℝ} {t : Time}
    (hR : √(x t 0 ^ 2 + x t 1 ^ 2) ≤ Rmax) (hv : ‖∂ₜᵥ x t‖ ≤ vmax) :
    |axialMoment (x t) (A t (x t)) -
      s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) / s.charge| ≤
        s.mass * Rmax * vmax / |s.charge| := by
  have hm := s.mass_pos
  have h1 : axialMoment (x t) (A t (x t)) -
      s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) / s.charge =
        -(s.mass * axialMoment (x t) (∂ₜᵥ x t)) / s.charge := by
    rw [canonicalAngularMomentum]
    field_simp
    ring
  rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos hm, mul_assoc]
  have h2 := (abs_axialMoment_le (x t) (∂ₜᵥ x t)).trans
    (mul_le_mul hR hv (norm_nonneg _) ((Real.sqrt_nonneg _).trans hR))
  gcongr

/-- In a static electric potential the speed is bounded by the energy if the potential energy has
the lower bound `U`. -/
lemma norm_velocity_le {φ : Space → ℝ} {B : MagneticField} (hφ : Differentiable ℝ φ)
    (h : s.IsTrajectory (s.lorentzForce (fun _ => -∇ φ) B) x) {U : ℝ}
    (hU : ∀ x, U ≤ s.charge * φ x) (t₀ t : Time) :
    ‖∂ₜᵥ x t‖ ≤ √(2 * (s.kineticEnergy (∂ₜᵥ x t₀) + s.charge * φ (x t₀) - U) / s.mass) := by
  have hm := s.mass_pos
  have h1 := h.energy_conserved_of_electrostatic hφ t t₀
  have h2 := hU (x t)
  rw [energy, energy, kineticEnergy_eq_norm, potentialEnergy, potentialEnergy] at h1
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hm]
  linarith

end IsTrajectory

/-!

## D. The guiding center

-/

/-- The canonical angular momentum of the guiding center is constant if the potentials and the
direction and strength of the magnetic field have rotational symmetry. -/
lemma IsGuidingCenterMotion.canonicalAngularMomentum_eq
    {b : Time → Space → EuclideanSpace ℝ (Fin 3)} {B : Time → Space → ℝ} {X : Time → Space}
    {u μ θ : Time → ℝ} (h : s.IsGuidingCenterMotion φ A b B X u μ θ) (hφ : Differentiable ℝ ↿φ)
    (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hBs : ∀ t, IsAxisymmetricScalar (B t))
    (hAs : ∀ t, IsAxisymmetricVector (A t)) (hbs : ∀ t, IsAxisymmetricVector (b t)) (t t' : Time) :
    axialMoment (X t) (s.guidingCenterMomentum A b t (X t) (u t)) =
      axialMoment (X t') (s.guidingCenterMomentum A b t' (X t') (u t')) := by
  have hX := h.differentiable_position
  have hu := h.differentiable_velocity
  have hfi {f : Time → Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ ↿f) (i : Fin 3) :
      Differentiable ℝ fun t => f t (X t) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hf).comp (differentiable_id.prodMk hX)
  have hPi (i : Fin 3) :
      Differentiable ℝ fun t => s.guidingCenterMomentum A b t (X t) (u t) i := by
    simp only [guidingCenterMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ((hfi hA i).const_mul _).add ((hu.const_mul _).mul (hfi hb i))
  have hd : Differentiable ℝ fun t =>
      axialMoment (X t) (s.guidingCenterMomentum A b t (X t) (u t)) := by
    have hxi (i : Fin 3) : Differentiable ℝ fun t => X t i := by fun_prop
    exact ((hxi 0).mul (hPi 1)).sub ((hxi 1).mul (hPi 0))
  refine Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t'
  rw [deriv_axialMoment hX hPi, h.position_eq, h.position_eq,
    deriv_guidingCenterLagrangian_position hφ hA hb hB,
    deriv_guidingCenterLagrangian_position hφ hA hb hB]
  have h0 := (hAs t).zero (X t)
  have h1 := (hAs t).one (X t)
  have h2 := (hAs t).two (X t)
  have k0 := (hbs t).zero (X t)
  have k1 := (hbs t).one (X t)
  have k2 := (hbs t).two (X t)
  have h3 := hφs t (X t)
  have h4 := hBs t (X t)
  simp only [angularDeriv] at h0 h1 h2 h3 h4 k0 k1 k2
  simp only [guidingCenterMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  linear_combination s.charge * (∂ₜᵥ X t 0 * h0 + ∂ₜᵥ X t 1 * h1 + ∂ₜᵥ X t 2 * h2 - h3) +
    s.mass * u t * (∂ₜᵥ X t 0 * k0 + ∂ₜᵥ X t 1 * k1 + ∂ₜᵥ X t 2 * k2) - μ t * h4

end ChargedParticle

end ClassicalMechanics
