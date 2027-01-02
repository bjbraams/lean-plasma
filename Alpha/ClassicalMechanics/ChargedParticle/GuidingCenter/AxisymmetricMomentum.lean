/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.GuidingCenter.Basic
public import PhyslibAlpha.SpaceAndTime.Space.Axisymmetric
import Alpha.SpaceAndTime.Time.AxialMoment
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The canonical angular momentum of a guiding center

The canonical angular momentum of the guiding center is constant in axisymmetric fields.

## i. Overview

The guiding center has the canonical momentum `q A + m u b`, where `u` is the parallel velocity and
`b` is the direction of the magnetic field. In fields with rotational symmetry about the `z` axis
the moment of this vector about the axis is an exact constant of the reduced motion. It differs from
the canonical angular momentum of the particle.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.canonicalAngularMomentum_eq` : The
  canonical angular momentum of the guiding center is constant.

## iii. Table of contents

- A. The conservation law

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix TimeAndSpace

namespace ChargedParticle

variable {s : ChargedParticle} {φ : Time → Space → ℝ} {A : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-!

## A. The conservation law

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
  obtain ⟨h0, h1, h2⟩ := (isAxisymmetricVector_iff_azimuthalDeriv
    (differentiable_fixedTime hA t)).mp (hAs t) (X t)
  obtain ⟨k0, k1, k2⟩ := (isAxisymmetricVector_iff_azimuthalDeriv
    (differentiable_fixedTime hb t)).mp (hbs t) (X t)
  have h3 := (isAxisymmetricScalar_iff_azimuthalDeriv (differentiable_fixedTime hφ t)).mp
    (hφs t) (X t)
  have h4 := (isAxisymmetricScalar_iff_azimuthalDeriv (differentiable_fixedTime hB t)).mp
    (hBs t) (X t)
  simp only [azimuthalDeriv] at h0 h1 h2 h3 h4 k0 k1 k2
  simp only [guidingCenterMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  linear_combination s.charge * (∂ₜᵥ X t 0 * h0 + ∂ₜᵥ X t 1 * h1 + ∂ₜᵥ X t 2 * h2 - h3) +
    s.mass * u t * (∂ₜᵥ X t 0 * k0 + ∂ₜᵥ X t 1 * k1 + ∂ₜᵥ X t 2 * k2) - μ t * h4

end ChargedParticle

end ClassicalMechanics
