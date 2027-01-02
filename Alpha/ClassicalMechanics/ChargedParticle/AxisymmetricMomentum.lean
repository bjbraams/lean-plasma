/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
public import PhyslibAlpha.SpaceAndTime.Space.Axisymmetric
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.Time.AxialMoment
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The canonical angular momentum in an axisymmetric field

The canonical angular momentum is constant in fields with rotational symmetry.

## i. Overview

In fields with rotational symmetry about the `z` axis the canonical angular momentum
`P = m R v_φ + q ψ` of a particle is constant. Here `R` is the distance from the axis, `v_φ` is the
azimuthal velocity and `ψ = R A_φ` is the poloidal flux function. The potentials may depend on time.

The constancy of `P` limits the excursion of the particle from a surface of constant `ψ`. If the
speed is at most `v` and the distance from the axis is at most `R`, then `ψ` differs from `P / q` by
at most `m R v / |q|`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.canonicalAngularMomentum` : The canonical angular momentum.
- `ClassicalMechanics.ChargedParticle.IsSolution.canonicalAngularMomentum_eq` : It is constant.
- `Electromagnetism.poloidalFlux` : The poloidal flux function.
- `ClassicalMechanics.ChargedParticle.abs_poloidalFlux_sub_le` : The bound on the excursion.

## iii. Table of contents

- A. The canonical angular momentum of a particle
- B. Excursions from a flux surface

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix TimeAndSpace

/-!

## A. The canonical angular momentum of a particle

-/

namespace ChargedParticle

variable {s : ChargedParticle} {c : SpeedOfLight} {φ : Time → Space → ℝ}
  {A : Time → Space → EuclideanSpace ℝ (Fin 3)} {x : Time → Space}

variable (s) in
/-- The canonical angular momentum, the moment about the `z` axis of the canonical momentum. -/
noncomputable def canonicalAngularMomentum (A : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  axialMoment x (s.canonicalMomentum A t x v)

/-- The canonical angular momentum is the angular momentum `m R v_φ` plus the charge times the
poloidal flux function `R A_φ`. -/
lemma canonicalAngularMomentum_eq_add (A : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : s.canonicalAngularMomentum A t x v =
      s.mass * axialMoment x v + s.charge * axialMoment x (A t x) := by
  simp only [canonicalAngularMomentum, axialMoment, canonicalMomentum, momentum, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

namespace IsSolution

/-- The canonical angular momentum is constant if the potentials have rotational symmetry. -/
lemma canonicalAngularMomentum_eq (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (h : s.IsSolution ((ElectromagneticPotential.ofPotentials c φ A).electricField c)
      ((ElectromagneticPotential.ofPotentials c φ A).magneticField c) x)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hAs : ∀ t, IsAxisymmetricVector (A t)) (t t' : Time) :
    s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) =
      s.canonicalAngularMomentum A t' (x t') (∂ₜᵥ x t') := by
  have hx := h.differentiable_position
  have hv := h.differentiable_velocity
  have hAi (i : Fin 3) : Differentiable ℝ fun t => A t (x t) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA).comp (differentiable_id.prodMk hx)
  have hPi (i : Fin 3) : Differentiable ℝ fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i := by
    have hvi : Differentiable ℝ fun t => ∂ₜᵥ x t i := by fun_prop
    simp only [canonicalMomentum, momentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (hvi.const_mul _).add ((hAi i).const_mul _)
  have hd : Differentiable ℝ fun t => s.canonicalAngularMomentum A t (x t) (∂ₜᵥ x t) := by
    have hxi (i : Fin 3) : Differentiable ℝ fun t => x t i := by fun_prop
    exact ((hxi 0).mul (hPi 1)).sub ((hxi 1).mul (hPi 0))
  refine Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t'
  simp only [canonicalAngularMomentum]
  rw [deriv_axialMoment hx hPi, h.deriv_canonicalMomentum hA, h.deriv_canonicalMomentum hA]
  obtain ⟨h0, h1, h2⟩ := (isAxisymmetricVector_iff_azimuthalDeriv
    (differentiable_fixedTime hA t)).mp (hAs t) (x t)
  have h3 := (isAxisymmetricScalar_iff_azimuthalDeriv (differentiable_fixedTime hφ t)).mp
    (hφs t) (x t)
  simp only [azimuthalDeriv] at h0 h1 h2 h3
  simp only [canonicalMomentum, momentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  linear_combination s.charge * (∂ₜᵥ x t 0 * h0 + ∂ₜᵥ x t 1 * h1 + ∂ₜᵥ x t 2 * h2 - h3)

end IsSolution

/-!

## B. Excursions from a flux surface

-/

/-- The poloidal flux function `R A_φ` of the vector potential `A`. -/
noncomputable def _root_.Electromagnetism.poloidalFlux (A : Space → EuclideanSpace ℝ (Fin 3))
    (x : Space) : ℝ := axialMoment x (A x)

/-- The poloidal flux at the position `x` differs from `P / q` by at most `m R v / |q|`, where `P`
is the canonical angular momentum of a particle at `x` with the velocity `v`, `R` is a bound on the
distance from the axis and `v` is a bound on the speed. -/
lemma abs_poloidalFlux_sub_le (hq : s.charge ≠ 0) {Rmax vmax : ℝ} {t : Time} {x : Space}
    {v : EuclideanSpace ℝ (Fin 3)} (hR : √(x 0 ^ 2 + x 1 ^ 2) ≤ Rmax) (hv : ‖v‖ ≤ vmax) :
    |poloidalFlux (A t) x - s.canonicalAngularMomentum A t x v / s.charge| ≤
      s.mass * Rmax * vmax / |s.charge| := by
  have hm := s.mass_pos
  have h1 : poloidalFlux (A t) x - s.canonicalAngularMomentum A t x v / s.charge =
      -(s.mass * axialMoment x v) / s.charge := by
    rw [canonicalAngularMomentum_eq_add, poloidalFlux]
    field_simp
    ring
  rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos hm, mul_assoc]
  have h2 := (abs_axialMoment_le x v).trans
    (mul_le_mul hR hv (norm_nonneg _) ((Real.sqrt_nonneg _).trans hR))
  gcongr

end ChargedParticle

end ClassicalMechanics
