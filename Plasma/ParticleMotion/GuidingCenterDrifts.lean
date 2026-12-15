/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Magnetohydrodynamics.DisplacementEnergy
public import Plasma.ParticleMotion.GuidingCenterLiouville
public import Plasma.ParticleMotion.UniformField
import Plasma.Magnetohydrodynamics.Basic
/-!

# The drifts of a guiding center

## i. Overview

The velocity of a guiding center in the field `B b` with `|b| = 1` consists of the velocity `u`
along the field and a drift across the field. The drift is the one that a constant force `G` causes
in a uniform field, `G × b / (q B)`, multiplied by the factor `B / B*∥`. The force is
`G = q E - μ ∇B - m u² (b ⬝ ∇) b - m u ∂b/∂t`. Its terms give

- the electric drift `E × b / B`,
- the gradient drift `(μ / (q B)) b × ∇B`,
- the curvature drift `(m u² / (q B)) b × (b ⬝ ∇) b`,
- a drift `(m u / (q B)) b × ∂b/∂t`, which vanishes in a static field.

This decomposition is exact for the guiding-center equations. The factor is given by
`B*∥ / B = 1 + (u / Ω) b ⬝ (∇ × b)`, where `Ω` is the gyrofrequency. The second term is the ratio
of the parallel gyroradius `u / Ω` to the length on which the field lines are twisted. If this ratio
is at most `r < 1`, then the usual drift formula has a relative error of at most `r / (1 - r)`.

## ii. Key results

- `Plasma.curl_direction_eq` : The curl of the field direction in terms of the curvature.
- `Plasma.Species.guidingCenterForce` : The force that causes the drift.
- `Plasma.Species.driftVelocity_guidingCenterForce` : The sum of the drifts.
- `Plasma.Species.IsGuidingCenterMotion.velocity_eq_drift` : The velocity of a guiding center.
- `Plasma.Species.IsGuidingCenterMotion.norm_velocity_sub_drift_le` : The accuracy of the
  usual drift formula.

## iii. Table of contents

- A. The curvature of the field lines
- B. The drifts
- C. The velocity of the guiding center

## iv. References

* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
* R. D. Hazeltine and F. L. Waelbroeck, The Framework of Plasma Physics.
  [ref: hazeltine_waelbroeck_2004]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The curvature of the field lines

-/

/-- The curvature of the field lines is `(∇ × b) × b` for a field `b` of unit vectors. -/
lemma fieldLineCurvature_eq {b : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hb : DifferentiableAt ℝ b x) (hunit : ∀ y, ‖b y‖ = 1) :
    fieldLineCurvature b x = (∇ ⨯ b) x ⨯ₑ₃ b x := by
  ext i
  rw [curl_cross_self_apply hb]
  simp [fieldLineCurvature, hunit, Space.deriv_const]

/-- The curl of a field `b` of unit vectors has the part `b × (b ⬝ ∇) b` perpendicular to `b`. -/
lemma curl_direction_eq {b : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hb : DifferentiableAt ℝ b x) (hunit : ∀ y, ‖b y‖ = 1) :
    (∇ ⨯ b) x = ⟪b x, (∇ ⨯ b) x⟫_ℝ • b x + b x ⨯ₑ₃ fieldLineCurvature b x := by
  rw [fieldLineCurvature_eq hb hunit, Space.cross_anticomm (b x), cross_cross_eq,
    real_inner_self_eq_norm_sq, hunit, real_inner_comm]
  module

namespace Species

variable (s : Species) (φ : Time → Space → ℝ) (A b : Time → Space → EuclideanSpace ℝ (Fin 3))
  (B : Time → Space → ℝ)

/-!

## B. The drifts

-/

/-- The force `q E - μ ∇B - m u² (b ⬝ ∇) b - m u ∂b/∂t` that causes the drift of a guiding center
with parallel velocity `u` and magnetic moment `μ`. -/
noncomputable def guidingCenterForce (t : Time) (x : Space) (u μ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  s.charge • electricFieldOfPotentials φ A t x - μ • ∇ (B t) x -
    (s.mass * u ^ 2) • fieldLineCurvature (b t) x - (s.mass * u) • ∂ₜ (fun t => b t x) t

variable {s φ A b B}

/-- The drift velocity is the sum of the electric drift, the gradient drift, the curvature drift and
the drift due to the change of the direction of the field with time. -/
lemma driftVelocity_guidingCenterForce (hq : s.charge ≠ 0) (t : Time) (x : Space) (u μ : ℝ) :
    s.driftVelocity (s.guidingCenterForce φ A b B t x u μ) (b t x) (B t x) =
      (B t x)⁻¹ • (electricFieldOfPotentials φ A t x ⨯ₑ₃ b t x) +
        (μ / (s.charge * B t x)) • (b t x ⨯ₑ₃ ∇ (B t) x) +
        (s.mass * u ^ 2 / (s.charge * B t x)) • (b t x ⨯ₑ₃ fieldLineCurvature (b t) x) +
        (s.mass * u / (s.charge * B t x)) • (b t x ⨯ₑ₃ ∂ₜ (fun t => b t x) t) := by
  have h : (B t x)⁻¹ = (s.charge * B t x)⁻¹ * s.charge := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hq, one_mul]
  simp only [driftVelocity, guidingCenterForce, cross_sub_left, cross_smul_left,
    Space.cross_anticomm (b t x), h]
  module

/-- The density of volume `B*∥` for a field of strength `B` and direction `b`. -/
lemma guidingCenterVolumeDensity_eq {t : Time} {x : Space} (hunit : ‖b t x‖ = 1)
    (hAB : magneticFieldOfPotential A t x = B t x • b t x) (u : ℝ) :
    s.guidingCenterVolumeDensity A b t x u =
      B t x + s.mass * u / s.charge * ⟪b t x, (∇ ⨯ b t) x⟫_ℝ := by
  rw [guidingCenterVolumeDensity, modifiedMagneticField, hAB, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
  ring

/-- The ratio `B*∥ / B` differs from one by the parallel gyroradius `u / Ω` times the twist
`b ⬝ (∇ × b)` of the field lines. -/
lemma guidingCenterVolumeDensity_div {t : Time} {x : Space} (hunit : ‖b t x‖ = 1)
    (hAB : magneticFieldOfPotential A t x = B t x • b t x) (hB : B t x ≠ 0) (u : ℝ) :
    s.guidingCenterVolumeDensity A b t x u / B t x =
      1 + u / s.gyrofrequency (B t x) * ⟪b t x, (∇ ⨯ b t) x⟫_ℝ := by
  have hm := s.mass_ne_zero
  rw [guidingCenterVolumeDensity_eq hunit hAB, gyrofrequency]
  by_cases hq : s.charge = 0
  · simp [hq, hB]
  · field_simp

/-- The flux of volume in space is `B*∥` times the parallel velocity plus `B` times the drift
velocity. -/
lemma guidingCenterSpaceFlux_eq (hq : s.charge ≠ 0) {t : Time} {x : Space}
    (hb : DifferentiableAt ℝ (b t) x) (hunit : ∀ y, ‖b t y‖ = 1)
    (hAB : magneticFieldOfPotential A t x = B t x • b t x) (hB : B t x ≠ 0) (u μ : ℝ) :
    s.guidingCenterSpaceFlux φ A b B μ t x u =
      (u * s.guidingCenterVolumeDensity A b t x u) • b t x +
        B t x • s.driftVelocity (s.guidingCenterForce φ A b B t x u μ) (b t x) (B t x) := by
  have hc := curl_direction_eq hb hunit
  rw [guidingCenterVolumeDensity_eq (hunit x) hAB, driftVelocity, smul_smul, guidingCenterSpaceFlux,
    modifiedMagneticField, hAB]
  have h1 : B t x * (s.charge * B t x)⁻¹ = s.charge⁻¹ := by field_simp
  rw [h1]
  nth_rw 1 [hc]
  simp only [guidingCenterForce, modifiedElectricField, cross_sub_left, cross_smul_left,
    Space.cross_anticomm (b t x), smul_sub, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hq]
  module

/-!

## C. The velocity of the guiding center

-/

variable {X : Time → Space} {u μ θ : Time → ℝ}

/-- The velocity of a guiding center is the parallel velocity plus the drift velocity multiplied by
`B / B*∥`. This is exact for the guiding-center equations. -/
theorem IsGuidingCenterMotion.velocity_eq_drift (h : s.IsGuidingCenterMotion φ A b B X u μ θ)
    (hq : s.charge ≠ 0) (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B) {t : Time} (hunit : ∀ y, ‖b t y‖ = 1)
    (hAB : magneticFieldOfPotential A t (X t) = B t (X t) • b t (X t)) (hB0 : B t (X t) ≠ 0)
    (hpar : s.guidingCenterVolumeDensity A b t (X t) (u t) ≠ 0) :
    ∂ₜᵥ X t = u t • b t (X t) +
      (B t (X t) / s.guidingCenterVolumeDensity A b t (X t) (u t)) •
        s.driftVelocity (s.guidingCenterForce φ A b B t (X t) (u t) (μ t)) (b t (X t))
          (B t (X t)) := by
  have hbx : DifferentiableAt ℝ (b t) (X t) :=
    (hb.comp ((differentiable_const t).prodMk differentiable_id)) _
  have h1 := (h.volumeDensity_smul_velocity hq hφ hA hb hB (hunit _) hpar).1
  rw [guidingCenterSpaceFlux_eq hq hbx hunit hAB hB0] at h1
  rw [← inv_smul_smul₀ hpar (∂ₜᵥ X t), h1, smul_add, smul_smul, smul_smul, mul_left_comm,
    inv_mul_cancel₀ hpar, mul_one, inv_mul_eq_div]

/-- The accuracy of the usual drift formula. If the parallel gyroradius times the twist of the field
lines is at most `r < 1`, the velocity of a guiding center is the sum of the parallel velocity and
the drifts with a relative error of at most `r / (1 - r)`. -/
theorem IsGuidingCenterMotion.norm_velocity_sub_drift_le
    (h : s.IsGuidingCenterMotion φ A b B X u μ θ)
    (hq : s.charge ≠ 0) (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B) {t : Time} (hunit : ∀ y, ‖b t y‖ = 1)
    (hAB : magneticFieldOfPotential A t (X t) = B t (X t) • b t (X t)) (hB0 : B t (X t) ≠ 0)
    {r : ℝ} (hr : r < 1)
    (hsmall : |u t / s.gyrofrequency (B t (X t)) * ⟪b t (X t), (∇ ⨯ b t) (X t)⟫_ℝ| ≤ r) :
    ‖∂ₜᵥ X t - (u t • b t (X t) +
        s.driftVelocity (s.guidingCenterForce φ A b B t (X t) (u t) (μ t)) (b t (X t))
          (B t (X t)))‖ ≤
      r / (1 - r) *
        ‖s.driftVelocity (s.guidingCenterForce φ A b B t (X t) (u t) (μ t)) (b t (X t))
          (B t (X t))‖ := by
  set ε := u t / s.gyrofrequency (B t (X t)) * ⟪b t (X t), (∇ ⨯ b t) (X t)⟫_ℝ with hε
  have hratio := guidingCenterVolumeDensity_div (s := s) (hunit (X t)) hAB hB0 (u t)
  rw [← hε] at hratio
  have hε1 : 1 - r ≤ 1 + ε := by linarith [(abs_le.mp hsmall).1]
  have hpos : 0 < 1 - r := by linarith
  have hpar : s.guidingCenterVolumeDensity A b t (X t) (u t) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hratio
    linarith
  have hinv : B t (X t) / s.guidingCenterVolumeDensity A b t (X t) (u t) = (1 + ε)⁻¹ := by
    rw [← hratio, inv_div]
  rw [h.velocity_eq_drift hq hφ hA hb hB hunit hAB hB0 hpar, hinv, add_sub_add_left_eq_sub]
  set v := s.driftVelocity (s.guidingCenterForce φ A b B t (X t) (u t) (μ t)) (b t (X t))
    (B t (X t))
  have h1 : (1 + ε)⁻¹ • v - v = (-ε / (1 + ε)) • v := by
    have h2 : -ε / (1 + ε) = (1 + ε)⁻¹ - 1 := by
      have h3 : 1 + ε ≠ 0 := by linarith
      field_simp
      ring
    rw [h2, sub_smul, one_smul]
  rw [h1, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (hpos.trans_le hε1)]
  exact div_le_div₀ ((abs_nonneg ε).trans hsmall) hsmall hpos hε1

end Species

end Plasma
