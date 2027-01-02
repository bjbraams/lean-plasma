/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Alpha.Plasma.DriftWaves.DiamagneticFlow
public import Alpha.ClassicalMechanics.ChargedParticle.GuidingCenter.Drifts
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Prod
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# The flux of guiding centers and the diamagnetic flow

The sum of the flux of the guiding center drifts and the magnetization flux.

## i. Overview

The flux of an ensemble of guiding centers across the magnetic field is the sum of the drifts of the
guiding centers. It is different from the flux of the particles, because the gyration of the
particles about their guiding centers also carries a flux if the density of gyrating particles is
not uniform. Each particle has the magnetic moment `-μ b`, and the gyration contributes the flux
`(1 / q) ∇ ⨯ M` with the magnetization `M = -(p⊥ / B) b`.

The sum of the two fluxes is computed here. That it is the flux of the particles across the magnetic
field holds at the lowest order in the gyroradius. This is not proved, and the gyrating particles do
not occur. The flux of the guiding centers along the magnetic field is left out. The sum is

`(n / B) E ⨯ b + (1 / (q B)) b ⨯ (∇p⊥ + (p∥ - p⊥) (b ⬝ ∇) b) - (p⊥ / (q B)) (b ⬝ (∇ ⨯ b)) b`.

The gradient drift has cancelled. The second term is the diamagnetic flow of fluid theory for a
pressure tensor with the components `p∥` and `p⊥`. For `p∥ = p⊥ = p` it is the diamagnetic flux
`b ⨯ ∇p / (q B)`, although the guiding centers have no drift proportional to `∇p`. The last term is
along the magnetic field.

The ensemble at a point of space is described by a measure on the pairs of the magnetic moment and
the parallel velocity. The direction of the magnetic field does not depend on time.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.guidingCenterFlux` : The flux of the guiding centers due to
  the drifts.
- `Plasma.gyrationMagnetization` : The magnetization due to the gyration.
- `ClassicalMechanics.ChargedParticle.guidingCenterFlux_eq` : The flux in terms of the density and
  the two pressures.
- `ClassicalMechanics.ChargedParticle.guidingCenterFlux_add_curl_magnetization` : The flux of the
  particles.
- `ClassicalMechanics.ChargedParticle.guidingCenterFlux_add_curl_magnetization_isotropic` : The
  diamagnetic flow for a scalar pressure.

## iii. Table of contents

- A. The ensemble
- B. The flux of the guiding centers
- C. The sum of the fluxes

## iv. References

* R. D. Hazeltine and F. L. Waelbroeck, The Framework of Plasma Physics.
  [ref: hazeltine_waelbroeck_2004]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory

namespace Plasma

/-!

## A. The ensemble

-/

variable (ν : Space → Measure (ℝ × ℝ)) (b : Space → EuclideanSpace ℝ (Fin 3)) (B : Space → ℝ)

/-- The density of guiding centers. The measure `ν x` describes the guiding centers at `x` by their
magnetic moments and their parallel velocities. -/
noncomputable def guidingCenterNumberDensity (x : Space) : ℝ := (ν x).real Set.univ

/-- The pressure `p⊥ = ∫ μ B` across the magnetic field. -/
noncomputable def guidingCenterPerpPressure (x : Space) : ℝ := (∫ w, w.1 ∂ν x) * B x

/-- The pressure `p∥ = ∫ m u²` along the magnetic field. -/
noncomputable def _root_.ClassicalMechanics.ChargedParticle.guidingCenterParallelPressure
    (s : ChargedParticle) (x : Space) : ℝ :=
  s.mass * ∫ w, w.2 ^ 2 ∂ν x

/-- The magnetization `-(∫ μ) b = -(p⊥ / B) b` due to the gyration of the particles. -/
noncomputable def gyrationMagnetization (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  -(∫ w, w.1 ∂ν x) • b x

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (ν : Space → Measure (ℝ × ℝ)) (s : ChargedParticle) (φ : Time → Space → ℝ)
  (A b : Time → Space → EuclideanSpace ℝ (Fin 3))
  (B : Time → Space → ℝ)

/-!

## B. The flux of the guiding centers

-/

/-- The flux of an ensemble of guiding centers across the magnetic field. It is the integral of the
drift velocity. -/
noncomputable def guidingCenterFlux (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  ∫ w, s.driftVelocity (s.guidingCenterForce φ A b B t x w.2 w.1) (b t x) (B t x) ∂ν x

variable {s φ A b B ν}

/-- The flux of the guiding centers consists of the electric drift of the density, the gradient
drift of `p⊥` and the curvature drift of `p∥`. -/
lemma guidingCenterFlux_eq (hq : s.charge ≠ 0) {t : Time} {x : Space} [IsFiniteMeasure (ν x)]
    (hμ : Integrable (fun w => w.1) (ν x)) (hu : Integrable (fun w => w.2 ^ 2) (ν x))
    (hB : B t x ≠ 0) (hbt : ∂ₜ (fun t => b t x) t = 0) :
    s.guidingCenterFlux ν φ A b B t x =
      (guidingCenterNumberDensity ν x / B t x) • (electricFieldOfPotentials φ A t x ⨯ₑ₃ b t x) +
        (guidingCenterPerpPressure ν (B t) x / (s.charge * B t x ^ 2)) • (b t x ⨯ₑ₃ ∇ (B t) x) +
        (s.guidingCenterParallelPressure ν x / (s.charge * B t x)) •
          (b t x ⨯ₑ₃ fieldLineCurvature (b t) x) := by
  have h1 (w : ℝ × ℝ) :
      s.driftVelocity (s.guidingCenterForce φ A b B t x w.2 w.1) (b t x) (B t x) =
        (B t x)⁻¹ • (electricFieldOfPotentials φ A t x ⨯ₑ₃ b t x) +
        w.1 • ((s.charge * B t x)⁻¹ • (b t x ⨯ₑ₃ ∇ (B t) x)) +
        w.2 ^ 2 • ((s.mass / (s.charge * B t x)) • (b t x ⨯ₑ₃ fieldLineCurvature (b t) x)) := by
    have hz : b t x ⨯ₑ₃ (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      simp
    rw [driftVelocity_guidingCenterForce hq, hbt, hz, smul_zero, add_zero, smul_smul, smul_smul]
    congr 2
    ring_nf
  simp only [guidingCenterFlux, h1]
  have hi1 (c : EuclideanSpace ℝ (Fin 3)) : Integrable (fun _ : ℝ × ℝ => c) (ν x) :=
    integrable_const c
  have hi2 (c d : EuclideanSpace ℝ (Fin 3)) : Integrable (fun w : ℝ × ℝ => c + w.1 • d) (ν x) :=
    (hi1 c).add (hμ.smul_const d)
  rw [integral_add (hi2 _ _) (hu.smul_const _), integral_add (hi1 _) (hμ.smul_const _),
    integral_const, integral_smul_const,
    integral_smul_const, guidingCenterNumberDensity, guidingCenterPerpPressure,
    guidingCenterParallelPressure]
  have h2 : (∫ w, w.1 ∂ν x) * B t x / (s.charge * B t x ^ 2) =
      (∫ w, w.1 ∂ν x) * (s.charge * B t x)⁻¹ := by field_simp
  rw [h2]
  module

/-!

## C. The sum of the fluxes

-/

/-- The sum of the flux of the guiding center drifts and the flux `(1 / q) ∇ ⨯ M` due to the
gyration. The gradient drift cancels, and the gradient of the pressure appears as in the diamagnetic
flow of a fluid with the pressures `p∥` and `p⊥`. -/
lemma guidingCenterFlux_add_curl_magnetization (hq : s.charge ≠ 0) {t : Time} {x : Space}
    [IsFiniteMeasure (ν x)] (hμ : Integrable (fun w => w.1) (ν x))
    (hu : Integrable (fun w => w.2 ^ 2) (ν x)) (hB0 : ∀ y, B t y ≠ 0)
    (hbt : ∂ₜ (fun t => b t x) t = 0) (hunit : ∀ y, ‖b t y‖ = 1) (hb : Differentiable ℝ (b t))
    (hB : Differentiable ℝ (B t)) (hp : Differentiable ℝ (guidingCenterPerpPressure ν (B t))) :
    s.guidingCenterFlux ν φ A b B t x +
        s.charge⁻¹ • (∇ ⨯ gyrationMagnetization ν (b t)) x =
      (guidingCenterNumberDensity ν x / B t x) • (electricFieldOfPotentials φ A t x ⨯ₑ₃ b t x) +
        (s.charge * B t x)⁻¹ • (b t x ⨯ₑ₃ (∇ (guidingCenterPerpPressure ν (B t)) x +
          (s.guidingCenterParallelPressure ν x - guidingCenterPerpPressure ν (B t) x) •
            fieldLineCurvature (b t) x)) -
        (guidingCenterPerpPressure ν (B t) x / (s.charge * B t x) *
          ⟪b t x, (∇ ⨯ b t) x⟫_ℝ) • b t x := by
  set p := guidingCenterPerpPressure ν (B t) with hpdef
  set a : Space → ℝ := fun y => -(p y * (B t y)⁻¹) with ha
  have hinv : Differentiable ℝ fun y => (B t y)⁻¹ := fun y => (hB y).fun_inv (hB0 y)
  have hda : Differentiable ℝ a := (hp.mul hinv).neg
  have hM : gyrationMagnetization ν (b t) = fun y => a y • b t y := by
    funext y
    have h1 : -∫ w, w.1 ∂ν y = a y := by
      rw [ha, hpdef]
      simp only [guidingCenterPerpPressure]
      field_simp [hB0 y]
    rw [gyrationMagnetization, h1]
  have hgrad : ∇ a x = -((B t x)⁻¹ • ∇ p x) + (p x / B t x ^ 2) • ∇ (B t) x := by
    ext i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, grad_apply, smul_eq_mul]
    have h1 : fderiv ℝ a x = _ := (((hp x).hasFDerivAt.mul
      ((hasDerivAt_inv (hB0 x)).comp_hasFDerivAt x
      (hB x).hasFDerivAt)).neg).fderiv
    simp only [Space.deriv_eq]
    rw [h1]
    simp only [neg_smul, smul_neg, Function.comp_apply, neg_add_rev, neg_neg, _root_.add_apply,
      _root_.neg_apply, _root_.smul_apply, smul_eq_mul, add_right_inj]
    ring
  have hr (v w : EuclideanSpace ℝ (Fin 3)) : b t x ⨯ₑ₃ (v + w) = b t x ⨯ₑ₃ v + b t x ⨯ₑ₃ w := by
    rw [Space.cross_anticomm, cross_add_left, neg_add, ← Space.cross_anticomm,
      ← Space.cross_anticomm]
  have hc := curl_direction_eq (hb x) hunit
  rw [guidingCenterFlux_eq hq hμ hu (hB0 x) hbt, hM, curl_fun_smul hda hb, hgrad, hr,
    cross_smul_right, cross_add_left, ← neg_smul, cross_smul_left, cross_smul_left,
    Space.cross_anticomm (∇ p x), Space.cross_anticomm (∇ (B t) x), ← hpdef]
  nth_rw 1 [hc]
  simp only [ha, mul_inv, div_eq_mul_inv]
  module

/-- For a scalar pressure the sum of the drift flux and the magnetization flux has the electric
drift and the diamagnetic flow of fluid theory across the magnetic field, and a term along the
field. -/
lemma guidingCenterFlux_add_curl_magnetization_isotropic (hq : s.charge ≠ 0) {t : Time} {x : Space}
    [IsFiniteMeasure (ν x)] (hμ : Integrable (fun w => w.1) (ν x))
    (hu : Integrable (fun w => w.2 ^ 2) (ν x)) (hB0 : ∀ y, B t y ≠ 0)
    (hbt : ∂ₜ (fun t => b t x) t = 0) (hunit : ∀ y, ‖b t y‖ = 1) (hb : Differentiable ℝ (b t))
    (hB : Differentiable ℝ (B t)) (hp : Differentiable ℝ (guidingCenterPerpPressure ν (B t)))
    (hn : guidingCenterNumberDensity ν x ≠ 0)
    (hiso : s.guidingCenterParallelPressure ν x = guidingCenterPerpPressure ν (B t) x) :
    s.guidingCenterFlux ν φ A b B t x +
        s.charge⁻¹ • (∇ ⨯ gyrationMagnetization ν (b t)) x =
      guidingCenterNumberDensity ν x • ((B t x)⁻¹ • (electricFieldOfPotentials φ A t x ⨯ₑ₃ b t x) +
        s.diamagneticVelocity (B t x • b t x) (guidingCenterNumberDensity ν x)
          (∇ (guidingCenterPerpPressure ν (B t)) x)) -
        (guidingCenterPerpPressure ν (B t) x / (s.charge * B t x) *
          ⟪b t x, (∇ ⨯ b t) x⟫_ℝ) • b t x := by
  have hBx := hB0 x
  have h1 : guidingCenterNumberDensity ν x * (s.charge * guidingCenterNumberDensity ν x *
      B t x ^ 2)⁻¹ * B t x = (s.charge * B t x)⁻¹ := by field_simp
  rw [guidingCenterFlux_add_curl_magnetization hq hμ hu hB0 hbt hunit hb hB hp, hiso, sub_self,
    zero_smul, add_zero, diamagneticVelocity, norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs,
    cross_smul_left, smul_add, smul_smul, smul_smul, smul_smul, h1, div_eq_mul_inv]

end ClassicalMechanics.ChargedParticle
