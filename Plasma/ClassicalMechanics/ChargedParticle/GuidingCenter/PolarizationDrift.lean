/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.UniformMagneticField
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Plasma.VectorCalculus.TimeDerivative
/-!

# The polarization drift

The drift of a particle in an electric field that changes with time.

## i. Overview

A particle moves in the uniform magnetic field `B b` and a uniform electric field `E(t)`
perpendicular to `b` that changes with time. The velocity of the particle is the sum of

- the constant velocity along the magnetic field,
- the electric drift `E ⨯ b / B`,
- the polarization drift `m / (q B²) dE/dt`,
- a remainder `w` that satisfies `dw/dt = Ω w ⨯ b - m / (q B²) d²E/dt²`.

The remainder is the gyration. Its magnitude is constant if `E` is a linear function of time. In
general the magnitude changes over a time `T` by at most `T` times the bound of the last term. The
center of the gyration, `x + w ⨯ b / Ω`, moves with the parallel velocity and the two drifts up to a
term that is proportional to `d²E/dt²`. There is no need for an average over the gyration.

The polarization drift depends on the sign of the charge and is proportional to the mass.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.polarizationDrift` : The polarization drift.
- `ClassicalMechanics.ChargedParticle.gyrationRemainder` : The velocity of the gyration.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.deriv_gyrationRemainder` : The equation for the
  gyration.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.abs_norm_gyrationRemainder_sub_le` : The change
  of the magnitude of
  the gyration.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.derivVec_gyrationCenter` : The velocity of the
  center.

## iii. Table of contents

- A. The polarization drift
- B. The equation for the gyration
- C. The magnitude of the gyration
- D. The center of the gyration

## iv. References

* R. D. Hazeltine and F. L. Waelbroeck, The Framework of Plasma Physics.
  [ref: hazeltine_waelbroeck_2004]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (E : Time → EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3))
  (B : ℝ) (x : Time → Space)

/-!

## A. The polarization drift

-/

/-- The polarization drift `m / (q B²) dE/dt` for an electric field with the rate of change `E'`. -/
noncomputable def polarizationDrift (E' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (s.mass / (s.charge * B ^ 2)) • E'

/-- The velocity of the gyration. It is the velocity of the particle without the parallel velocity,
the electric drift and the polarization drift. -/
noncomputable def gyrationRemainder (t : Time) : EuclideanSpace ℝ (Fin 3) :=
  ∂ₜᵥ x t - ⟪∂ₜᵥ x t, b⟫_ℝ • b - B⁻¹ • (E t ⨯ₑ₃ b) - s.polarizationDrift B (∂ₜ E t)

/-- The center `x + w ⨯ b / Ω` of the gyration. -/
noncomputable def gyrationCenter (t : Time) : Space :=
  s.gyrocenter b B (x t) (s.gyrationRemainder E b B x t)

variable {s E b B x}

/-!

## B. The equation for the gyration

-/

/-- The acceleration of a particle in a uniform magnetic field and a uniform electric field that
changes with time. -/
lemma IsTrajectory.acceleration_uniform_fields
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x) (t : Time) :
    ∂ₜ (∂ₜᵥ x) t =
      (s.charge / s.mass) • E t + s.gyrofrequency B • (∂ₜᵥ x t ⨯ₑ₃ b) := by
  rw [← inv_smul_smul₀ s.mass_ne_zero (∂ₜ (∂ₜᵥ x) t), h.newton_second_law, lorentzForce,
    cross_smul_right, gyrofrequency]
  module

/-- The velocity along the magnetic field is constant. -/
lemma IsTrajectory.inner_velocity_direction_eq
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x)
    (hEb : ∀ t, ⟪E t, b⟫_ℝ = 0) (t t' : Time) : ⟪∂ₜᵥ x t, b⟫_ℝ = ⟪∂ₜᵥ x t', b⟫_ℝ := by
  have hv := h.differentiable_velocity
  refine Time.eq_of_deriv_eq_zero (hv.inner ℝ (differentiable_const b)) (fun t => ?_) t t'
  rw [Time.deriv_inner (hv t) (differentiableAt_const b), h.acceleration_uniform_fields,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, hEb, inner_cross_right_self]
  simp

/-- The velocity of the gyration is differentiable. -/
private lemma IsTrajectory.differentiable_gyrationRemainder
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x)
    (hE : Differentiable ℝ E) (hE' : Differentiable ℝ (∂ₜ E)) :
    Differentiable ℝ (s.gyrationRemainder E b B x) :=
  (((h.differentiable_velocity.sub ((h.differentiable_velocity.inner ℝ
    (differentiable_const b)).smul_const b)).sub
      ((differentiable_fun_cross hE (differentiable_const b)).const_smul B⁻¹)).sub
        (hE'.const_smul (s.mass / (s.charge * B ^ 2))))

/-- The velocity of the gyration is perpendicular to the magnetic field. -/
lemma inner_gyrationRemainder_direction (hE : Differentiable ℝ E) (hEb : ∀ t, ⟪E t, b⟫_ℝ = 0)
    (hb : ‖b‖ = 1) (t : Time) : ⟪s.gyrationRemainder E b B x t, b⟫_ℝ = 0 := by
  have h1 : ⟪∂ₜ E t, b⟫_ℝ = 0 := by
    have h2 := Time.deriv_inner (hE t) (differentiableAt_const b)
    simpa [hEb] using h2.symm
  rw [gyrationRemainder, polarizationDrift]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, h1,
    inner_cross_right_self]
  ring

/-- The velocity of the gyration rotates with the gyrofrequency and changes due to the second
derivative of the electric field. -/
lemma IsTrajectory.deriv_gyrationRemainder
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x)
    (hE : Differentiable ℝ E) (hE' : Differentiable ℝ (∂ₜ E)) (hEb : ∀ t, ⟪E t, b⟫_ℝ = 0)
    (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) (t : Time) :
    ∂ₜ (s.gyrationRemainder E b B x) t =
      s.gyrofrequency B • (s.gyrationRemainder E b B x t ⨯ₑ₃ b) -
        s.polarizationDrift B (∂ₜ (∂ₜ E) t) := by
  have hm := s.mass_ne_zero
  have hv := h.differentiable_velocity
  have hc : Differentiable ℝ fun t => E t ⨯ₑ₃ b :=
    differentiable_fun_cross hE (differentiable_const b)
  set c := ⟪∂ₜᵥ x 0, b⟫_ℝ
  have hw : s.gyrationRemainder E b B x = fun t => ∂ₜᵥ x t - c • b - B⁻¹ • (E t ⨯ₑ₃ b) -
      (s.mass / (s.charge * B ^ 2)) • ∂ₜ E t := by
    funext t
    rw [gyrationRemainder, h.inner_velocity_direction_eq hEb t 0, polarizationDrift]
  have hd : ∂ₜ (s.gyrationRemainder E b B x) t = ∂ₜ (∂ₜᵥ x) t - B⁻¹ • (∂ₜ E t ⨯ₑ₃ b) -
      (s.mass / (s.charge * B ^ 2)) • ∂ₜ (∂ₜ E) t := by
    have h1 := ((((hv t).hasFDerivAt.sub_const (c • b)).fun_sub
      ((hc t).hasFDerivAt.fun_const_smul B⁻¹)).fun_sub
        ((hE' t).hasFDerivAt.fun_const_smul (s.mass / (s.charge * B ^ 2)))).fderiv
    rw [hw, Time.deriv_eq, h1]
    simp only [_root_.sub_apply, _root_.smul_apply, ← Time.deriv_eq, deriv_cross_const hE]
  have hbb : b ⨯ₑ₃ b = 0 := Space.cross_self_eq_zero b
  rw [hd, h.acceleration_uniform_fields, hw, polarizationDrift]
  simp only [cross_sub_left, cross_smul_left, hbb, smul_zero, sub_zero,
    cross_cross_of_norm_eq_one hb, hEb, zero_smul, zero_sub, smul_sub, smul_neg, smul_smul]
  have h1 : s.gyrofrequency B * B⁻¹ = s.charge / s.mass := by
    rw [gyrofrequency]
    field_simp
  have h2 : s.gyrofrequency B * (s.mass / (s.charge * B ^ 2)) = B⁻¹ := by
    rw [gyrofrequency]
    field_simp
  rw [h1, h2]
  abel

/-!

## C. The magnitude of the gyration

-/

/-- Let `w` be a differentiable function of a real variable with values in an inner product space.
If `|⟪w, w'⟫| ≤ M |w|`, then the norm of `w` changes by at most `M` per unit of the variable.
The proof uses the smooth approximation `√(|w|² + ε²)` of the norm. -/
private lemma norm_le_add_of_abs_inner_deriv_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w w' : ℝ → F} {M : ℝ} (hM0 : 0 ≤ M)
    (hw : ∀ r, HasDerivAt w (w' r) r) (h : ∀ r, |⟪w r, w' r⟫_ℝ| ≤ M * ‖w r‖) (r r₀ : ℝ) :
    ‖w r‖ ≤ ‖w r₀‖ + M * |r - r₀| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set g : ℝ → ℝ := fun r => √(⟪w r, w r⟫_ℝ + ε ^ 2) with hg
  have hpos (r : ℝ) : 0 < ⟪w r, w r⟫_ℝ + ε ^ 2 := by
    have := real_inner_self_nonneg (x := w r)
    positivity
  have hgp (r : ℝ) : 0 < g r := Real.sqrt_pos.mpr (hpos r)
  have hgn (r : ℝ) : ‖w r‖ ≤ g r := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [real_inner_self_eq_norm_sq]
    nlinarith
  have hgu (r : ℝ) : g r ≤ ‖w r‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (w r)]
  have hd (r : ℝ) : HasDerivAt g (⟪w r, w' r⟫_ℝ / g r) r := by
    refine (((hw r).inner ℝ (hw r)).add_const (ε ^ 2)).sqrt (hpos r).ne' |>.congr_deriv ?_
    rw [real_inner_comm (w r) (w' r), ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  have hb' (r : ℝ) : ‖⟪w r, w' r⟫_ℝ / g r‖ ≤ M := by
    rw [norm_div, Real.norm_of_nonneg (hgp r).le, div_le_iff₀ (hgp r)]
    exact (h r).trans (mul_le_mul_of_nonneg_left (hgn r) hM0)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hb' r) convex_univ (Set.mem_univ r₀)
    (Set.mem_univ r)
  have h3 := (le_abs_self _).trans hmv
  rw [Real.norm_eq_abs] at h3
  linarith [hgn r, hgu r₀]

/-- The magnitude of the gyration changes between the times `t₀` and `t` by at most `|t - t₀|` times
the bound `M` of `m / (|q| B²) |d²E/dt²|`. -/
lemma IsTrajectory.abs_norm_gyrationRemainder_sub_le
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x)
    (hE : Differentiable ℝ E) (hE' : Differentiable ℝ (∂ₜ E)) (hEb : ∀ t, ⟪E t, b⟫_ℝ = 0)
    (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) {M : ℝ}
    (hM : ∀ t, ‖s.polarizationDrift B (∂ₜ (∂ₜ E) t)‖ ≤ M) (t₀ t : Time) :
    |‖s.gyrationRemainder E b B x t‖ - ‖s.gyrationRemainder E b B x t₀‖| ≤
      M * |t.val - t₀.val| := by
  set w := s.gyrationRemainder E b B x with hwdef
  have hw : Differentiable ℝ w := h.differentiable_gyrationRemainder hE hE'
  have hdw (r : ℝ) : HasDerivAt (fun r : ℝ => w ⟨r⟩) (∂ₜ w ⟨r⟩) r := by
    have h1 := (hw ⟨r⟩).hasFDerivAt.comp_hasDerivAt r
      (Time.toRealCLE.symm : ℝ →L[ℝ] Time).hasDerivAt
    refine h1.congr_deriv ?_
    rw [Time.deriv_eq]
    have h2 : Time.toRealCLE.symm (1 : ℝ) = 1 := Time.ext (Time.one_val).symm
    exact congrArg _ h2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- The rotation does not contribute to the derivative of the norm.
  have hinner (r : ℝ) : |⟪w ⟨r⟩, ∂ₜ w ⟨r⟩⟫_ℝ| ≤ M * ‖w ⟨r⟩‖ := by
    have h2 : ⟪w ⟨r⟩ ⨯ₑ₃ b, w ⟨r⟩⟫_ℝ = 0 := inner_cross_left_self _ _
    rw [h.deriv_gyrationRemainder hE hE' hEb hb hq hB, ← hwdef, inner_sub_right,
      real_inner_smul_right, real_inner_comm, h2, mul_zero, zero_sub, abs_neg, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hM _)
  have hle (r r₀ : ℝ) : ‖w ⟨r⟩‖ ≤ ‖w ⟨r₀⟩‖ + M * |r - r₀| :=
    norm_le_add_of_abs_inner_deriv_le hM0 hdw hinner r r₀
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have := hle t.val t₀.val
    linarith
  · have := hle t₀.val t.val
    rw [abs_sub_comm] at this
    linarith

/-!

## D. The center of the gyration

-/

/-- The center of the gyration moves with the velocity of the particle along the magnetic field, the
electric drift and the polarization drift, up to a term proportional to the second derivative of the
electric field. -/
lemma IsTrajectory.derivVec_gyrationCenter
    (h : s.IsTrajectory (s.lorentzForce (fun t _ => E t) (fun _ _ => B • b)) x)
    (hE : Differentiable ℝ E) (hE' : Differentiable ℝ (∂ₜ E)) (hEb : ∀ t, ⟪E t, b⟫_ℝ = 0)
    (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) (t : Time) :
    ∂ₜᵥ (s.gyrationCenter E b B x) t =
      ⟪∂ₜᵥ x t, b⟫_ℝ • b + B⁻¹ • (E t ⨯ₑ₃ b) + s.polarizationDrift B (∂ₜ E t) -
        (s.gyrofrequency B)⁻¹ • (s.polarizationDrift B (∂ₜ (∂ₜ E) t) ⨯ₑ₃ b) := by
  have hΩ := s.gyrofrequency_ne_zero hq hB
  have hw := h.differentiable_gyrationRemainder hE hE'
  have hc := differentiable_fun_cross hw (differentiable_const b)
  have hds : ∂ₜ (fun t => (s.gyrofrequency B)⁻¹ • (s.gyrationRemainder E b B x t ⨯ₑ₃ b)) t =
      (s.gyrofrequency B)⁻¹ • (∂ₜ (s.gyrationRemainder E b B x) t ⨯ₑ₃ b) :=
    (Time.deriv_smul _ _ hc).trans (congrArg _ (deriv_cross_const hw b t))
  refine (derivVec_vadd (hc.fun_const_smul _) h.differentiable_position t).trans ?_
  rw [hds, h.deriv_gyrationRemainder hE hE' hEb hb hq hB, cross_sub_left, cross_smul_left,
    cross_cross_of_norm_eq_one hb, inner_gyrationRemainder_direction hE hEb hb, zero_smul,
    zero_sub, smul_sub, smul_smul, inv_mul_cancel₀ hΩ, one_smul, gyrationRemainder]
  abel

end ChargedParticle

end ClassicalMechanics
