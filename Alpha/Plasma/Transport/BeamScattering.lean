/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module
public import Alpha.Plasma.Transport.BounceAveragedResponse
public import Alpha.Plasma.Transport.CurrentDrive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# Pitch-angle scattering of a fast ion beam

The loss of direction of fast ions as they slow down.

## i. Overview

A source injects `S` fast ions per unit volume and time with the speed `v_b` into a plasma. The mean
value of the cosine `ξ` of the angle between their velocity and the magnetic field is `ξ_b`. The
ions slow down at the rate `a(v) = -(v³ + v_c³) / (τ v²)`. The collisions with the thermal ions also
change the direction of the velocity, with the deflection frequency `ν = β v_c³ / (τ v³)`. Here `β`
is of the order of the ratio of the masses of a thermal and of a fast ion. The steady distribution
function satisfies

`-(1 / v²) ∂/∂v (v² a f) + (ν / 2) ∂/∂ξ (1 - ξ²) ∂f/∂ξ = 0` for `v < v_b`.

The moment of `f` with the weight `ξ` belongs to the first eigenvalue `-ν` of the scattering
operator. It satisfies an ordinary differential equation, with the result that the mean value of `ξ`
for the ions that pass the speed `v` is `ξ_b D(v)`, where

`D(v) = (v³ (v_b³ + v_c³) / (v_b³ (v³ + v_c³)))^(β / 3)`.

The current density of the beam is therefore smaller than without scattering. The scattering does
not change the number of ions that pass each speed and the heating power. The momentum that the beam
loses in the plasma is the injected momentum minus that of the ions that have slowed down to the
speed `v₀`. It is the sum of the drag and of the friction due to the scattering.

## ii. Key results

- `Plasma.IsScatteredBeam` : The kinetic equation and the source.
- `Plasma.IsScatteredBeam.directedSpeedDensity_eq` : The moment with the weight `ξ`.
- `Plasma.IsScatteredBeam.current_eq` : The current density.
- `Plasma.IsScatteredBeam.abs_current_le` : The scattering reduces the current density.
- `Plasma.IsScatteredBeam.force_eq` : The transfer of momentum.
- `Plasma.IsScatteredBeam.power_eq` : The heating power.

## iii. Table of contents

- A. The kinetic equation of the beam
- B. Moments of the distribution function
- C. The loss of direction
- D. Current, momentum and heating

## iv. References

* J. D. Gaffey, Energetic ion distribution resulting from neutral beam injection in tokamaks.
  [ref: gaffey_1976]
* N. J. Fisch, Theory of current drive in plasmas. [ref: fisch_1987]
-/

@[expose] public section

namespace Plasma

open Function MeasureTheory Set

variable {S τ vc β v₀ vb ξb : ℝ} {f : ℝ → ℝ → ℝ}

/-!

## A. The kinetic equation of the beam

-/

/-- The deflection frequency `β v_c³ / (τ v³)` of fast ions by collisions with thermal ions. -/
noncomputable def beamDeflectionFrequency (τ vc β v : ℝ) : ℝ := β * vc ^ 3 / (τ * v ^ 3)

/-- The number of fast ions per unit volume and speed. -/
noncomputable def scatteredSpeedDensity (f : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * Real.pi * v ^ 2 * ∫ ξ in (-1 : ℝ)..1, f v ξ

/-- The density of fast ions per unit volume and speed with the weight `ξ`. -/
noncomputable def directedSpeedDensity (f : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * Real.pi * v ^ 2 * ∫ ξ in (-1 : ℝ)..1, ξ * f v ξ

/-- The distribution function `f v ξ` of fast ions that slow down and change their direction by
collisions, for the speeds from `v₀` to the speed `v_b` of the source. The function has a twice
continuously differentiable extension beyond this interval. The source injects `S` ions per unit
volume and time, with the mean value `ξ_b` of `ξ`. -/
structure IsScatteredBeam (S τ vc β v₀ vb ξb : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  /-- The distribution function is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 (uncurry f)
  /-- The kinetic equation with slowing down and pitch-angle scattering for speeds between `v₀` and
  `v_b`. -/
  kinetic : ∀ v ∈ Ioo v₀ vb, ∀ ξ ∈ Icc (-1 : ℝ) 1,
    1 / v ^ 2 * deriv (fun v => v ^ 2 * -slowingDownRate τ vc v * f v ξ) v +
      beamDeflectionFrequency τ vc β v / 2 * deriv (fun ξ => (1 - ξ ^ 2) * deriv (f v) ξ) ξ = 0
  /-- The flux of ions to lower speeds at `v_b` is the source rate `S`. -/
  number : -slowingDownRate τ vc vb * scatteredSpeedDensity f vb = S
  /-- The flux of ions at `v_b`, weighted with `ξ`, is `S ξ_b`. -/
  direction : -slowingDownRate τ vc vb * directedSpeedDensity f vb = S * ξb

/-!

## B. Moments of the distribution function

-/

/-- The derivative of a moment of the distribution function with respect to the speed. -/
private lemma hasDerivAt_moment (hf : ContDiff ℝ 2 (uncurry f)) {w : ℝ → ℝ} (hw : Continuous w)
    (v : ℝ) : HasDerivAt (fun v => ∫ ξ in (-1 : ℝ)..1, w ξ * f v ξ)
      (∫ ξ in (-1 : ℝ)..1, w ξ * deriv (fun v => f v ξ) v) v := by
  have hd (v ξ : ℝ) : HasDerivAt (fun v => f v ξ) (fderiv ℝ (uncurry f) (v, ξ) (1, 0)) v :=
    HasFDerivAt.comp_hasDerivAt (f := fun v => (v, ξ)) v
      ((hf.differentiable two_ne_zero) (v, ξ)).hasFDerivAt
      ((hasDerivAt_id v).prodMk (hasDerivAt_const v ξ))
  have hc : Continuous fun p : ℝ × ℝ => fderiv ℝ (uncurry f) p (1, 0) :=
    (hf.continuous_fderiv two_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall v 1).prod (isCompact_uIcc (a := (-1 : ℝ))
    (b := 1))).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => w p.2 * fderiv ℝ (uncurry f) p (1, 0))
      ((hw.comp continuous_snd).mul hc).continuousOn
  have hfc : Continuous (uncurry f) := hf.continuous
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -1) (b := 1) (F := fun v ξ => w ξ * f v ξ)
    (F' := fun v ξ => w ξ * fderiv ℝ (uncurry f) (v, ξ) (1, 0)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds v one_pos)
    (.of_forall fun v => (hw.mul (hfc.comp (by fun_prop :
      Continuous fun ξ : ℝ => (v, ξ)))).aestronglyMeasurable)
    ((hw.mul (hfc.comp (by fun_prop : Continuous fun ξ : ℝ => (v, ξ)))).intervalIntegrable _ _)
    (hw.mul (hc.comp (by fun_prop : Continuous fun ξ : ℝ => (v, ξ)))).aestronglyMeasurable
    (.of_forall fun ξ hξ v hv => hC (v, ξ) ⟨hv, uIoc_subset_uIcc hξ⟩)
    intervalIntegrable_const (.of_forall fun ξ _ v _ => (hd v ξ).const_mul (w ξ))).2
  simpa only [(hd v _).deriv] using h1

/-- The flux of particles towards low speed. -/
private lemma sq_mul_slowingDownRate {v : ℝ} (hv : v ≠ 0) :
    v ^ 2 * -slowingDownRate τ vc v = (v ^ 3 + vc ^ 3) / τ := by
  rw [slowingDownRate, neg_div, neg_neg]
  field_simp

namespace IsScatteredBeam

variable (h : IsScatteredBeam S τ vc β v₀ vb ξb f)
include h

/-- The distribution function at a fixed speed is twice continuously differentiable. -/
private lemma contDiff_apply (v : ℝ) : ContDiff ℝ 2 (f v) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- A moment of the kinetic equation. -/
private lemma hasDerivAt_flux (h₀ : 0 < v₀) {w : ℝ → ℝ} (hw : Continuous w) {v : ℝ}
    (hv : v ∈ Ioo v₀ vb) :
    HasDerivAt (fun v => (v ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, w ξ * f v ξ)
      (-(v ^ 2) * ∫ ξ in (-1 : ℝ)..1, w ξ * (beamDeflectionFrequency τ vc β v / 2 *
        deriv (fun ξ => (1 - ξ ^ 2) * deriv (f v) ξ) ξ)) v := by
  have hv0 := h₀.trans hv.1
  have h1 : HasDerivAt (fun v : ℝ => (v ^ 3 + vc ^ 3) / τ) (3 * v ^ 2 / τ) v := by
    simpa using ((hasDerivAt_pow 3 v).add_const (vc ^ 3)).div_const τ
  refine (h1.fun_mul (hasDerivAt_moment h.contDiff hw v)).congr_deriv ?_
  have hd (ξ : ℝ) : DifferentiableAt ℝ (fun v => f v ξ) v :=
    ((h.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero) v
  have hi1 : IntervalIntegrable (fun ξ => w ξ * f v ξ) volume (-1) 1 :=
    (hw.mul (h.contDiff_apply v).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ => w ξ * deriv (fun v => f v ξ) v) volume (-1) 1 := by
    have hc : Continuous fun ξ => fderiv ℝ (uncurry f) (v, ξ) (1, 0) :=
      ((h.contDiff.continuous_fderiv two_ne_zero).comp (by fun_prop :
        Continuous fun ξ : ℝ => (v, ξ))).clm_apply continuous_const
    refine ((hw.mul hc).intervalIntegrable _ _).congr_ae (.of_forall fun ξ => ?_)
    have h2 : HasDerivAt (fun v => f v ξ) (fderiv ℝ (uncurry f) (v, ξ) (1, 0)) v :=
      HasFDerivAt.comp_hasDerivAt (f := fun v => (v, ξ)) v
        ((h.contDiff.differentiable two_ne_zero) (v, ξ)).hasFDerivAt
          ((hasDerivAt_id v).prodMk (hasDerivAt_const v ξ))
    dsimp only
    rw [h2.deriv]
    rfl
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ hξ => ?_
  rw [uIcc_of_le (by norm_num)] at hξ
  have h3 := h.kinetic v hv ξ hξ
  have h4 : (fun v => v ^ 2 * -slowingDownRate τ vc v * f v ξ) =ᶠ[nhds v]
      fun v => (v ^ 3 + vc ^ 3) / τ * f v ξ := by
    filter_upwards [lt_mem_nhds hv0] with u hu
    rw [sq_mul_slowingDownRate hu.ne']
  rw [h4.deriv_eq, (h1.fun_mul (hd ξ).hasDerivAt).deriv] at h3
  have h5 : beamDeflectionFrequency τ vc β v / 2 *
      deriv (fun ξ => (1 - ξ ^ 2) * deriv (f v) ξ) ξ =
        -(1 / v ^ 2 * (3 * v ^ 2 / τ * f v ξ + (v ^ 3 + vc ^ 3) / τ *
          deriv (fun v => f v ξ) v)) := by linarith
  rw [h5]
  have := hv0.ne'
  field_simp

/-- The moments are continuous functions of the speed. -/
private lemma continuous_moment {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous fun v => ∫ ξ in (-1 : ℝ)..1, w ξ * f v ξ :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_moment h.contDiff hw v).continuousAt

/-- The scattering does not change the number of ions per unit volume and speed. -/
lemma scatteredSpeedDensity_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) {v : ℝ}
    (hv : v ∈ Icc v₀ vb) : scatteredSpeedDensity f v = beamSpeedDensity S τ vc v := by
  have hv0 := h₀.trans_le hv.1
  have hvb := hv0.trans_le hv.2
  have hd (v : ℝ) (hv : v ∈ Ioo v₀ vb) :
      HasDerivAt (fun v => (v ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, 1 * f v ξ) 0 v := by
    refine (h.hasDerivAt_flux h₀ continuous_const hv).congr_deriv ?_
    have hP : ContDiff ℝ 1 fun ξ => (1 - ξ ^ 2) * deriv (f v) ξ := by
      have := (h.contDiff_apply v).deriv' (n := 1)
      fun_prop
    have h1 : ∫ ξ in (-1 : ℝ)..1, deriv (fun ξ => (1 - ξ ^ 2) * deriv (f v) ξ) ξ = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun ξ _ => hP.differentiable one_ne_zero ξ)
        ((hP.continuous_deriv le_rfl).intervalIntegrable _ _)]
      norm_num
    simp only [one_mul]
    rw [intervalIntegral.integral_const_mul, h1, mul_zero, mul_zero]
  have hcont : Continuous fun v => (v ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, 1 * f v ξ :=
    (by fun_prop : Continuous fun v : ℝ => (v ^ 3 + vc ^ 3) / τ).mul
      (h.continuous_moment continuous_const)
  have h2 : (v ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, 1 * f v ξ =
      (vb ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, 1 * f vb ξ := by
    rcases hv.2.eq_or_lt with rfl | hlt
    · rfl
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hlt hcont.continuousOn
      fun u hu => hd u ⟨hv.1.trans_lt hu.1, hu.2⟩
    rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hc'
    exact (hc'.resolve_right (sub_pos.mpr hlt).ne').symm
  have h3 := h.number
  simp only [one_mul] at h2
  have h4 : -slowingDownRate τ vc v * scatteredSpeedDensity f v = S := by
    rw [← h3, scatteredSpeedDensity, scatteredSpeedDensity]
    have e1 := sq_mul_slowingDownRate (τ := τ) (vc := vc) hv0.ne'
    have e2 := sq_mul_slowingDownRate (τ := τ) (vc := vc) hvb.ne'
    rw [← e1, ← e2] at h2
    linear_combination 2 * Real.pi * h2
  have h5 := (slowingDownRate_neg hτ hvc hv0).ne
  rw [beamSpeedDensity, eq_div_iff (neg_ne_zero.mpr h5), mul_comm]
  exact h4

end IsScatteredBeam

/-!

## C. The loss of direction

-/

/-- The factor `(v³ (v_b³ + v_c³) / (v_b³ (v³ + v_c³)))^(β / 3)` by which the mean value of the
cosine of the angle has decreased when the ions pass the speed `v`. -/
noncomputable def directionFactor (vc β vb v : ℝ) : ℝ :=
  (v ^ 3 * (vb ^ 3 + vc ^ 3) / (vb ^ 3 * (v ^ 3 + vc ^ 3))) ^ (β / 3)

/-- The factor is one at the speed of the source. -/
lemma directionFactor_self (hvc : 0 ≤ vc) (hb : 0 < vb) (β : ℝ) :
    directionFactor vc β vb vb = 1 := by
  have h1 : vb ^ 3 * (vb ^ 3 + vc ^ 3) ≠ 0 := by positivity
  rw [directionFactor, div_self h1, Real.one_rpow]

/-- The factor is positive. -/
lemma directionFactor_pos (hvc : 0 ≤ vc) (hb : 0 < vb) (β : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < directionFactor vc β vb v := by
  rw [directionFactor]
  positivity

/-- The factor is at most one. -/
lemma directionFactor_le_one (hvc : 0 ≤ vc) (hβ : 0 ≤ β) {v : ℝ} (hv : 0 < v) (hvb : v ≤ vb) :
    directionFactor vc β vb v ≤ 1 := by
  have hb := hv.trans_le hvb
  refine Real.rpow_le_one (by positivity) ?_ (by positivity)
  rw [div_le_one (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hvb 3) (pow_nonneg hvc 3)
  linarith

/-- The differential equation of the factor. -/
lemma hasDerivAt_directionFactor (hvc : 0 ≤ vc) (hb : 0 < vb) (β : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (directionFactor vc β vb)
      (β * vc ^ 3 / (v * (v ^ 3 + vc ^ 3)) * directionFactor vc β vb v) v := by
  have hx : 0 < v ^ 3 * (vb ^ 3 + vc ^ 3) / (vb ^ 3 * (v ^ 3 + vc ^ 3)) := by positivity
  have h1 := (((hasDerivAt_pow 3 v).mul_const (vb ^ 3 + vc ^ 3)).fun_div
    (((hasDerivAt_pow 3 v).add_const (vc ^ 3)).const_mul (vb ^ 3)) (by positivity)).rpow_const
      (p := β / 3) (Or.inl hx.ne')
  refine h1.congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne', directionFactor]
  norm_num
  field_simp
  ring

namespace IsScatteredBeam

variable (h : IsScatteredBeam S τ vc β v₀ vb ξb f)
include h

/-- The mean value of `ξ` for the ions that pass the speed `v` is `ξ_b D(v)`. -/
lemma directedSpeedDensity_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) {v : ℝ}
    (hv : v ∈ Icc v₀ vb) :
    directedSpeedDensity f v = ξb * directionFactor vc β vb v * beamSpeedDensity S τ vc v := by
  have hv0 := h₀.trans_le hv.1
  have hvb := hv0.trans_le hv.2
  set Φ : ℝ → ℝ := fun v => (v ^ 3 + vc ^ 3) / τ * ∫ ξ in (-1 : ℝ)..1, ξ * f v ξ with hΦ
  have hd (v : ℝ) (hv : v ∈ Ioo v₀ vb) :
      HasDerivAt Φ (β * vc ^ 3 / (v * (v ^ 3 + vc ^ 3)) * Φ v) v := by
    refine (h.hasDerivAt_flux h₀ continuous_id hv).congr_deriv ?_
    have hv0 := h₀.trans hv.1
    simp only [id]
    rw [integral_mul_pitchAngleScattering _ (h.contDiff_apply v), hΦ, beamDeflectionFrequency]
    field_simp
  have hquot (u : ℝ) (hu : u ∈ Ioo v₀ vb) :
      HasDerivAt (fun v => Φ v / directionFactor vc β vb v) 0 u := by
    have hu0 := h₀.trans hu.1
    have h1 := directionFactor_pos hvc hvb β hu0
    refine ((hd u hu).fun_div (hasDerivAt_directionFactor hvc hvb β hu0) h1.ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  have hcont : ContinuousOn (fun v => Φ v / directionFactor vc β vb v) (Icc v vb) := by
    intro u hu
    have hu0 := hv0.trans_le hu.1
    have h1 : Continuous Φ := (by fun_prop : Continuous fun v : ℝ => (v ^ 3 + vc ^ 3) / τ).mul
      (h.continuous_moment continuous_id)
    exact (h1.continuousAt.div (hasDerivAt_directionFactor hvc hvb β hu0).continuousAt
      (directionFactor_pos hvc hvb β hu0).ne').continuousWithinAt
  have h2 : Φ v / directionFactor vc β vb v = Φ vb := by
    have h3 : Φ vb / directionFactor vc β vb vb = Φ vb := by
      rw [directionFactor_self hvc hvb, div_one]
    rcases hv.2.eq_or_lt with rfl | hlt
    · exact h3
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hlt hcont
      fun u hu => hquot u ⟨hv.1.trans_lt hu.1, hu.2⟩
    rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hc'
    rw [← h3]
    exact (hc'.resolve_right (sub_pos.mpr hlt).ne').symm
  have h4 := (div_eq_iff (directionFactor_pos hvc hvb β hv0).ne').mp h2
  have h5 : -slowingDownRate τ vc v * directedSpeedDensity f v =
      S * ξb * directionFactor vc β vb v := by
    have e1 := sq_mul_slowingDownRate (τ := τ) (vc := vc) hv0.ne'
    have e2 := sq_mul_slowingDownRate (τ := τ) (vc := vc) hvb.ne'
    rw [← h.direction, directedSpeedDensity, directedSpeedDensity]
    simp only [hΦ] at h4
    rw [← e1, ← e2] at h4
    linear_combination 2 * Real.pi * h4
  have h6 := (slowingDownRate_neg hτ hvc hv0).ne
  rw [beamSpeedDensity, mul_div_assoc', eq_div_iff (neg_ne_zero.mpr h6)]
  linear_combination h5

/-!

## D. Current, momentum and heating

-/

/-- The current density of the scattered beam along the magnetic field. -/
lemma current_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (q : ℝ) :
    ∫ v in v₀..vb, q * v * directedSpeedDensity f v =
      q * S * ξb * τ * ∫ v in v₀..vb, v ^ 3 / (v ^ 3 + vc ^ 3) * directionFactor vc β vb v := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hb] at hv
  have hv0 := h₀.trans_le hv.1
  have : 0 < v ^ 3 + vc ^ 3 := by positivity
  rw [h.directedSpeedDensity_eq hτ hvc h₀ hv, beamSpeedDensity, slowingDownRate, neg_div, neg_neg]
  field_simp

/-- The scattering reduces the current density of the beam. -/
lemma abs_current_le (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (hβ : 0 ≤ β)
    {q : ℝ} (hq : 0 ≤ q) (hS : 0 ≤ S) :
    |∫ v in v₀..vb, q * v * directedSpeedDensity f v| ≤
      |ξb| * beamCurrentDensity q S τ vc v₀ vb := by
  have hc1 : ContinuousOn (fun v : ℝ => v ^ 3 / (v ^ 3 + vc ^ 3)) (Icc v₀ vb) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => by
      have := h₀.trans_le hv.1
      positivity
  have hc2 : ContinuousOn (directionFactor vc β vb) (Icc v₀ vb) := fun v hv =>
    (hasDerivAt_directionFactor hvc (h₀.trans_le hb) β
      (h₀.trans_le hv.1)).continuousAt.continuousWithinAt
  have h1 : 0 ≤ ∫ v in v₀..vb, v ^ 3 / (v ^ 3 + vc ^ 3) * directionFactor vc β vb v :=
    intervalIntegral.integral_nonneg hb fun v hv => by
      have hv0 := h₀.trans_le hv.1
      have := directionFactor_pos hvc (h₀.trans_le hb) β hv0
      positivity
  have h2 : ∫ v in v₀..vb, v ^ 3 / (v ^ 3 + vc ^ 3) * directionFactor vc β vb v ≤
      ∫ v in v₀..vb, v ^ 3 / (v ^ 3 + vc ^ 3) := by
    refine intervalIntegral.integral_mono_on hb
      ((hc1.mul hc2).intervalIntegrable_of_Icc hb) (hc1.intervalIntegrable_of_Icc hb)
      fun v hv => ?_
    have hv0 := h₀.trans_le hv.1
    exact mul_le_of_le_one_right (by positivity) (directionFactor_le_one hvc hβ hv0 hv.2)
  rw [h.current_eq hτ hvc h₀ hb, beamCurrentDensity_eq hτ hvc h₀ hb, abs_mul, abs_of_nonneg h1]
  have h3 : |q * S * ξb * τ| = |ξb| * (q * S * τ) := by
    rw [show q * S * ξb * τ = q * S * τ * ξb by ring, abs_mul, abs_of_nonneg (by positivity),
      mul_comm]
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _)

/-- The momentum along the magnetic field that the beam transfers to the plasma by the drag and by
the scattering. Each ion brings the mean momentum `m v_b ξ_b`, and it has the mean momentum
`m v₀ ξ_b D(v₀)` left at the speed `v₀`. -/
lemma force_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (m : ℝ) :
    ∫ v in v₀..vb, m * (-slowingDownRate τ vc v + beamDeflectionFrequency τ vc β v * v) *
        directedSpeedDensity f v =
      S * (m * ξb * (vb - v₀ * directionFactor vc β vb v₀)) := by
  have hvb := h₀.trans_le hb
  have hd (v : ℝ) (hv : v ∈ uIcc v₀ vb) :
      HasDerivAt (fun v => S * (m * ξb * (v * directionFactor vc β vb v)))
        (m * (-slowingDownRate τ vc v + beamDeflectionFrequency τ vc β v * v) *
          directedSpeedDensity f v) v := by
    rw [uIcc_of_le hb] at hv
    have hv0 := h₀.trans_le hv.1
    have hpos : 0 < v ^ 3 + vc ^ 3 := by positivity
    refine ((((hasDerivAt_id v).fun_mul (hasDerivAt_directionFactor hvc hvb β
      hv0)).const_mul (m * ξb)).const_mul S).congr_deriv ?_
    rw [h.directedSpeedDensity_eq hτ hvc h₀ hv, beamSpeedDensity, slowingDownRate, neg_div, neg_neg,
      beamDeflectionFrequency]
    simp only [id]
    field_simp
  have hint : IntervalIntegrable (fun v => m * (-slowingDownRate τ vc v +
      beamDeflectionFrequency τ vc β v * v) * directedSpeedDensity f v) volume v₀ vb := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb fun v hv => ?_
    have hv0 := h₀.trans_le hv.1
    have hc : ContinuousAt (directedSpeedDensity f) v :=
      ((by fun_prop : Continuous fun v : ℝ => 2 * Real.pi * v ^ 2).mul
        (h.continuous_moment continuous_id)).continuousAt
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ hc)
    unfold slowingDownRate beamDeflectionFrequency
    have h1 : τ * v ^ 2 ≠ 0 := by positivity
    have h2 : τ * v ^ 3 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, directionFactor_self hvc hvb]
  ring

/-- The scattering does not change the heating power. -/
lemma power_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (m : ℝ) :
    ∫ v in v₀..vb, m * v * -slowingDownRate τ vc v * scatteredSpeedDensity f v =
      S * (m * vb ^ 2 / 2 - m * v₀ ^ 2 / 2) := by
  rw [← beamPowerDensity_eq hτ hvc h₀ hb, beamPowerDensity]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hb] at hv
  rw [h.scatteredSpeedDensity_eq hτ hvc h₀ hv]

end IsScatteredBeam

end Plasma
