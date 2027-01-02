/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The safety factor

The number of toroidal turns of a field line for one poloidal turn.

## i. Overview

In an axisymmetric torus a field line advances in the toroidal angle `φ` while it goes once around
in the poloidal angle `θ`. The safety factor `q` is the toroidal advance in units of `2 π` for one
poloidal turn. On a circular surface of minor radius `r` and major radius `R₀` the field line obeys
`dφ/dθ = r B_φ / (R B_θ)` with `R = R₀ + r cos θ`.

For a toroidal field `B_φ = B₀ R₀ / R` and a constant poloidal field `B_θ` the safety factor lies
between `(1 + ε)⁻²` and `(1 - ε)⁻²` times `r B₀ / (R₀ B_θ)`, where `ε = r / R₀`. The formula
`q = r B₀ / (R₀ B_θ)` is the limit of a large aspect ratio.

In that limit the safety factor is determined by the current `I` inside the surface through
`2 π r B_θ = μ₀ I`. The magnetic shear `ŝ = (r / q) dq/dr` then measures the peaking of the current,
`ŝ = 2 (1 - j / ⟨j⟩)`, where `⟨j⟩ = I / (π r²)` is the mean current density. It vanishes for a
uniform current.

The plasma current consists of a part driven by the induced electric field, the bootstrap current
and the current driven by beams and waves. A tokamak without induction needs the last two parts to
supply the complete current. In a stellarator external coils contribute to the rotational
transform, which remains if the net current is zero.

## ii. Key results

- `Plasma.safetyFactor` : The safety factor as an integral along the field line.
- `Plasma.circularSafetyFactor_mem_Icc` : The bounds for a circular surface.
- `Plasma.magneticShear` : The magnetic shear.
- `Plasma.magneticShear_cylindrical` : The shear in terms of the current density.
- `Plasma.PlasmaCurrent` : The parts of the plasma current.
- `Plasma.PlasmaCurrent.inductive_eq_zero_iff` : The condition for a noninductive tokamak.

## iii. Table of contents

- A. The safety factor of a circular surface
- B. Enclosed current and magnetic shear
- C. The parts of the current

## iv. References

* J. Wesson, Tokamaks. [ref: wesson_2011]
* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open MeasureTheory

/-!

## A. The safety factor of a circular surface

-/

/-- The safety factor for the rate `dφ/dθ` of the toroidal angle along the field line. -/
noncomputable def safetyFactor (rate : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, rate θ

/-- The safety factor for a constant rate is the rate. -/
lemma safetyFactor_const (c : ℝ) : safetyFactor (fun _ => c) = c := by
  rw [safetyFactor, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- The rate `r B_φ / (R B_θ)` on a circular surface with the toroidal field `B₀ R₀ / R` and the
constant poloidal field `Bp`, where `R = R₀ + r cos θ`. -/
noncomputable def circularRate (r R₀ B₀ Bp θ : ℝ) : ℝ :=
  r * (B₀ * R₀ / (R₀ + r * Real.cos θ)) / ((R₀ + r * Real.cos θ) * Bp)

/-- The safety factor of a circular surface lies between `(1 + ε)⁻²` and `(1 - ε)⁻²` times
`r B₀ / (R₀ Bp)`, where `ε = r / R₀`. -/
lemma circularSafetyFactor_mem_Icc {r R₀ B₀ Bp : ℝ} (hr : 0 ≤ r) (hR : r < R₀) (hB : 0 ≤ B₀)
    (hBp : 0 < Bp) :
    safetyFactor (circularRate r R₀ B₀ Bp) ∈
      Set.Icc (r * B₀ / (R₀ * Bp) * ((1 + r / R₀) ^ 2)⁻¹)
        (r * B₀ / (R₀ * Bp) * ((1 - r / R₀) ^ 2)⁻¹) := by
  have hR₀ : 0 < R₀ := hr.trans_lt hR
  have hlow (θ : ℝ) : 0 < R₀ + r * Real.cos θ := by
    nlinarith [Real.neg_one_le_cos θ, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr]
  have heq (θ : ℝ) : circularRate r R₀ B₀ Bp θ =
      r * B₀ * R₀ / Bp * ((R₀ + r * Real.cos θ) ^ 2)⁻¹ := by
    have := (hlow θ).ne'
    rw [circularRate]
    field_simp
  have hcont : Continuous (circularRate r R₀ B₀ Bp) := by
    rw [funext heq]
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => (pow_pos (hlow θ) 2).ne')
  have hc : 0 ≤ r * B₀ * R₀ / Bp := by positivity
  have hbound {m : ℝ → ℝ} {c : ℝ} (hm : Continuous m) (h : ∀ θ, c ≤ m θ) : c ≤ safetyFactor m := by
    rw [← safetyFactor_const c, safetyFactor, safetyFactor]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      intervalIntegrable_const (hm.intervalIntegrable _ _) fun θ _ => h θ) (by positivity)
  have hbound' {m : ℝ → ℝ} {c : ℝ} (hm : Continuous m) (h : ∀ θ, m θ ≤ c) :
      safetyFactor m ≤ c := by
    rw [← safetyFactor_const c, safetyFactor, safetyFactor]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hm.intervalIntegrable _ _) intervalIntegrable_const fun θ _ => h θ) (by positivity)
  have hm : 0 < R₀ - r := sub_pos.mpr hR
  have e1 : r * B₀ / (R₀ * Bp) * ((1 + r / R₀) ^ 2)⁻¹ =
      r * B₀ * R₀ / Bp * ((R₀ + r) ^ 2)⁻¹ := by
    have : 0 < R₀ + r := by positivity
    field_simp
  have e2 : r * B₀ / (R₀ * Bp) * ((1 - r / R₀) ^ 2)⁻¹ =
      r * B₀ * R₀ / Bp * ((R₀ - r) ^ 2)⁻¹ := by
    have h1 : 1 - r / R₀ = (R₀ - r) / R₀ := by field_simp
    rw [h1]
    field_simp
  rw [e1, e2]
  refine ⟨hbound hcont fun θ => ?_, hbound' hcont fun θ => ?_⟩
  · rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr
    have h2 := hlow θ
    gcongr
    linarith
  · rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr
    gcongr
    linarith

/-!

## B. Enclosed current and magnetic shear

-/

/-- The magnetic shear `(r / q) dq/dr`. -/
noncomputable def magneticShear (q : ℝ → ℝ) (r : ℝ) : ℝ := r / q r * deriv q r

/-- The safety factor `2 π r² B₀ / (μ₀ R₀ I)` for the current `I` inside the radius `r`, in the
limit of a large aspect ratio. -/
noncomputable def cylindricalSafetyFactor (𝓕 : FreeSpace) (R₀ B₀ : ℝ) (I : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.pi * r ^ 2 * B₀ / (𝓕.μ₀ * R₀ * I r)

/-- If the poloidal field is given by the enclosed current, `2 π r Bp = μ₀ I`, the safety factor is
`r B₀ / (R₀ Bp)`. -/
lemma cylindricalSafetyFactor_eq {𝓕 : FreeSpace} {R₀ B₀ Bp r : ℝ} {I : ℝ → ℝ} (hr : r ≠ 0)
    (h : 2 * Real.pi * r * Bp = 𝓕.μ₀ * I r) :
    cylindricalSafetyFactor 𝓕 R₀ B₀ I r = r * B₀ / (R₀ * Bp) := by
  have h1 : 𝓕.μ₀ * R₀ * I r = 2 * Real.pi * r * (R₀ * Bp) := by linear_combination -R₀ * h
  rw [cylindricalSafetyFactor, h1, show 2 * Real.pi * r ^ 2 * B₀ = 2 * Real.pi * r * (r * B₀) by
    ring, mul_div_mul_left _ _ (by positivity)]

/-- The shear is `2 (1 - j / ⟨j⟩)` for the current density `j` at the radius `r`, with the mean
current density `⟨j⟩ = I / (π r²)` inside the radius. -/
lemma magneticShear_cylindrical {𝓕 : FreeSpace} {R₀ B₀ r j : ℝ} {I : ℝ → ℝ} (hR : R₀ ≠ 0)
    (hB : B₀ ≠ 0) (hr : r ≠ 0) (hI : I r ≠ 0) (hj : HasDerivAt I (2 * Real.pi * r * j) r) :
    magneticShear (cylindricalSafetyFactor 𝓕 R₀ B₀ I) r =
      2 * (1 - j / (I r / (Real.pi * r ^ 2))) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hd : HasDerivAt (cylindricalSafetyFactor 𝓕 R₀ B₀ I)
      ((2 * Real.pi * (2 * r) * B₀ * (𝓕.μ₀ * R₀ * I r) -
        2 * Real.pi * r ^ 2 * B₀ * (𝓕.μ₀ * R₀ * (2 * Real.pi * r * j))) /
          (𝓕.μ₀ * R₀ * I r) ^ 2) r := by
    have h1 := (((hasDerivAt_pow 2 r).const_mul (2 * Real.pi)).mul_const B₀).fun_div
      (hj.const_mul (𝓕.μ₀ * R₀)) (mul_ne_zero (mul_ne_zero hμ hR) hI)
    refine h1.congr_deriv ?_
    simp
  have hπ := Real.pi_ne_zero
  rw [magneticShear, hd.deriv, cylindricalSafetyFactor]
  field_simp

/-!

## C. The parts of the current

-/

/-- The parts of the current in a toroidal plasma. -/
structure PlasmaCurrent where
  /-- The current driven by the induced electric field. -/
  inductivePart : ℝ
  /-- The bootstrap current. -/
  bootstrap : ℝ
  /-- The current driven by beams and waves. -/
  driven : ℝ

namespace PlasmaCurrent

/-- The total current. -/
def total (I : PlasmaCurrent) : ℝ := I.inductivePart + I.bootstrap + I.driven

/-- A plasma with a nonzero total current needs no induction if and only if the fractions of the
bootstrap and the driven current add up to one. -/
lemma inductive_eq_zero_iff (I : PlasmaCurrent) (h : I.total ≠ 0) :
    I.inductivePart = 0 ↔ I.bootstrap / I.total + I.driven / I.total = 1 := by
  rw [← add_div, div_eq_one_iff_eq h, total]
  constructor <;> intro h1 <;> linarith

end PlasmaCurrent

/-- The rotational transform of a stellarator in the limit of a large aspect ratio. It is the sum of
the transform `ιext` of the external coils and the contribution `μ₀ R₀ I / (2 π r² B₀)` of the
current `I`. -/
noncomputable def stellaratorTransform (𝓕 : FreeSpace) (ιext R₀ B₀ I r : ℝ) : ℝ :=
  ιext + 𝓕.μ₀ * R₀ * I / (2 * Real.pi * r ^ 2 * B₀)

/-- Without a net current the transform of the external coils remains. -/
lemma stellaratorTransform_zero_current (𝓕 : FreeSpace) (ιext R₀ B₀ r : ℝ) :
    stellaratorTransform 𝓕 ιext R₀ B₀ 0 r = ιext := by
  simp [stellaratorTransform]

/-- Without external transform, as in a tokamak, the transform is the inverse of the safety
factor. -/
lemma stellaratorTransform_zero_external (𝓕 : FreeSpace) (R₀ B₀ r : ℝ) (I : ℝ → ℝ) :
    stellaratorTransform 𝓕 0 R₀ B₀ (I r) r = (cylindricalSafetyFactor 𝓕 R₀ B₀ I r)⁻¹ := by
  rw [stellaratorTransform, cylindricalSafetyFactor, zero_add, inv_div]

end Plasma
