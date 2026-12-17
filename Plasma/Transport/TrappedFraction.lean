/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The fraction of trapped particles

The part of velocity space in which particles are reflected along a field line.

## i. Overview

A particle at a point with the field strength `B` is trapped if the magnetic field along its line
reaches a maximum `B_max` at which its parallel velocity would be zero. With the cosine `ξ` of the
pitch angle this is the condition `(1 - ξ²) B_max > B`. In an isotropic distribution the cosine is
uniformly distributed between `-1` and `1`, and the local fraction of trapped particles is
`√(1 - B / B_max)`.

Transport theory uses a different average over the magnetic surface, the effective trapped
fraction

`f_t = 1 - (3/4) ⟨B²⟩ ∫₀^(1/B_max) λ dλ / ⟨√(1 - λ B)⟩`.

It does not change if the field strength is multiplied by a constant, and it is zero if the field
strength is constant on the surface.

## ii. Key results

- `Plasma.volume_trapped` : The local fraction of trapped particles.
- `Plasma.effectiveTrappedFraction` : The effective trapped fraction.
- `Plasma.effectiveTrappedFraction_const_mul` : The invariance under rescaling.
- `Plasma.effectiveTrappedFraction_const` : It is zero for a constant field strength.

## iii. Table of contents

- A. The local fraction
- B. The effective fraction

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* F. L. Hinton and R. D. Hazeltine, Theory of plasma transport in toroidal confinement systems.
  [ref: hinton_hazeltine_1976]
-/

@[expose] public section

namespace Plasma

open MeasureTheory

/-!

## A. The local fraction

-/

/-- The set of pitch-angle cosines of trapped particles has the length `2 √(1 - B / B_max)`. As the
interval from `-1` to `1` has the length `2`, the local trapped fraction is `√(1 - B / B_max)`. -/
lemma volume_trapped {B Bmax : ℝ} (hB : 0 ≤ B) (hmax : 0 < Bmax) :
    volume {ξ : ℝ | |ξ| ≤ 1 ∧ B < (1 - ξ ^ 2) * Bmax} =
      ENNReal.ofReal (2 * √(1 - B / Bmax)) := by
  have h : {ξ : ℝ | |ξ| ≤ 1 ∧ B < (1 - ξ ^ 2) * Bmax} =
      Set.Ioo (-√(1 - B / Bmax)) (√(1 - B / Bmax)) := by
    ext ξ
    rw [Set.mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_comm, div_lt_iff₀ hmax]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h1 : 0 < 1 - ξ ^ 2 := pos_of_mul_pos_left (hB.trans_lt h) hmax.le
    exact (sq_le_one_iff_abs_le_one ξ).mp (by linarith)
  rw [h, Real.volume_Ioo]
  congr 1
  ring

/-!

## B. The effective fraction

-/

variable {α : Type*} [MeasurableSpace α]

/-- The effective trapped fraction for the field strength `B` on a surface with the normalized
measure `σ` and the maximum `Bmax`. -/
noncomputable def effectiveTrappedFraction (σ : Measure α) (B : α → ℝ) (Bmax : ℝ) : ℝ :=
  1 - 3 / 4 * (∫ x, B x ^ 2 ∂σ) *
    ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ

/-- The effective trapped fraction does not change if the field strength is multiplied by a positive
constant. -/
lemma effectiveTrappedFraction_const_mul (σ : Measure α) (B : α → ℝ) (Bmax : ℝ) {c : ℝ}
    (hc : 0 < c) :
    effectiveTrappedFraction σ (fun x => c * B x) (c * Bmax) =
      effectiveTrappedFraction σ B Bmax := by
  have h1 : ∫ l in (0 : ℝ)..1 / (c * Bmax), l / ∫ x, √(1 - l * (c * B x)) ∂σ =
      (c ^ 2)⁻¹ * ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ := by
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / (c * Bmax))
      (fun l => l / ∫ x, √(1 - l * B x) ∂σ) hc.ne'
    have h3 : c * (1 / (c * Bmax)) = 1 / Bmax := by
      rw [one_div, mul_inv, mul_inv_cancel_left₀ hc.ne', one_div]
    rw [mul_zero, h3, smul_eq_mul] at h2
    have h4 (l : ℝ) : l / ∫ x, √(1 - l * (c * B x)) ∂σ =
        c⁻¹ * (c * l / ∫ x, √(1 - c * l * B x) ∂σ) := by
      rw [mul_div_assoc, inv_mul_cancel_left₀ hc.ne']
      simp only [mul_assoc, mul_left_comm l c]
    simp only [h4, intervalIntegral.integral_const_mul, h2]
    rw [← mul_assoc, sq, mul_inv]
  have h5 : ∫ x, (c * B x) ^ 2 ∂σ = c ^ 2 * ∫ x, B x ^ 2 ∂σ := by
    simp only [mul_pow, integral_const_mul]
  rw [effectiveTrappedFraction, effectiveTrappedFraction, h1, h5]
  have := hc.ne'
  field_simp

/-- The integral of `l / √(1 - l)` from zero to one is `4 / 3`. -/
private lemma integral_div_sqrt : ∫ l in (0 : ℝ)..1, l / √(1 - l) = 4 / 3 := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun l : ℝ => (1 - l) / √l) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at h1
  rw [h1]
  have h2 : ∫ l in (0 : ℝ)..1, (1 - l) / √l =
      ∫ l in (0 : ℝ)..1, (l ^ (-(1 / 2) : ℝ) - l ^ (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun l hl => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hl
    have hs : √l ≠ 0 := (Real.sqrt_pos.mpr hl.1).ne'
    rw [Real.rpow_neg hl.1.le, ← Real.sqrt_eq_rpow, eq_sub_iff_add_eq, div_add' _ _ _ hs,
      Real.mul_self_sqrt hl.1.le, sub_add_cancel, one_div]
  rw [h2, intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), integral_rpow (.inl (by norm_num)),
    integral_rpow (.inl (by norm_num))]
  norm_num

/-- The effective trapped fraction is zero if the field strength is constant. -/
lemma effectiveTrappedFraction_const (σ : Measure α) [IsProbabilityMeasure σ] {b : ℝ}
    (hb : 0 < b) : effectiveTrappedFraction σ (fun _ => b) b = 0 := by
  have h1 := effectiveTrappedFraction_const_mul σ (fun _ => 1) 1 hb
  simp only [mul_one] at h1
  rw [h1, effectiveTrappedFraction]
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, div_one]
  rw [integral_div_sqrt]
  norm_num

end Plasma
