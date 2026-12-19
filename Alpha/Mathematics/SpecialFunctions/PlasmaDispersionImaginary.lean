/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
/-!

# The plasma dispersion function on the imaginary axis

The function `1 + z Z(z)` is real and decreasing on the positive imaginary axis.

## i. Overview

For a positive real number `y` the number `1 + z Z(z)` at `z = i y`, with the plasma dispersion
function `Z`, is real and equal to `π ^ (-1/2) ∫ t² / (t² + y²) exp (-t²) dt`. It decreases from
the value one at `y = 0`.

## ii. Key results

- `plasmaDispersionImag` : The function `1 + i y Z(i y)`.
- `ofReal_plasmaDispersionImag` : The function is real.
- `plasmaDispersionImag_eq_integral` : The integral representation.
- `antitoneOn_plasmaDispersionImag` : The function is antitone.

## iii. Table of contents

- A. Values on the imaginary axis

## iv. References

* None.
-/

public section

open Complex MeasureTheory Set

open scoped Real

/-!

## A. Values on the imaginary axis

-/

/-- The real part of `1 + i y Z(i y)` for the plasma dispersion function `Z`. -/
noncomputable def plasmaDispersionImag (y : ℝ) : ℝ := (1 + I * y * plasmaDispersion (I * y)).re

/-- The function in terms of the plasma dispersion function. -/
lemma plasmaDispersionImag_def (y : ℝ) :
    plasmaDispersionImag y = (1 + I * y * plasmaDispersion (I * y)).re := (rfl)

/-- The value at zero. -/
@[simp]
lemma plasmaDispersionImag_zero : plasmaDispersionImag 0 = 1 := by
  simp [plasmaDispersionImag_def]

/-- The function is continuous. -/
@[fun_prop]
lemma continuous_plasmaDispersionImag : Continuous plasmaDispersionImag := by
  have h := differentiable_plasmaDispersion.continuous
  rw [funext plasmaDispersionImag_def]
  fun_prop

/-- The function `t² / (t² + y²)` with the weight `exp (-t²)` is integrable. -/
private lemma integrable_sq_div (y : ℝ) :
    Integrable fun t : ℝ => t ^ 2 / (t ^ 2 + y ^ 2) * Real.exp (-t ^ 2) := by
  have h : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  refine h.bdd_mul (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg y)) (by positivity)

/-- On the positive imaginary axis the number `1 + z Z(z)` at `z = i y` is the integral of
`t² / (t² + y²)` with the weight `exp (-t²) / √π`. In particular it is real. -/
private lemma one_add_mul_plasmaDispersion {y : ℝ} (hy : 0 < y) :
    1 + I * y * plasmaDispersion (I * y) =
      (((√π)⁻¹ * ∫ t : ℝ, t ^ 2 / (t ^ 2 + y ^ 2) * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  have hz : 0 < (I * y : ℂ).im := by simpa using hy
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set F : ℝ → ℂ := fun t => t * exp (-(t : ℂ) ^ 2) / (t - I * y) with hF
  have hne (t : ℝ) : (t - I * y : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg im h)
  have hi : Integrable F := by
    have h : Integrable fun t : ℝ => exp (-(t : ℂ) ^ 2) := by
      simpa using integrable_cexp_neg_mul_sq (b := 1) (by simp)
    refine (h.add ((integrable_gaussian_div_sub hz).const_mul (I * y))).congr
      (Filter.Eventually.of_forall fun t => ?_)
    have := hne t
    simp only [hF, Pi.add_apply]
    field_simp
    ring
  have h1 : ∫ t, F t = ∫ t, (F t + F (-t)) / 2 := by
    rw [integral_div, integral_add hi hi.comp_neg, integral_neg_eq_self F]
    ring
  have h2 : ∫ t, (F t + F (-t)) / 2 =
      ((∫ t : ℝ, t ^ 2 / (t ^ 2 + y ^ 2) * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h3 := hne t
    have h4 : (-t - I * y : ℂ) ≠ 0 := by simpa using hne (-t)
    have h5 : ((t : ℂ) ^ 2 + y ^ 2) = -((t - I * y) * (-t - I * y)) := by
      linear_combination (y : ℂ) ^ 2 * I_sq
    simp only [hF]
    push_cast
    rw [h5, neg_sq]
    field_simp
    ring
  have h3 := integral_mul_gaussian_div_sub hz
  rw [plasmaDispersion_eq_integral hz, ofReal_mul, ← h2, ← h1, ofReal_inv, h3]
  field_simp

/-- The integral representation on the positive imaginary axis. -/
lemma plasmaDispersionImag_eq_integral {y : ℝ} (hy : 0 < y) :
    plasmaDispersionImag y = (√π)⁻¹ * ∫ t : ℝ, t ^ 2 / (t ^ 2 + y ^ 2) * Real.exp (-t ^ 2) := by
  rw [plasmaDispersionImag_def, one_add_mul_plasmaDispersion hy, ofReal_re]

/-- The function `1 + z Z(z)` is real on the positive imaginary axis. -/
lemma ofReal_plasmaDispersionImag {y : ℝ} (hy : 0 < y) :
    (plasmaDispersionImag y : ℂ) = 1 + I * y * plasmaDispersion (I * y) := by
  rw [one_add_mul_plasmaDispersion hy, plasmaDispersionImag_eq_integral hy]

/-- The function `1 + i y Z(i y)` is antitone for `y ≥ 0`. -/
lemma antitoneOn_plasmaDispersionImag : AntitoneOn plasmaDispersionImag (Ici 0) := by
  have h : AntitoneOn plasmaDispersionImag (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy => by
    rw [plasmaDispersionImag_eq_integral hx, plasmaDispersionImag_eq_integral hy]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_sq_div y) (integrable_sq_div x)
      fun t => ?_) (by positivity)
    dsimp only
    gcongr
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have hlim (a : ℝ) : Filter.Tendsto (fun d => plasmaDispersionImag (a + d)) (nhdsWithin 0 (Ioi 0))
      (nhds (plasmaDispersionImag a)) := by
    have hc : Continuous fun d => plasmaDispersionImag (a + d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hlim y) (hlim x) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  exact h (add_pos_of_nonneg_of_pos hx hd) (add_pos_of_nonneg_of_pos hy hd) (by gcongr)

/-- The function `1 + i y Z(i y)` is at most one for `y ≥ 0`. -/
lemma plasmaDispersionImag_le_one {y : ℝ} (hy : 0 ≤ y) : plasmaDispersionImag y ≤ 1 := by
  simpa using antitoneOn_plasmaDispersionImag (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
