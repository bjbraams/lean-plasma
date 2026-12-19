/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Physlib.Electromagnetism.Dynamics.Basic
import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
/-!

# The Harris current sheet

A plane current sheet in which the magnetic field reverses its direction.

## i. Overview

In the Harris sheet the magnetic field `B₀ tanh (x / a)` points along the second coordinate axis and
reverses its direction across the plane `x = 0`. The current flows along the third axis within a
distance of order `a` from that plane. The plasma pressure is largest at the reversal and balances
the magnetic pressure, so that the total pressure is uniform.

## ii. Key results

- `Plasma.HarrisSheet` : The parameters of the sheet.
- `Plasma.HarrisSheet.pressure_add_magneticPressure` : The total pressure is uniform.
- `Plasma.HarrisSheet.hasDerivAt_magneticField` : Ampère's law for the sheet.
- `Plasma.HarrisSheet.hasDerivAt_pressure` : The balance of the pressure gradient and the magnetic
  force.

## iii. Table of contents

- A. The fields of the sheet
- B. Ampère's law and force balance

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

open Electromagnetism Real

/-!

## A. The fields of the sheet

-/

/-- The parameters of a Harris sheet. -/
structure HarrisSheet where
  /-- The magnetic field far from the sheet. -/
  B₀ : ℝ
  /-- The half-width of the sheet. -/
  a : ℝ
  /-- The plasma pressure far from the sheet. -/
  p₀ : ℝ
  /-- The thickness of the sheet is positive. -/
  a_pos : 0 < a

namespace HarrisSheet

variable (H : HarrisSheet) (𝓕 : FreeSpace)

/-- The component of the magnetic field along the second axis at distance `x` from the plane of
reversal. -/
noncomputable def magneticField (x : ℝ) : ℝ := H.B₀ * tanh (x / H.a)

/-- The plasma pressure at distance `x` from the plane of reversal. -/
noncomputable def pressure (x : ℝ) : ℝ := H.p₀ + H.B₀ ^ 2 / (2 * 𝓕.μ₀) / cosh (x / H.a) ^ 2

/-- The component of the current density along the third axis at distance `x` from the plane of
reversal. -/
noncomputable def currentDensity (x : ℝ) : ℝ := H.B₀ / (𝓕.μ₀ * H.a) / cosh (x / H.a) ^ 2

/-- The sum of the plasma pressure and the magnetic pressure is uniform. -/
lemma pressure_add_magneticPressure (x : ℝ) :
    H.pressure 𝓕 x + H.magneticField x ^ 2 / (2 * 𝓕.μ₀) = H.p₀ + H.B₀ ^ 2 / (2 * 𝓕.μ₀) := by
  have hc : cosh (x / H.a) ≠ 0 := (cosh_pos _).ne'
  have hμ := 𝓕.μ₀_ne_zero
  rw [pressure, magneticField, tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -H.B₀ ^ 2 * cosh_sq (x / H.a)

/-!

## B. Ampère's law and force balance

-/

/-- The derivative `1 - tanh² z` of the hyperbolic tangent is the inverse square of the hyperbolic
cosine. -/
lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt tanh (1 / cosh z ^ 2) z := by
  refine (_root_.hasDerivAt_tanh z).congr_deriv ?_
  have hc : cosh z ≠ 0 := (cosh_pos z).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  rw [cosh_sq, add_sub_cancel_left]

/-- Ampère's law: the derivative of the magnetic field is `μ₀` times the current density. -/
lemma hasDerivAt_magneticField (x : ℝ) :
    HasDerivAt H.magneticField (𝓕.μ₀ * H.currentDensity 𝓕 x) x := by
  have ha := H.a_pos.ne'
  have hμ := 𝓕.μ₀_ne_zero
  have h := ((hasDerivAt_tanh (x / H.a)).comp x ((hasDerivAt_id x).div_const H.a)).const_mul H.B₀
  refine h.congr_deriv ?_
  rw [currentDensity]
  field_simp

/-- The pressure gradient equals the component `-j B` of the magnetic force `J ⨯ B` across the
sheet. -/
lemma hasDerivAt_pressure (x : ℝ) :
    HasDerivAt (H.pressure 𝓕) (-(H.currentDensity 𝓕 x * H.magneticField x)) x := by
  have hμ := 𝓕.μ₀_ne_zero
  have hp : H.pressure 𝓕 = fun x =>
      H.p₀ + H.B₀ ^ 2 / (2 * 𝓕.μ₀) - H.magneticField x ^ 2 / (2 * 𝓕.μ₀) := by
    funext y
    rw [← H.pressure_add_magneticPressure 𝓕 y]
    ring
  rw [hp]
  have hB := (H.hasDerivAt_magneticField 𝓕 x).pow 2
  refine ((hB.div_const (2 * 𝓕.μ₀)).const_sub _).congr_deriv ?_
  field_simp
  ring

end HarrisSheet

end Plasma
