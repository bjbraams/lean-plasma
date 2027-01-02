/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Alpha.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import Physlib.Electromagnetism.Dynamics.Basic
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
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
- `Plasma.HarrisSheet.sheetField` : The magnetic field as a vector field in space.
- `Plasma.HarrisSheet.isStaticEquilibrium` : The sheet is a static equilibrium.

## iii. Table of contents

- A. The fields of the sheet
- B. Ampère's law and force balance
- C. The static equilibrium

## iv. References

* E. G. Harris, On a plasma sheath separating regions of oppositely directed magnetic field.
  [ref: harris_1962]
-/

@[expose] public section

namespace Plasma

open Electromagnetism FluidDynamics Matrix Real Space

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
  /-- The half-width of the sheet is positive. -/
  a_pos : 0 < a

namespace HarrisSheet

variable (H : HarrisSheet) (𝓕 : FreeSpace)

/-- The component of the magnetic field along the second axis at distance `x` from the plane of
reversal. -/
noncomputable def magneticField (x : ℝ) : ℝ := H.B₀ * tanh (x / H.a)

/-- The magnetic field of the sheet as a vector field in space. The first axis is normal to the
sheet and the field is along the second axis. -/
noncomputable def sheetField (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  H.magneticField (x 0) • EuclideanSpace.single 1 1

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

/-- The magnetic field is differentiable. -/
lemma differentiable_magneticField : Differentiable ℝ H.magneticField := fun x => by
  have h := ((hasDerivAt_tanh (x / H.a)).comp x ((hasDerivAt_id x).div_const H.a)).const_mul H.B₀
  exact h.differentiableAt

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

/-!

## C. The static equilibrium

-/

/-- The derivatives in space of a function of the distance `x 0` from the plane of reversal. -/
private lemma deriv_comp_coord {g : ℝ → ℝ} {g' : ℝ} {x : Space} (hg : HasDerivAt g g' (x 0))
    (j : Fin 3) : ∂[j] (fun x : Space => g (x 0)) x = if j = 0 then g' else 0 := by
  have h2 : HasFDerivAt (fun x : Space => x 0) (fderiv ℝ (fun x : Space => x 0) x) x :=
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x 0) x).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Space => g (x 0)) _ x :=
    hg.comp_hasFDerivAt (f := fun x : Space => x 0) x h2
  have h4 : fderiv ℝ (fun x : Space => x 0) x (Space.basis j) = if j = 0 then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
  rw [Space.deriv_eq, h3.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, h4, mul_ite, mul_one, mul_zero]

/-- The curl and the divergence of the magnetic field of the sheet. -/
lemma curl_sheetField (x : Space) :
    (∇ ⨯ H.sheetField) x =
      (𝓕.μ₀ * H.currentDensity 𝓕 (x 0)) • EuclideanSpace.single 2 1 ∧
      (∇ ⬝ H.sheetField) x = 0 := by
  have h1 := deriv_comp_coord (H.hasDerivAt_magneticField 𝓕 (x 0))
  have h0 (j : Fin 3) : ∂[j] (fun _ : Space => (0 : ℝ)) x = 0 := by simp [Space.deriv_eq]
  have c0 : (fun x => H.sheetField x 0) = fun _ => 0 := by funext x; simp [sheetField]
  have c1 : (fun x => H.sheetField x 1) = fun x => H.magneticField (x 0) := by
    funext x
    simp [sheetField]
  have c2 : (fun x => H.sheetField x 2) = fun _ => 0 := by funext x; simp [sheetField]
  constructor
  · refine ext_three ?_ ?_ ?_ <;> simp [curl, c0, c1, c2, h1, h0]
  · simp [Space.div, Fin.sum_univ_three, c0, c1, c2, h1, h0]

/-- The magnetic field of the sheet is differentiable. -/
lemma differentiable_sheetField : Differentiable ℝ H.sheetField := fun x =>
  ((H.differentiable_magneticField (x 0)).comp x
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x 0) x)).smul_const _

/-- The Harris sheet is a static equilibrium in all of space. -/
lemma isStaticEquilibrium : IsStaticEquilibrium 𝓕 H.sheetField
    (fun x => H.currentDensity 𝓕 (x 0) • EuclideanSpace.single 2 1)
    fun x => H.pressure 𝓕 (x 0) where
  isOpen := isOpen_univ
  differentiable_magneticField := H.differentiable_sheetField
  differentiableAt_pressure x _ := DifferentiableAt.comp (g := H.pressure 𝓕)
    (f := fun x : Space => x 0) x (H.hasDerivAt_pressure 𝓕 (x 0)).differentiableAt (by fun_prop)
  div_eq_zero x := (H.curl_sheetField 𝓕 x).2
  ampere x := by rw [(H.curl_sheetField 𝓕 x).1, smul_smul]
  force_balance x _ := by
    have h1 := deriv_comp_coord (H.hasDerivAt_pressure 𝓕 (x 0))
    refine ext_three ?_ ?_ ?_ <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, grad_apply, h1, sheetField] <;>
    simp

end HarrisSheet

end Plasma
