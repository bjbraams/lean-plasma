/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
/-!

# Diffusion of the poloidal field in a cylinder

The penetration of the current into a resistive plasma column.

## i. Overview

In a straight cylinder with the axis along `z` the axial current density `j(t, r)` and the axial
electric field `E(t, r)` are related to the azimuthal magnetic field `B(t, r)` by

* the law of Ampère, `μ₀ j = r⁻¹ ∂(r B)/∂r`,
* the law of Faraday, `∂B/∂t = ∂E/∂r`,
* the law of Ohm, `E = η (j - j_n)`, where `j_n` is the current density that is driven without an
  electric field, such as the bootstrap current.

The magnetic field then diffuses, `∂B/∂t = ∂/∂r ((η / μ₀) r⁻¹ ∂(r B)/∂r - η j_n)`. At the boundary
`r = a` the field is determined by the total current, and the electric field there is the loop
voltage divided by the length `2 π R₀` of the column. In a steady state the electric field does not
depend on the radius, and the loop voltage is zero if the current is driven completely without it.

In terms of `r / a` and `t η / (μ₀ a²)` the equation contains no parameters for a constant `η`, so
that the time scale is `μ₀ a² / η`. The field `J₁(k r) exp (-η k² t / μ₀)` is an exact solution.

## ii. Key results

- `Plasma.IsCylindricalCurrent` : The equations of the resistive cylinder.
- `Plasma.IsCylindricalCurrent.diffusion` : The diffusion of the poloidal field.
- `Plasma.IsCylindricalCurrent.loopVoltage_eq` : The loop voltage in a steady state.
- `Plasma.IsCylindricalCurrent.rescale` : The time scale.
- `Plasma.isCylindricalCurrent_besselJOne` : A decaying solution.

## iii. Table of contents

- A. The equations
- B. The steady state
- C. The time scale

## iv. References

* J. Wesson, Tokamaks. [ref: wesson_2011]
-/

@[expose] public section

namespace Plasma

/-!

## A. The equations

-/

/-- The azimuthal magnetic field `B`, the axial electric field `E` and the axial current density `j`
of a resistive cylinder as functions of the time and the radius, for the resistivity `η` and the
noninductive current density `jn`. -/
structure IsCylindricalCurrent (μ₀ : ℝ) (η : ℝ → ℝ) (jn B E j : ℝ → ℝ → ℝ) : Prop where
  /-- The law of Ampère. -/
  ampere : ∀ t r, 0 < r → μ₀ * j t r = deriv (fun r => r * B t r) r / r
  /-- The law of Faraday. -/
  faraday : ∀ t r, 0 < r → deriv (fun t => B t r) t = deriv (E t) r
  /-- The law of Ohm. -/
  ohm : ∀ t r, 0 < r → E t r = η r * (j t r - jn t r)
  /-- The magnetic field is a differentiable function of the radius. -/
  differentiableAt_radius : ∀ t r, 0 < r → DifferentiableAt ℝ (B t) r
  /-- The magnetic field is a differentiable function of the time. -/
  differentiableAt_time : ∀ t r, 0 < r → DifferentiableAt ℝ (fun t => B t r) t
  /-- The electric field is a differentiable function of the radius. -/
  differentiableAt_electricField : ∀ t r, 0 < r → DifferentiableAt ℝ (E t) r

namespace IsCylindricalCurrent

variable {μ₀ : ℝ} {η : ℝ → ℝ} {jn B E j : ℝ → ℝ → ℝ}

/-- The diffusion of the azimuthal magnetic field. -/
lemma diffusion (h : IsCylindricalCurrent μ₀ η jn B E j) (hμ : μ₀ ≠ 0) (t : ℝ) {r : ℝ}
    (hr : 0 < r) : deriv (fun t => B t r) t =
      deriv (fun r => η r / μ₀ * (deriv (fun r => r * B t r) r / r) - η r * jn t r) r := by
  rw [h.faraday t r hr]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [h.ohm t s hs, ← h.ampere t s hs]
  field_simp

/-!

## B. The steady state

-/

/-- In a steady state the electric field is uniform. The loop voltage `2 π R₀ E` for a column of the
length `2 π R₀` is then the same at all radii, and it is zero if the current density equals the
noninductive current density at one radius. -/
lemma loopVoltage_eq (h : IsCylindricalCurrent μ₀ η jn B E j) {t : ℝ}
    (hsteady : ∀ r, 0 < r → deriv (fun t => B t r) t = 0) (R₀ : ℝ) {r a : ℝ} (hr : 0 < r)
    (ha : 0 < a) : 2 * Real.pi * R₀ * E t a = 2 * Real.pi * R₀ * (η r * (j t r - jn t r)) := by
  have h1 : E t a = E t r :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s := Set.Ioi (0 : ℝ)) isPreconnected_Ioi
      (fun r hr => (h.differentiableAt_electricField t r hr).differentiableWithinAt)
      (fun r hr => (h.faraday t r hr).symm.trans (hsteady r hr)) ha hr
  rw [h1, h.ohm t r hr]

/-!

## C. The time scale

-/

/-- For a constant resistivity the fields as functions of the scaled radius `r / a` and the scaled
time `t η / (μ₀ a²)` satisfy the same equations with the permeability and the resistivity one. The
current densities are scaled with `μ₀ a` and the electric field with `η / (μ₀ a)`. -/
lemma rescale {η a : ℝ} (h : IsCylindricalCurrent μ₀ (fun _ => η) jn B E j) (hμ : μ₀ ≠ 0)
    (hη : η ≠ 0) (ha : 0 < a) :
    IsCylindricalCurrent 1 (fun _ => 1) (fun s x => μ₀ * a * jn (μ₀ * a ^ 2 / η * s) (a * x))
      (fun s x => B (μ₀ * a ^ 2 / η * s) (a * x))
        (fun s x => μ₀ * a / η * E (μ₀ * a ^ 2 / η * s) (a * x))
          fun s x => μ₀ * a * j (μ₀ * a ^ 2 / η * s) (a * x) where
  ampere s x hx := by
    have h1 := h.ampere (μ₀ * a ^ 2 / η * s) (a * x) (mul_pos ha hx)
    have h2 := deriv_comp_mul_left a (fun r => r * B (μ₀ * a ^ 2 / η * s) r) x
    have h3 : (fun x => x * B (μ₀ * a ^ 2 / η * s) (a * x)) =
        fun x => a⁻¹ * (a * x * B (μ₀ * a ^ 2 / η * s) (a * x)) := by
      ext x
      field_simp
    rw [h3, deriv_const_mul_field, h2, smul_eq_mul, one_mul, mul_right_comm, h1]
    field_simp
  faraday s x hx := by
    have h1 := h.faraday (μ₀ * a ^ 2 / η * s) (a * x) (mul_pos ha hx)
    have h2 := deriv_comp_mul_left (μ₀ * a ^ 2 / η) (fun t => B t (a * x)) s
    have h3 := deriv_comp_mul_left a (E (μ₀ * a ^ 2 / η * s)) x
    rw [h2, deriv_const_mul_field, h3, h1, smul_eq_mul, smul_eq_mul]
    ring
  ohm s x hx := by
    rw [h.ohm _ _ (mul_pos ha hx)]
    field_simp
  differentiableAt_radius s x hx :=
    (h.differentiableAt_radius _ _ (mul_pos ha hx)).comp x (by fun_prop)
  differentiableAt_time s x hx :=
    (h.differentiableAt_time _ _ (mul_pos ha hx)).comp s
      (by fun_prop : DifferentiableAt ℝ (fun s => μ₀ * a ^ 2 / η * s) s)
  differentiableAt_electricField s x hx :=
    ((h.differentiableAt_electricField _ _ (mul_pos ha hx)).comp x (by fun_prop)).const_mul _

end IsCylindricalCurrent

/-- The magnetic field `J₁(k r) exp (-η k² t / μ₀)` decays without a noninductive current. For the
first zero of `J₁(k a)` or another wavenumber of the order `1 / a` the decay time is of the order
`μ₀ a² / η`. -/
lemma isCylindricalCurrent_besselJOne {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (η k : ℝ) :
    IsCylindricalCurrent μ₀ (fun _ => η) (fun _ _ => 0)
      (fun t r => Real.besselJOne (k * r) * Real.exp (-(η * k ^ 2 / μ₀) * t))
      (fun t r => η * k / μ₀ * Real.besselJZero (k * r) * Real.exp (-(η * k ^ 2 / μ₀) * t))
      fun t r => k / μ₀ * Real.besselJZero (k * r) * Real.exp (-(η * k ^ 2 / μ₀) * t) where
  ampere t r hr := by
    set c := Real.exp (-(η * k ^ 2 / μ₀) * t)
    have h1 : HasDerivAt (fun r => r * (Real.besselJOne (k * r) * c))
        (k * r * Real.besselJZero (k * r) * c) r := by
      rcases eq_or_ne k 0 with rfl | hk
      · simpa [Real.besselJOne_zero] using hasDerivAt_const r (0 : ℝ)
      have h2 := ((Real.hasDerivAt_mul_besselJOne (k * r)).comp r
        ((hasDerivAt_id r).const_mul k)).const_mul (k⁻¹ * c)
      refine (h2.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
      · simp only [Function.comp_apply]
        field_simp
      · field_simp
    rw [h1.deriv]
    field_simp
  faraday t r _ := by
    have h1 : HasDerivAt (fun t => Real.besselJOne (k * r) * Real.exp (-(η * k ^ 2 / μ₀) * t))
        (Real.besselJOne (k * r) * (Real.exp (-(η * k ^ 2 / μ₀) * t) * -(η * k ^ 2 / μ₀))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-(η * k ^ 2 / μ₀))).exp).const_mul
        (Real.besselJOne (k * r))
    have h2 := (((Real.hasDerivAt_besselJZero (k * r)).comp r
      ((hasDerivAt_id r).const_mul k)).const_mul (η * k / μ₀)).mul_const
        (Real.exp (-(η * k ^ 2 / μ₀) * t))
    refine h1.deriv.trans (Eq.trans ?_ h2.deriv.symm)
    ring
  ohm t r _ := by
    rw [sub_zero]
    ring
  differentiableAt_radius t r hr := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have h1 := ((Real.hasDerivAt_mul_besselJOne (k * r)).comp r
      ((hasDerivAt_id r).const_mul k)).differentiableAt
    refine ((h1.div (differentiableAt_id.const_mul k) (mul_ne_zero hk hr.ne')).mul_const
      (Real.exp (-(η * k ^ 2 / μ₀) * t))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    simp only [Function.comp_apply, id_eq, Pi.div_apply]
    rw [mul_div_cancel_left₀ _ (mul_ne_zero hk hs.ne')]
  differentiableAt_time t r _ := by fun_prop
  differentiableAt_electricField t r _ :=
    ((((Real.hasDerivAt_besselJZero (k * r)).comp r
      ((hasDerivAt_id r).const_mul k)).const_mul (η * k / μ₀)).mul_const _).differentiableAt

end Plasma
