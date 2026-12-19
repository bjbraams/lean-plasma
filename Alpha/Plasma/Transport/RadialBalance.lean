/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# The balance of energy and particles across magnetic surfaces

One-dimensional transport equations for averages over magnetic surfaces.

## i. Overview

On nested magnetic surfaces with label `r` and enclosed volume `V(r)` the average `u` of a density
over a surface satisfies `∂(V' u)/∂t + ∂(V' Γ)/∂r = V' S`, with the average `Γ` of the flux through
the surface and the average `S` of the source. The flux through the axis vanishes. Integration
from the axis gives the global balance. In a steady state the flux through a surface equals the
source within it.

In a cylinder with a uniform source and a uniform diffusivity the steady profile is a parabola.

The fusion power is the volume average of the product of the fuel densities and the reactivity.
It differs from the product of the averages by covariances of the profiles.

## ii. Key results

- `Plasma.IsRadialBalance` : The balance equation on nested surfaces.
- `Plasma.IsRadialBalance.hasDerivAt_content` : The global balance.
- `Plasma.IsRadialBalance.steady_flux_eq` : The flux in a steady state.
- `Plasma.steady_cylindrical_profile` : The parabolic profile in a cylinder.
- `Plasma.integral_mul_mul_eq_covariance` : The effect of profiles on the average reaction rate.

## iii. Table of contents

- A. The balance on nested surfaces
- B. A cylinder with a uniform source
- C. The average of a reaction rate

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, on transport. [ref: freidberg_2007]
* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain as measured against
  the Lawson criterion, on profile effects. [ref: wurzel_hsu_2022]
-/

@[expose] public section

namespace Plasma

open MeasureTheory ProbabilityTheory Set

/-!

## A. The balance on nested surfaces

-/

/-- The content `U = V' u` per unit of the surface label, the flux `G = V' Γ` through the surface
and the source `Q = V' S` per unit of the surface label satisfy the balance equation
`∂U/∂t + ∂G/∂r = Q`. The flux through the axis at `r = 0` is zero. -/
structure IsRadialBalance (U G Q : ℝ → ℝ → ℝ) : Prop where
  /-- The content is continuously differentiable. -/
  contDiff_content : ContDiff ℝ 1 (Function.uncurry U)
  /-- The flux is continuously differentiable. -/
  contDiff_flux : ContDiff ℝ 1 (Function.uncurry G)
  /-- The balance equation. -/
  balance : ∀ t r, deriv (fun t => U t r) t + deriv (G t) r = Q t r
  /-- No flux passes through the axis. -/
  flux_axis : ∀ t, G t 0 = 0

namespace IsRadialBalance

variable {U G Q : ℝ → ℝ → ℝ}

/-- The integral of the derivative of the flux from the axis to the radius `a` is the flux at `a`,
since the flux at the axis is zero. -/
private lemma integral_deriv_flux (h : IsRadialBalance U G Q) (t a : ℝ) :
    ∫ r in (0 : ℝ)..a, deriv (G t) r = G t a := by
  have hG : ContDiff ℝ 1 (G t) := h.contDiff_flux.comp (contDiff_const.prodMk contDiff_id)
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun r _ => (hG.differentiable one_ne_zero).differentiableAt)
    ((hG.continuous_deriv le_rfl).intervalIntegrable _ _), h.flux_axis, sub_zero]

/-- The content within the surface with label `a` changes by the source within the surface and the
flux through it. -/
lemma hasDerivAt_content (h : IsRadialBalance U G Q) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..a, U t r) ((∫ r in (0 : ℝ)..a, Q t r) - G t a) t := by
  have hU := h.contDiff_content
  have hd (r : ℝ) : HasDerivAt (fun t => U t r) (fderiv ℝ (Function.uncurry U) (t, r) (1, 0)) t :=
    ((hU.differentiable one_ne_zero (t, r)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, r)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r)))
  have hcU : Continuous fun r => deriv (fun t => U t r) t := by
    simp only [fun r => (hd r).deriv]
    exact ((hU.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun r : ℝ => (t, r)))
      |>.clm_apply continuous_const
  have hG : ContDiff ℝ 1 (G t) := h.contDiff_flux.comp (contDiff_const.prodMk contDiff_id)
  have h1 := (hasFDerivAt_setIntegral_of_contDiff (μ := volume) hU
    (isCompact_Icc (a := (0 : ℝ)) (b := a)) t).hasDerivAt
  have hval : (∫ r in Icc 0 a, (fderiv ℝ (Function.uncurry U) (t, r)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = ∫ r in Icc 0 a, deriv (fun t => U t r) t := by
    have hi : IntegrableOn (fun r => (fderiv ℝ (Function.uncurry U) (t, r)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (Icc 0 a) :=
      (((hU.continuous_fderiv one_ne_zero).comp
        (by fun_prop : Continuous fun r : ℝ => (t, r))).clm_comp
          continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [ContinuousLinearMap.integral_apply hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp [(hd r).deriv]
  rw [hval] at h1
  simp only [integral_Icc_eq_integral_Ioc, Function.uncurry_apply_pair,
    ← intervalIntegral.integral_of_le ha] at h1
  refine h1.congr_deriv ?_
  rw [← h.integral_deriv_flux t a]
  have hQ : (fun r => Q t r) = fun r => deriv (fun t => U t r) t + deriv (G t) r :=
    funext fun r => (h.balance t r).symm
  rw [hQ, intervalIntegral.integral_add (hcU.intervalIntegrable _ _)
    ((hG.continuous_deriv le_rfl).intervalIntegrable _ _), add_sub_cancel_right]

/-- In a steady state the flux through a surface equals the source within it. -/
lemma steady_flux_eq (h : IsRadialBalance U G Q) {t : ℝ} (hs : ∀ r, deriv (fun t => U t r) t = 0)
    (a : ℝ) : G t a = ∫ r in (0 : ℝ)..a, Q t r := by
  rw [← h.integral_deriv_flux t a]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have := h.balance t r
  rw [hs, zero_add] at this
  exact this

end IsRadialBalance

/-!

## B. A cylinder with a uniform source

-/

/-- The steady temperature profile in a cylinder of radius `a` with a uniform heat source `S` and a
uniform heat conductivity `κ` is the parabola `T(a) + S (a² - r²) / (4 κ)`. The heat flux is
`-κ dT/dr`, and the heat that passes a cylinder of radius `r` vanishes at the axis. -/
lemma steady_cylindrical_profile {T T' : ℝ → ℝ} {κ S a r : ℝ} (hκ : κ ≠ 0)
    (hT : ∀ r, 0 ≤ r → HasDerivAt T (T' r) r)
    (hbal : ∀ r, 0 ≤ r → HasDerivAt (fun r => r * (-κ * T' r)) (r * S) r) (hr : 0 ≤ r)
    (hra : r ≤ a) : T r = T a + S * (a ^ 2 - r ^ 2) / (4 * κ) := by
  have hflux (x : ℝ) (hx : 0 ≤ x) : x * (-κ * T' x) = S * x ^ 2 / 2 := by
    have hd (y : ℝ) (hy : 0 ≤ y) :
        HasDerivAt (fun y => y * (-κ * T' y) - S * y ^ 2 / 2) 0 y := by
      refine ((hbal y hy).fun_sub (((hasDerivAt_pow 2 y).const_mul S).div_const 2)).congr_deriv ?_
      push_cast
      ring
    have h := constant_of_has_deriv_right_zero (a := 0) (b := x)
      (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hd y hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
    simp only [zero_mul, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] at h
    linarith
  have hd (x : ℝ) (hx : x ∈ Ioo r a) : HasDerivAt (fun x => T x + S * x ^ 2 / (4 * κ)) 0 x := by
    have hx0 : 0 < x := hr.trans_lt hx.1
    refine ((hT x hx0.le).fun_add (((hasDerivAt_pow 2 x).const_mul S).div_const
      (4 * κ))).congr_deriv ?_
    have h1 := hflux x hx0.le
    have h2 : T' x = -(S * x / (2 * κ)) := by
      field_simp
      refine mul_left_cancel₀ hx0.ne' ?_
      linarith
    rw [h2]
    push_cast
    field_simp
    ring
  have hc : ContinuousOn (fun x => T x + S * x ^ 2 / (4 * κ)) (Icc r a) :=
    ContinuousOn.add (fun x hx => (hT x (hr.trans hx.1)).continuousAt.continuousWithinAt)
      (by fun_prop)
  have h : T r + S * r ^ 2 / (4 * κ) = T a + S * a ^ 2 / (4 * κ) := by
    rcases hra.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨c, -, h1⟩ := exists_hasDerivAt_eq_slope _ _ hlt hc hd
      rw [eq_comm, div_eq_zero_iff, or_iff_left (sub_pos.mpr hlt).ne'] at h1
      linarith
  rw [mul_sub, sub_div]
  linarith

/-!

## C. The average of a reaction rate

-/

/-- The average of the product of two densities and a reactivity is the product of the averages plus
two covariances. The measure `μ` is the volume divided by the total volume. -/
lemma integral_mul_mul_eq_covariance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n₁ n₂ S : X → ℝ} (h₁ : MemLp n₁ 2 μ) (h₂ : MemLp n₂ 2 μ)
    (h₁₂ : MemLp (n₁ * n₂) 2 μ) (hS : MemLp S 2 μ) :
    ∫ x, n₁ x * n₂ x * S x ∂μ = (∫ x, n₁ x ∂μ) * (∫ x, n₂ x ∂μ) * (∫ x, S x ∂μ) +
      cov[n₁, n₂; μ] * (∫ x, S x ∂μ) + cov[n₁ * n₂, S; μ] := by
  have h3 := covariance_eq_sub h₁ h₂
  have h4 := covariance_eq_sub h₁₂ hS
  simp only [Pi.mul_apply] at h3 h4
  rw [h3, h4]
  ring

end Plasma
