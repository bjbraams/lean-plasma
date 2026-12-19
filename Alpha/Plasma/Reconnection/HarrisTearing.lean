/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.HarrisSheet
/-!

# The outer tearing solution for the Harris sheet

The perturbed flux and the stability index of a plane current sheet.

## i. Overview

A resistive tearing perturbation with wave number `k` along the sheet satisfies, outside a thin
layer at the plane of field reversal, the equation `y'' = (K² - 2 / cosh² z) y` for the
perturbed flux. Here `z = x / a` is the scaled distance from the plane and `K = |k| a`. The solution
that decays far from the sheet is continuous at `z = 0`, but its derivative jumps. The jump relative
to the value at the plane, `Δ' = 2 (1 / K - K)` in units of `1 / a`, measures the free energy
available to the perturbation. It is positive exactly for wavelengths with `K < 1`.

## ii. Key results

- `Plasma.harrisTearingFlux` : The outer solution.
- `Plasma.harrisTearingFlux_ode` : The outer equation on the half-line `z > 0`.
- `Plasma.tendsto_harrisTearingFlux` : The outer solution vanishes far from the sheet.
- `Plasma.hasDerivWithinAt_harrisTearingFlux_right`,
  `Plasma.hasDerivWithinAt_harrisTearingFlux_left` : The one-sided derivatives at the plane.
- `Plasma.harrisDeltaPrime_eq` : The jump `Δ'`.
- `Plasma.harrisDeltaPrime_pos_iff` : The jump is positive exactly for `K < 1`.

## iii. Table of contents

- A. The solution on a half-line
- B. The outer solution
- C. The jump of the derivative

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

open Real Filter Topology

/-!

## A. The solution on a half-line

-/

/-- The solution `exp (-K z) (K + tanh z)` of the outer equation on the half-line `z ≥ 0`. -/
noncomputable def harrisTearingHalf (K z : ℝ) : ℝ := exp (-K * z) * (K + tanh z)

/-- The derivative of the solution on the half-line. -/
noncomputable def harrisTearingHalfDeriv (K z : ℝ) : ℝ :=
  exp (-K * z) * (1 / cosh z ^ 2 - K * (K + tanh z))

/-- The derivative of the exponential factor in the outer solution. -/
lemma hasDerivAt_exp_neg_mul (K z : ℝ) :
    HasDerivAt (fun z => exp (-K * z)) (-K * exp (-K * z)) z := by
  have h := ((hasDerivAt_id z).const_mul (-K)).exp
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- The function `harrisTearingHalfDeriv K` is the derivative of `harrisTearingHalf K`. -/
lemma hasDerivAt_harrisTearingHalf (K z : ℝ) :
    HasDerivAt (harrisTearingHalf K) (harrisTearingHalfDeriv K z) z := by
  refine ((hasDerivAt_exp_neg_mul K z).mul
    ((HarrisSheet.hasDerivAt_tanh z).const_add K)).congr_deriv ?_
  rw [harrisTearingHalfDeriv]
  ring

/-- The solution on the half-line satisfies `y'' = (K² - 2 / cosh² z) y`. -/
lemma hasDerivAt_harrisTearingHalfDeriv (K z : ℝ) :
    HasDerivAt (harrisTearingHalfDeriv K)
      ((K ^ 2 - 2 / cosh z ^ 2) * harrisTearingHalf K z) z := by
  have hc : cosh z ≠ 0 := (cosh_pos z).ne'
  have hsech : HasDerivAt (fun z => 1 / cosh z ^ 2) (-2 * tanh z / cosh z ^ 2) z := by
    have h := ((hasDerivAt_cosh z).pow 2).inv (pow_ne_zero 2 hc)
    simp only [one_div]
    refine h.congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    simp only [Pi.pow_apply]
    field_simp
    ring
  refine ((hasDerivAt_exp_neg_mul K z).mul
    (hsech.fun_sub (((HarrisSheet.hasDerivAt_tanh z).const_add K).const_mul K))).congr_deriv ?_
  rw [harrisTearingHalf]
  ring

/-!

## B. The outer solution

-/

/-- The outer solution `exp (-K |z|) (K + tanh |z|)` for the perturbed flux. -/
noncomputable def harrisTearingFlux (K z : ℝ) : ℝ := harrisTearingHalf K |z|

/-- The outer solution is even. -/
lemma harrisTearingFlux_neg (K z : ℝ) : harrisTearingFlux K (-z) = harrisTearingFlux K z := by
  rw [harrisTearingFlux, harrisTearingFlux, abs_neg]

/-- The outer solution satisfies the outer equation on each side of the sheet. On the half-line
`z > 0` it has the derivative `harrisTearingHalfDeriv K`, whose derivative is
`(K² - 2 / cosh² z) y`. The half-line `z < 0` follows by symmetry. -/
lemma harrisTearingFlux_ode (K : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (harrisTearingFlux K) (harrisTearingHalfDeriv K z) z ∧
      HasDerivAt (harrisTearingHalfDeriv K)
        ((K ^ 2 - 2 / cosh z ^ 2) * harrisTearingFlux K z) z := by
  have heq : harrisTearingFlux K =ᶠ[𝓝 z] harrisTearingHalf K := by
    filter_upwards [lt_mem_nhds hz] with y hy
    rw [harrisTearingFlux, abs_of_pos hy]
  refine ⟨(hasDerivAt_harrisTearingHalf K z).congr_of_eventuallyEq heq, ?_⟩
  rw [harrisTearingFlux, abs_of_pos hz]
  exact hasDerivAt_harrisTearingHalfDeriv K z

/-- The outer solution vanishes far from the sheet. -/
lemma tendsto_harrisTearingFlux {K : ℝ} (hK : 0 < K) :
    Tendsto (harrisTearingFlux K) atTop (𝓝 0) := by
  have hexp : Tendsto (fun z => (K + 1) * exp (-K * z)) atTop (𝓝 0) := by
    have h : Tendsto (fun z : ℝ => -K * z) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hK)
    simpa using (tendsto_exp_atBot.comp h).const_mul (K + 1)
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_ge_atTop 0] with z hz
    have ht : 0 ≤ tanh z := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr hz) (cosh_pos z).le
    rw [harrisTearingFlux, abs_of_nonneg hz, harrisTearingHalf]
    positivity
  · filter_upwards [eventually_ge_atTop 0] with z hz
    have ht : tanh z ≤ 1 := by
      rw [tanh_eq_sinh_div_cosh, div_le_one (cosh_pos z)]
      exact (sinh_lt_cosh z).le
    rw [harrisTearingFlux, abs_of_nonneg hz, harrisTearingHalf, mul_comm]
    gcongr

/-!

## C. The jump of the derivative

-/

/-- The value of the outer solution at the plane of field reversal. -/
lemma harrisTearingFlux_zero (K : ℝ) : harrisTearingFlux K 0 = K := by
  simp [harrisTearingFlux, harrisTearingHalf]

/-- The derivative of the solution on the half-line at the plane of field reversal. -/
lemma harrisTearingHalfDeriv_zero (K : ℝ) : harrisTearingHalfDeriv K 0 = 1 - K ^ 2 := by
  simp [harrisTearingHalfDeriv, sq]

/-- The derivative of the outer solution at the plane of field reversal from the right. -/
lemma hasDerivWithinAt_harrisTearingFlux_right (K : ℝ) :
    HasDerivWithinAt (harrisTearingFlux K) (1 - K ^ 2) (Set.Ici 0) 0 := by
  rw [← harrisTearingHalfDeriv_zero]
  refine (hasDerivAt_harrisTearingHalf K 0).hasDerivWithinAt.congr (fun z hz => ?_) ?_
  · rw [harrisTearingFlux, abs_of_nonneg hz]
  · rw [harrisTearingFlux, abs_zero]

/-- The derivative of the outer solution at the plane of field reversal from the left. -/
lemma hasDerivWithinAt_harrisTearingFlux_left (K : ℝ) :
    HasDerivWithinAt (harrisTearingFlux K) (-(1 - K ^ 2)) (Set.Iic 0) 0 := by
  have h : HasDerivAt (fun z => harrisTearingHalf K (-z)) (-(1 - K ^ 2)) 0 := by
    have h0 : HasDerivAt (harrisTearingHalf K) (1 - K ^ 2) (-0) := by
      rw [neg_zero, ← harrisTearingHalfDeriv_zero]
      exact hasDerivAt_harrisTearingHalf K 0
    refine (h0.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv ?_
    ring
  refine h.hasDerivWithinAt.congr (fun z hz => ?_) ?_
  · rw [harrisTearingFlux, abs_of_nonpos hz]
  · rw [harrisTearingFlux, abs_zero, neg_zero]

/-- The jump of the derivative of the outer solution across the plane of field reversal, divided by
the value there, in units of the inverse half-width of the sheet. -/
noncomputable def harrisDeltaPrime (K : ℝ) : ℝ :=
  (derivWithin (harrisTearingFlux K) (Set.Ici 0) 0 -
    derivWithin (harrisTearingFlux K) (Set.Iic 0) 0) / harrisTearingFlux K 0

/-- The jump for the Harris sheet is `Δ' = 2 (1 / K - K)` in units of `1 / a`. -/
lemma harrisDeltaPrime_eq {K : ℝ} (hK : K ≠ 0) : harrisDeltaPrime K = 2 * (1 / K - K) := by
  rw [harrisDeltaPrime,
    (hasDerivWithinAt_harrisTearingFlux_right K).derivWithin (uniqueDiffWithinAt_Ici 0),
    (hasDerivWithinAt_harrisTearingFlux_left K).derivWithin (uniqueDiffWithinAt_Iic 0),
    harrisTearingFlux_zero]
  field_simp
  ring

/-- The jump is positive, as is required for a tearing instability, exactly for wavelengths longer
than `2 π a`. -/
lemma harrisDeltaPrime_pos_iff {K : ℝ} (hK : 0 < K) : 0 < harrisDeltaPrime K ↔ K < 1 := by
  rw [harrisDeltaPrime_eq hK.ne', mul_pos_iff_of_pos_left two_pos, sub_pos, lt_div_iff₀ hK]
  constructor <;> intro h <;> nlinarith

end Plasma
