/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Power laws for the confinement time

The power balance and the uncertainty for a confinement time that is a power law.

## i. Overview

The energy confinement time of a tokamak is commonly represented by a product of powers of global
quantities, such as the current, the magnetic field, the density and the heating power. The
coefficient and the exponents come from a fit to experimental data. They are parameters here, and
the fit has meaning only in the units and the domain of its calibration.

The exponents are the logarithmic derivatives of the confinement time. If each quantity is known
up to a factor `λ ≥ 1`, then the confinement time is known up to the factor `λ ^ ∑ |α i|`.

If the fit contains the heating power `P` with the exponent `-α`, then the steady balance
`W = P τ` is an implicit equation for the power that sustains the thermal energy `W`. It has a
unique solution for `α ≠ 1`. For `α = 1` the thermal energy does not depend on the power.

## ii. Key results

- `Plasma.PowerLaw` : A power law with its coefficient and exponents.
- `Plasma.PowerLaw.hasDerivAt_update` : The logarithmic derivatives.
- `Plasma.PowerLaw.eval_le` : The effect of uncertainties in the arguments.
- `Plasma.steady_power_iff`, `Plasma.steady_power_iff_of_eq_one` : The implicit power balance.

## iii. Table of contents

- A. Power laws
- B. Sensitivity
- C. The steady power balance

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, on empirical scaling relations.
  [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

/-!

## A. Power laws

-/

/-- A power law in quantities that are labelled by `ι`. -/
structure PowerLaw (ι : Type) where
  /-- The coefficient, which depends on the units. -/
  coeff : ℝ
  /-- The coefficient is positive. -/
  coeff_pos : 0 < coeff
  /-- The exponents. -/
  exponent : ι → ℝ

namespace PowerLaw

variable {ι : Type} [Fintype ι] (L : PowerLaw ι)

/-- The value `C ∏ i, x i ^ α i` of the power law. -/
noncomputable def eval (x : ι → ℝ) : ℝ := L.coeff * ∏ i, x i ^ L.exponent i

/-- The value of a power law is positive for positive arguments. -/
lemma eval_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < L.eval x :=
  mul_pos L.coeff_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _)

/-!

## B. Sensitivity

-/

/-- The exponent of a quantity is the logarithmic derivative of the power law. The derivative with
respect to `x i` is `α i / x i` times the value. -/
lemma hasDerivAt_update [DecidableEq ι] {x : ι → ℝ} (i : ι) (hx : x i ≠ 0) :
    HasDerivAt (fun y => L.eval (Function.update x i y)) (L.exponent i / x i * L.eval x)
      (x i) := by
  have hsplit (y : ℝ) : L.eval (Function.update x i y) =
      L.coeff * (∏ j ∈ Finset.univ.erase i, x j ^ L.exponent j) * y ^ L.exponent i := by
    rw [eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    rw [Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  have h := (Real.hasDerivAt_rpow_const (p := L.exponent i) (Or.inl hx)).const_mul
    (L.coeff * (∏ j ∈ Finset.univ.erase i, x j ^ L.exponent j))
  have h1 := hsplit (x i)
  rw [Function.update_eq_self] at h1
  simp only [hsplit]
  refine h.congr_deriv ?_
  rw [h1, Real.rpow_sub_one hx]
  ring

/-- If the arguments of a power law agree up to a factor `r ≥ 1`, then the values agree up to the
factor `r ^ ∑ |α i|`. -/
lemma eval_le {x y : ι → ℝ} {r : ℝ} (hr : 1 ≤ r) (hx : ∀ i, 0 < x i)
    (hxy : ∀ i, x i / r ≤ y i ∧ y i ≤ r * x i) :
    L.eval y ≤ r ^ (∑ i, |L.exponent i|) * L.eval x := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hy (i) : 0 < y i := (div_pos (hx i) hr0).trans_le (hxy i).1
  have h (i : ι) : y i ^ L.exponent i ≤ r ^ |L.exponent i| * x i ^ L.exponent i := by
    rcases le_total 0 (L.exponent i) with hα | hα
    · rw [abs_of_nonneg hα, ← Real.mul_rpow hr0.le (hx i).le]
      exact Real.rpow_le_rpow (hy i).le (hxy i).2 hα
    · rw [abs_of_nonpos hα, Real.rpow_neg hr0.le, ← div_eq_inv_mul,
        ← Real.div_rpow (hx i).le hr0.le]
      exact Real.rpow_le_rpow_of_nonpos (div_pos (hx i) hr0) (hxy i).1 hα
  have h1 : ∏ i, y i ^ L.exponent i ≤
      r ^ (∑ i, |L.exponent i|) * ∏ i, x i ^ L.exponent i := by
    rw [Real.rpow_sum_of_pos hr0, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (hy i) _).le) fun i _ => h i
  calc L.eval y ≤ L.coeff * (r ^ (∑ i, |L.exponent i|) * ∏ i, x i ^ L.exponent i) :=
        mul_le_mul_of_nonneg_left h1 L.coeff_pos.le
    _ = _ := by
        rw [eval]
        ring

end PowerLaw

/-!

## C. The steady power balance

-/

/-- In a steady state the heating power `P` equals the thermal energy `W` divided by the confinement
time. If the confinement time is `A P ^ (-α)` with `α ≠ 1`, then the thermal energy determines
the power. For `α < 1` the thermal energy increases with the power, for `α > 1` it decreases. -/
lemma steady_power_iff {W P A α : ℝ} (hW : 0 < W) (hP : 0 < P) (hA : 0 < A) (hα : α ≠ 1) :
    W = P * (A * P ^ (-α)) ↔ P = (W / A) ^ (1 / (1 - α)) := by
  have hα' : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h1 : P * (A * P ^ (-α)) = A * P ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_one]
    ring
  rw [h1, one_div, Real.eq_rpow_inv hP.le (by positivity) hα', eq_div_iff hA.ne', mul_comm A,
    eq_comm]

/-- If the confinement time is inversely proportional to the heating power, then the thermal energy
is the same at each power. Either each power is in balance with the thermal energy or none. -/
lemma steady_power_iff_of_eq_one {W P A : ℝ} (hP : 0 < P) :
    W = P * (A * P ^ (-1 : ℝ)) ↔ W = A := by
  rw [Real.rpow_neg_one, mul_left_comm, mul_inv_cancel₀ hP.ne', mul_one]

end Plasma
