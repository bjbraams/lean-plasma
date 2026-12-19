/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Erf.Series
/-!

# The maximum of the drag by a Maxwellian background

The largest electric force that the drag of a Maxwellian background can balance.

## i. Overview

The friction force on a charged particle that moves with speed `v` through a background of particles
with a Maxwellian distribution is proportional to the Chandrasekhar function
`G(x) = (erf x - x erf' x) / (2 x²)`, where `x` is the ratio of `v` to the thermal speed of the
background. The function increases with `x` up to its maximum and then decreases. An electric force
that exceeds the maximum of the friction accelerates particles of any speed. The corresponding
electric field is the Dreicer field.

The maximum is at a point `x₀` between `0.967` and `0.968`, and its value lies between `0.213` and
`0.215`. The proof is independent of numerical integration. The sign of the derivative follows from
the series `exp(x²) erf x = (2 / √π) ∑ 2ⁿ x^(2n+1) / (2n+1)‼` with a bound of the remainder.

The factor in front of the function contains the density, the charge and the thermal speed of the
background. For the drag on electrons by electrons it refers to the electron distribution. A
conventional Dreicer field that includes the friction with ions, or that refers to another
definition of the thermal speed, differs by a numerical factor.

## ii. Key results

- `Plasma.chandrasekhar` : The Chandrasekhar function.
- `Plasma.hasDerivAt_chandrasekhar` : Its derivative.
- `Plasma.exists_chandrasekhar_maximum` : The position and the value of the maximum.
- `Plasma.exists_dreicer_threshold` : A force that exceeds the drag at all speeds.

## iii. Table of contents

- A. The Chandrasekhar function
- B. The sign of the derivative
- C. The maximum

## iv. References

* H. Dreicer, Electron and ion runaway in a fully ionized gas. I. [ref: dreicer_1959]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open TauCeti.Real Filter Topology

/-!

## A. The Chandrasekhar function

-/

/-- The Chandrasekhar function `(erf x - x erf' x) / (2 x²)`. -/
noncomputable def chandrasekhar (x : ℝ) : ℝ :=
  (erf x - x * (2 / √Real.pi * Real.exp (-x ^ 2))) / (2 * x ^ 2)

/-- The numerator of the Chandrasekhar function has the derivative `2 x² erf' x`. -/
lemma hasDerivAt_erf_sub (x : ℝ) :
    HasDerivAt (fun x => erf x - x * (2 / √Real.pi * Real.exp (-x ^ 2)))
      (2 * x ^ 2 * (2 / √Real.pi * Real.exp (-x ^ 2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    simpa using ((hasDerivAt_pow 2 x).neg).exp
  refine ((hasDerivAt_erf x).sub ((hasDerivAt_id x).mul (h1.const_mul _))).congr_deriv ?_
  simp only [id]
  ring

/-- The function `x³ erf' x - (erf x - x erf' x)`, whose sign is that of the derivative of the
Chandrasekhar function at `x > 0`. -/
noncomputable def chandrasekharSlope (x : ℝ) : ℝ :=
  x ^ 3 * (2 / √Real.pi * Real.exp (-x ^ 2)) -
    (erf x - x * (2 / √Real.pi * Real.exp (-x ^ 2)))

/-- The derivative of the Chandrasekhar function. -/
lemma hasDerivAt_chandrasekhar {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt chandrasekhar (chandrasekharSlope x / x ^ 3) x := by
  refine ((hasDerivAt_erf_sub x).div ((hasDerivAt_pow 2 x).const_mul 2)
    (by positivity)).congr_deriv ?_
  rw [chandrasekharSlope]
  field_simp
  push_cast
  ring

/-!

## B. The sign of the derivative

-/

/-- The derivative of `chandrasekharSlope`. -/
private lemma hasDerivAt_slope (x : ℝ) : HasDerivAt chandrasekharSlope
    (x ^ 2 * (1 - 2 * x ^ 2) * (2 / √Real.pi * Real.exp (-x ^ 2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    simpa using ((hasDerivAt_pow 2 x).neg).exp
  refine (((hasDerivAt_pow 3 x).mul (h1.const_mul _)).sub (hasDerivAt_erf_sub x)).congr_deriv ?_
  push_cast
  ring

/-- The terms of the series of `exp(x²) erf x`, without the factor `2 / √π`. -/
private noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  2 ^ n * x ^ (2 * n + 1) / (2 * n + 1).doubleFactorial

/-- The ratio of successive terms of the series. -/
private lemma term_succ (x : ℝ) (n : ℕ) : term x (n + 1) =
    term x n * (2 * x ^ 2 / (2 * n + 3)) := by
  have h : (2 * (n + 1) + 1).doubleFactorial = (2 * n + 3) * (2 * n + 1).doubleFactorial := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.doubleFactorial_add_two]
  have h1 : ((2 * n + 1).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [term, term, h]
  push_cast
  field_simp
  ring

/-- The first term of the series. -/
private lemma term_zero (x : ℝ) : term x 0 = x := by simp [term]

/-- The sign of `chandrasekharSlope` is that of `x + x³` minus the sum of the series. -/
private lemma slope_eq (x : ℝ) : chandrasekharSlope x =
    2 / √Real.pi * Real.exp (-x ^ 2) * (x + x ^ 3 - ∑' n, term x n) := by
  rw [chandrasekharSlope, erf_eq_mul_exp_neg_sq_mul_tsum x]
  simp only [term]
  ring

/-- The series converges. -/
private lemma summable_term (x : ℝ) : Summable (term x) := by
  have h := (hasSum_exp_sq_mul_erf x).summable
  exact (summable_mul_left_iff (by positivity)).mp h

/-- The terms are not negative at `x ≥ 0`. -/
private lemma term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ term x n := by
  rw [term]
  positivity

/-- The function `chandrasekharSlope` is positive at `0.967`. -/
private lemma slope_pos_at : 0 < chandrasekharSlope 0.967 := by
  rw [slope_eq]
  refine mul_pos (by positivity) ?_
  set x : ℝ := 0.967 with hx
  have hx0 : 0 ≤ x := by norm_num [hx]
  have hgeo (k : ℕ) : term x (k + 8) ≤ term x 8 * (1 / 8) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hx2 : x ^ 2 ≤ 0.936 := by norm_num [hx]
      have hr : 2 * x ^ 2 / (2 * ((k + 8 : ℕ) : ℝ) + 3) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        linarith
      rw [show k + 1 + 8 = (k + 8) + 1 by ring, term_succ, pow_succ (1 / 8 : ℝ) k]
      calc term x (k + 8) * (2 * x ^ 2 / (2 * ((k + 8 : ℕ) : ℝ) + 3))
          ≤ term x 8 * (1 / 8) ^ k * (1 / 8) :=
            mul_le_mul ih hr (by positivity) (mul_nonneg (term_nonneg hx0 8) (by positivity))
        _ = _ := by ring
  have htail : ∑' k, term x (k + 8) ≤ term x 8 * (8 / 7) := by
    have hs : Summable fun k : ℕ => term x 8 * (1 / 8 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine ((summable_term x).comp_injective
      (add_left_injective 8)).tsum_le_tsum hgeo hs |>.trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← (summable_term x).sum_add_tsum_nat_add 8]
  refine sub_pos.mpr (lt_of_le_of_lt (add_le_add_right htail _) ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, term_succ, term_zero, hx]
  norm_num

/-- The function `chandrasekharSlope` is negative at `0.968`. -/
private lemma slope_neg_at : chandrasekharSlope 0.968 < 0 := by
  rw [slope_eq]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have h := (summable_term 0.968).sum_le_tsum (Finset.range 9)
    fun n _ => term_nonneg (by norm_num) n
  refine sub_neg.mpr (lt_of_lt_of_le ?_ h)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, term_succ, term_zero]
  norm_num

/-- The function `chandrasekharSlope` is strictly increasing between `0` and `√(1 / 2)`. -/
private lemma slope_strictMonoOn : StrictMonoOn chandrasekharSlope (Set.Icc 0 √(1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_slope x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_slope x).deriv]
  have h1 := hx.1
  have h2 : 0 < 1 - 2 * x ^ 2 := by
    have := (Real.lt_sqrt h1.le).mp hx.2
    linarith
  positivity

/-- The function `chandrasekharSlope` is strictly decreasing beyond `√(1 / 2)`. -/
private lemma slope_strictAntiOn : StrictAntiOn chandrasekharSlope (Set.Ici √(1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x _ => (hasDerivAt_slope x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have h1 : 0 < x := (Real.sqrt_nonneg _).trans_lt hx
  rw [(hasDerivAt_slope x).deriv]
  have h2 : 1 - 2 * x ^ 2 < 0 := by
    have := (Real.sqrt_lt' h1).mp hx
    linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h2) (by positivity)

/-- The number `√(1 / 2)` is less than `0.967`. -/
private lemma sqrt_half_lt : √(1 / 2 : ℝ) < 0.967 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-!

## C. The maximum

-/

/-- A lower bound for `x exp(-x²) / √π` near the maximum of the Chandrasekhar function. -/
private lemma lt_mul_exp_neg_sq_div_sqrt_pi {x₀ : ℝ} (h1 : 0.967 < x₀) (h2 : x₀ < 0.968) :
    0.213 < x₀ * Real.exp (-x₀ ^ 2) / √Real.pi := by
  rw [lt_div_iff₀ (by positivity)]
  have hpi : √Real.pi < 1.7725 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hexp : 1.0629 < Real.exp (-x₀ ^ 2) * Real.exp 1 := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (-x₀ ^ 2 + 1)
    nlinarith
  have he := Real.exp_one_lt_d9
  have hp : 0.391 < Real.exp (-x₀ ^ 2) := by
    by_contra! h
    nlinarith [Real.exp_pos 1]
  nlinarith

/-- An upper bound for `x exp(-x²) / √π` near the maximum of the Chandrasekhar function. -/
private lemma mul_exp_neg_sq_div_sqrt_pi_lt {x₀ : ℝ} (h1 : 0.967 < x₀) (h2 : x₀ < 0.968) :
    x₀ * Real.exp (-x₀ ^ 2) / √Real.pi < 0.215 := by
  rw [div_lt_iff₀ (by positivity)]
  have hpi : 1.7724 < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4]
  have hexp : Real.exp 1 < Real.exp (x₀ ^ 2) * 1.0695 := by
    have h3 : Real.exp 1 = Real.exp (x₀ ^ 2) * Real.exp (1 - x₀ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := Real.add_one_le_exp (-(1 - x₀ ^ 2))
    have h5 : Real.exp (1 - x₀ ^ 2) * Real.exp (-(1 - x₀ ^ 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h3]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    have h6 : 0.93508 < Real.exp (-(1 - x₀ ^ 2)) := by nlinarith
    nlinarith [Real.exp_pos (1 - x₀ ^ 2)]
  have he := Real.exp_one_gt_d9
  have h7 : Real.exp (-x₀ ^ 2) * Real.exp (x₀ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp : Real.exp (-x₀ ^ 2) < 0.3935 := by
    have h8 : 2.5416 < Real.exp (x₀ ^ 2) := by linarith
    nlinarith [Real.exp_pos (-x₀ ^ 2)]
  nlinarith [Real.exp_pos (-x₀ ^ 2)]

/-- The Chandrasekhar function is strictly increasing on the interval from `0` to a number `x₀`
between `0.967` and `0.968`, and strictly decreasing beyond `x₀`. Its value at `x₀` is
`x₀ exp(-x₀²) / √π`, which lies between `0.213` and `0.215`. -/
lemma exists_chandrasekhar_maximum : ∃ x₀ : ℝ, 0.967 < x₀ ∧ x₀ < 0.968 ∧
    StrictMonoOn chandrasekhar (Set.Ioc 0 x₀) ∧ StrictAntiOn chandrasekhar (Set.Ici x₀) ∧
      chandrasekhar x₀ = x₀ * Real.exp (-x₀ ^ 2) / √Real.pi ∧
        0.213 < chandrasekhar x₀ ∧ chandrasekhar x₀ < 0.215 := by
  have hcont : Continuous chandrasekharSlope :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_slope x).continuousAt
  obtain ⟨x₀, ⟨h1, h2⟩, h0⟩ := intermediate_value_Ioo' (by norm_num : (0.967 : ℝ) ≤ 0.968)
    hcont.continuousOn ⟨slope_neg_at, slope_pos_at⟩
  have hr := sqrt_half_lt
  have hx0 : 0 < x₀ := by linarith
  have hzero : chandrasekharSlope 0 = 0 := by simp [chandrasekharSlope, erf_zero]
  have hpos {x : ℝ} (hx : 0 < x) (hxx : x < x₀) : 0 < chandrasekharSlope x := by
    rcases le_total x √(1 / 2) with h | h
    · rw [← hzero]
      exact slope_strictMonoOn ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨hx.le, h⟩ hx
    · rw [← h0]
      exact slope_strictAntiOn h (hr.le.trans h1.le) hxx
  have hneg {x : ℝ} (hx : x₀ < x) : chandrasekharSlope x < 0 := by
    rw [← h0]
    exact slope_strictAntiOn (hr.le.trans h1.le) (hr.le.trans (h1.le.trans hx.le)) hx
  have hval : chandrasekhar x₀ = x₀ * Real.exp (-x₀ ^ 2) / √Real.pi := by
    rw [chandrasekhar, div_eq_iff (by positivity)]
    rw [chandrasekharSlope, sub_eq_zero] at h0
    rw [← h0]
    ring
  refine ⟨x₀, h1, h2, ?_, ?_, hval, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun x hx =>
      (hasDerivAt_chandrasekhar hx.1.ne').continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_chandrasekhar hx.1.ne').deriv]
    exact div_pos (hpos hx.1 hx.2) (pow_pos hx.1 3)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x hx =>
      (hasDerivAt_chandrasekhar (hx0.trans_le hx).ne').continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx0.trans hx
    rw [(hasDerivAt_chandrasekhar hx'.ne').deriv]
    exact div_neg_of_neg_of_pos (hneg hx) (pow_pos hx' 3)
  · rw [hval]
    exact lt_mul_exp_neg_sq_div_sqrt_pi h1 h2
  · rw [hval]
    exact mul_exp_neg_sq_div_sqrt_pi_lt h1 h2

/-- The drag `C G(v / v_T)` with `C > 0` has the greatest value `C g`, where `g` lies between
`0.213` and `0.215`. A constant force `F` exceeds the drag at all speeds if and only if it exceeds
`C g`. -/
lemma exists_dreicer_threshold : ∃ g : ℝ, 0.213 < g ∧ g < 0.215 ∧
    (∀ x, 0 < x → chandrasekhar x ≤ g) ∧
      ∀ C F : ℝ, 0 < C → ((∀ x, 0 < x → C * chandrasekhar x < F) ↔ C * g < F) := by
  obtain ⟨x₀, h1, -, hmono, hanti, -, hlo, hhi⟩ := exists_chandrasekhar_maximum
  have hx0 : 0 < x₀ := by linarith
  have hle (x : ℝ) (hx : 0 < x) : chandrasekhar x ≤ chandrasekhar x₀ := by
    rcases le_total x x₀ with h | h
    · exact hmono.monotoneOn ⟨hx, h⟩ ⟨hx0, le_rfl⟩ h
    · exact hanti.antitoneOn (Set.mem_Ici.mpr le_rfl) h h
  refine ⟨chandrasekhar x₀, hlo, hhi, hle, fun C F hC => ⟨fun h => h x₀ hx0, fun h x hx => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (hle x hx) hC.le).trans_lt h

end Plasma
