/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!

# The equation `(∂_ζ + ι ∂_θ) f = g` on the torus for rational `ι`

A periodic solution exists if the mean over every closed line is zero.

## i. Overview

For `ι = p / q` the lines `θ - ι ζ = const` on the torus are closed, with the length `2 π q` in the
angle `ζ`. The equation `(∂_ζ + ι ∂_θ) f = g` has a periodic solution if and only if the integral
of `g` over every closed line is zero. This is the condition of Newcomb. The solution

`f(θ, ζ) = (2 π q)⁻¹ ∫ s g(θ + ι s, ζ + s) ds`, `0 ≤ s ≤ 2 π q`,

has the same differentiability class as `g`.

## ii. Key results

- `closedLineSolution` : The solution.
- `hasDerivAt_closedLineSolution` : It satisfies the equation.
- `exists_transport_rational_iff` : Newcomb's condition.

## iii. Table of contents

- A. Solvability

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory
open scoped Real

/-!

## A. Solvability

-/

/-- The function `(2 π q)⁻¹ ∫ s g(θ + p / q s, ζ + s) ds` with the integral over a closed line. -/
noncomputable def closedLineSolution (p : ℤ) (q : ℕ) (g : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (2 * π * q)⁻¹ * ∫ s in (0 : ℝ)..2 * π * q, s * g (θ + p / q * s) (ζ + s)

section

variable {p : ℤ} {q : ℕ} {g : ℝ → ℝ → ℝ}

/-- The values of a periodic function on a line `θ - p / q ζ = const` are periodic. -/
private lemma periodic_line (hq : 0 < q) {f : ℝ → ℝ → ℝ}
    (hθ : ∀ θ ζ, f (θ + 2 * π) ζ = f θ ζ) (hζ : ∀ θ ζ, f θ (ζ + 2 * π) = f θ ζ) (θ ζ : ℝ) :
    Function.Periodic (fun s => f (θ + p / q * s) (ζ + s)) (2 * π * q) := by
  intro s
  have h1 := (show Function.Periodic (fun θ => f θ (ζ + s + q * (2 * π))) (2 * π) from
    fun θ => hθ θ _).int_mul p (θ + p / q * s)
  have h2 := (show Function.Periodic (f (θ + p / q * s)) (2 * π) from hζ _).nat_mul q (ζ + s)
  have e1 : θ + p / q * (s + 2 * π * q) = θ + p / q * s + p * (2 * π) := by
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have e2 : ζ + (s + 2 * π * q) = ζ + s + q * (2 * π) := by ring
  change f (θ + p / q * (s + 2 * π * q)) (ζ + (s + 2 * π * q)) = _
  rw [e1, e2]
  exact h1.trans h2

/-- If the integral of `g` over every closed line is zero then the function `closedLineSolution`
satisfies `(∂_ζ + p / q ∂_θ) f = g`. -/
lemma hasDerivAt_closedLineSolution (hq : 0 < q) (hg : Continuous (Function.uncurry g))
    (hθ : ∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) (hζ : ∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) {θ ζ : ℝ}
    (h0 : ∫ s in (0 : ℝ)..2 * π * q, g (θ + p / q * s) (ζ + s) = 0) :
    HasDerivAt (fun t => closedLineSolution p q g (θ + p / q * t) (ζ + t)) (g θ ζ) 0 := by
  set G : ℝ → ℝ := fun s => g (θ + p / q * s) (ζ + s) with hGdef
  have hG : Continuous G :=
    hg.comp (by fun_prop : Continuous fun s : ℝ => (θ + p / q * s, ζ + s))
  have hper : Function.Periodic G (2 * π * q) := periodic_line hq hθ hζ θ ζ
  have hT : (0 : ℝ) < 2 * π * q := by positivity
  have hmean (t : ℝ) : ∫ s in t..t + 2 * π * q, G s = 0 := by
    rw [hper.intervalIntegral_add_eq t 0, zero_add]
    exact h0
  have hM : Continuous fun s => s * G s := continuous_id.mul hG
  have hform (t : ℝ) : closedLineSolution p q g (θ + p / q * t) (ζ + t) =
      (2 * π * q)⁻¹ * ((∫ s in (0 : ℝ)..t + 2 * π * q, s * G s) - ∫ s in (0 : ℝ)..t, s * G s) := by
    have e1 : (fun s => s * g (θ + p / q * t + p / q * s) (ζ + t + s)) =
        fun s => (s + t) * G (s + t) - t * G (s + t) := by
      funext s
      simp only [hGdef]
      rw [← sub_mul, add_sub_cancel_right]
      congr 2 <;> ring
    have e2 : Continuous fun s => (s + t) * G (s + t) := by fun_prop
    have e3 : Continuous fun s => t * G (s + t) := by fun_prop
    rw [closedLineSolution, e1, intervalIntegral.integral_sub (e2.intervalIntegrable _ _)
      (e3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun s => G s),
      intervalIntegral.integral_comp_add_right (fun s => s * G s), zero_add,
      add_comm (2 * π * q) t, hmean, mul_zero, sub_zero,
      intervalIntegral.integral_interval_sub_left (hM.intervalIntegrable _ _)
        (hM.intervalIntegrable _ _)]
  have h1 := (hM.integral_hasStrictDerivAt 0 (0 + 2 * π * q)).hasDerivAt.comp_add_const
    (0 : ℝ) (2 * π * q)
  have h2 := (hM.integral_hasStrictDerivAt 0 0).hasDerivAt
  simp only [hform]
  refine ((h1.fun_sub h2).const_mul _).congr_deriv ?_
  have h3 := hper 0
  rw [h3, zero_mul, sub_zero, zero_add, inv_mul_cancel_left₀ hT.ne']
  simp [hGdef]

/-- **Newcomb's condition.** For a periodic function `g` of class `C^n` the equation
`(∂_ζ + p / q ∂_θ) f = g` has a periodic solution of class `C^n` if and only if the integral of `g`
over every closed line is zero. -/
lemma exists_transport_rational_iff (hq : 0 < q) {n : ℕ∞}
    (hg : ContDiff ℝ n (Function.uncurry g)) (hθ : ∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ)
    (hζ : ∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) :
    (∃ f : ℝ → ℝ → ℝ, (∀ θ ζ, f (θ + 2 * π) ζ = f θ ζ) ∧ (∀ θ ζ, f θ (ζ + 2 * π) = f θ ζ) ∧
      ContDiff ℝ n (Function.uncurry f) ∧
      ∀ θ ζ, HasDerivAt (fun t => f (θ + p / q * t) (ζ + t)) (g θ ζ) 0) ↔
      ∀ θ ζ, ∫ s in (0 : ℝ)..2 * π * q, g (θ + p / q * s) (ζ + s) = 0 := by
  constructor
  · rintro ⟨f, hfθ, hfζ, -, hfg⟩ θ ζ
    have hd (t : ℝ) : HasDerivAt (fun t => f (θ + p / q * t) (ζ + t))
        (g (θ + p / q * t) (ζ + t)) t := by
      have h1 : HasDerivAt (fun s => f (θ + p / q * t + p / q * s) (ζ + t + s))
          (g (θ + p / q * t) (ζ + t)) (t - t) := by
        rw [sub_self]
        exact hfg _ _
      refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
      change f (θ + p / q * s) (ζ + s) = f (θ + p / q * t + p / q * (s - t)) (ζ + t + (s - t))
      congr 1 <;> ring
    have hc : Continuous fun s => g (θ + p / q * s) (ζ + s) :=
      hg.continuous.comp (by fun_prop : Continuous fun s : ℝ => (θ + p / q * s, ζ + s))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _), sub_eq_zero]
    have h2 := periodic_line (p := p) hq hfθ hfζ θ ζ 0
    simpa using h2
  · intro h0
    refine ⟨closedLineSolution p q g, fun θ ζ => ?_, fun θ ζ => ?_, ?_, fun θ ζ =>
      hasDerivAt_closedLineSolution hq hg.continuous hθ hζ (h0 θ ζ)⟩
    · simp only [closedLineSolution, add_right_comm θ (2 * π), hθ]
    · simp only [closedLineSolution, add_right_comm ζ (2 * π), hζ]
    · have h1 : ContDiff ℝ n fun x : (ℝ × ℝ) × ℝ =>
          x.2 * g (x.1.1 + p / q * x.2) (x.1.2 + x.2) :=
        contDiff_snd.mul (hg.comp
          (by fun_prop : ContDiff ℝ n fun x : (ℝ × ℝ) × ℝ => (x.1.1 + p / q * x.2, x.1.2 + x.2)))
      exact contDiff_const.mul (ContDiff.parametric_intervalIntegral h1)

end
