/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The ballooning equation of the `s`–`α` model

Short-wavelength pressure-driven modes along a field line of a tokamak.

## i. Overview

In the `s`–`α` model of a tokamak with circular flux surfaces at large aspect ratio a ballooning
mode at high mode number has the amplitude `X(θ)` along a field line. The coordinate `θ` is the
poloidal angle, extended to the whole line. The parameter `s` is the magnetic shear and `α` is the
normalized pressure gradient. With `Λ = s θ - α sin θ` the equation of marginal stability is

`((1 + Λ²) X')' + α (cos θ + Λ sin θ) X = 0`

and the potential energy of a trial function with compact support is, up to a positive factor,

`∫ ((1 + Λ²) X'² - α (cos θ + Λ sin θ) X²) dθ`.

Without a pressure gradient the energy of every nonzero trial function is positive. The trial
function `1 + cos θ` on `[-π, π]`, continued by zero, has the energy
`π / 6 (12 α² - 26 α s - 12 α + (2 π² - 3) s² + 6)`. It is negative at `s = α = 1`, which therefore
is an unstable point of the model. The equation itself is taken from the literature.

## ii. Key results

- `Plasma.ballooningEnergy` : The potential energy of a trial function.
- `Plasma.ballooningEnergy_pos_of_no_pressure` : Stability without a pressure gradient.
- `Plasma.ballooningEnergy_trial` : The energy of an explicit trial function.
- `Plasma.ballooning_unstable_point` : An unstable point.

## iii. Table of contents

- A. The potential energy
- B. Stability without a pressure gradient
- C. An unstable point

## iv. References

* J. W. Connor, R. J. Hastie and J. B. Taylor, Shear, periodicity, and plasma ballooning modes.
  [ref: connor_hastie_taylor_1978]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Real MeasureTheory intervalIntegral

/-!

## A. The potential energy

-/

/-- The function `Λ = s θ - α sin θ`, the ratio of the radial and the poloidal wave number. -/
noncomputable def ballooningShear (s α θ : ℝ) : ℝ := s * θ - α * sin θ

/-- The potential energy of the trial function `X` with the derivative `X'` on the interval from `a`
to `b`, up to a positive factor. -/
noncomputable def ballooningEnergy (s α a b : ℝ) (X X' : ℝ → ℝ) : ℝ :=
  ∫ θ in a..b, ((1 + ballooningShear s α θ ^ 2) * X' θ ^ 2 -
    α * (cos θ + ballooningShear s α θ * sin θ) * X θ ^ 2)

/-- A solution of the ballooning equation that vanishes at the ends of the interval has no
potential energy. -/
lemma ballooningEnergy_eq_zero_of_solution {s α a b : ℝ} {X X' : ℝ → ℝ}
    (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX' : Continuous X')
    (hode : ∀ θ, HasDerivAt (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ)
      (-(α * (cos θ + ballooningShear s α θ * sin θ) * X θ)) θ) (ha : X a = 0) (hb : X b = 0) :
    ballooningEnergy s α a b X X' = 0 := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun θ => (hX θ).continuousAt
  have hd (θ : ℝ) : HasDerivAt (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ * X θ)
      ((1 + ballooningShear s α θ ^ 2) * X' θ ^ 2 -
        α * (cos θ + ballooningShear s α θ * sin θ) * X θ ^ 2) θ := by
    refine ((hode θ).fun_mul (hX θ)).congr_deriv ?_
    ring
  have hc : Continuous fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ ^ 2 -
      α * (cos θ + ballooningShear s α θ * sin θ) * X θ ^ 2 := by
    unfold ballooningShear
    fun_prop
  rw [ballooningEnergy, integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable a b),
    ha, hb, mul_zero, mul_zero, sub_zero]

/-!

## B. Stability without a pressure gradient

-/

/-- Without a pressure gradient the potential energy of a trial function that vanishes at the ends
of the interval is positive, unless the function is zero. -/
lemma ballooningEnergy_pos_of_no_pressure (s : ℝ) {a b : ℝ} (hab : a < b) {X X' : ℝ → ℝ}
    (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX' : Continuous X') (ha : X a = 0)
    (hne : ∃ θ ∈ Set.Icc a b, X θ ≠ 0) : 0 < ballooningEnergy s 0 a b X X' := by
  have hc : Continuous fun θ => (1 + ballooningShear s 0 θ ^ 2) * X' θ ^ 2 := by
    unfold ballooningShear
    fun_prop
  simp only [ballooningEnergy, zero_mul, sub_zero]
  obtain ⟨c, hc1, hc2⟩ : ∃ c ∈ Set.Icc a b, X' c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨θ, hθ, hθ0⟩ := hne
    refine hθ0 ?_
    rw [← ha]
    refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x _ => (hX x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hθ
      (Set.left_mem_Icc.mpr hab.le)
    rw [((hX x).hasDerivWithinAt (s := Set.Icc a b)).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc hab x hx), hcon x hx]
    ext
    simp
  exact integral_pos hab hc.continuousOn (fun θ _ => by positivity) ⟨c, hc1, by positivity⟩

/-!

## C. An unstable point

-/

/-- The potential energy of the trial function `1 + cos θ` on `[-π, π]`. Together with its first
derivative the function vanishes at the ends of the interval. -/
lemma ballooningEnergy_trial (s α : ℝ) :
    ballooningEnergy s α (-π) π (fun θ => 1 + cos θ) (fun θ => -sin θ) =
      π / 6 * (12 * α ^ 2 - 26 * α * s - 12 * α + (2 * π ^ 2 - 3) * s ^ 2 + 6) := by
  set P : ℝ → ℝ := fun θ =>
    (-(2 * α ^ 2 / 3) + α * s / 9 - α / 3) * (cos θ ^ 2 * sin θ) +
      (-α ^ 2 - α * s / 2 - α + s ^ 2 / 4 - 1 / 2) * (cos θ * sin θ) -
      s ^ 2 / 2 * (cos θ * sin θ * θ ^ 2) + (2 * α ^ 2 / 3 - 25 * α * s / 9 - 5 * α / 3) * sin θ +
      s ^ 2 / 6 * θ ^ 3 - α * s / 3 * (θ * cos θ ^ 3) + (α * s - s ^ 2 / 2) * (θ * cos θ ^ 2) +
      3 * α * s * (θ * cos θ) + (α ^ 2 - α * s / 2 - α + s ^ 2 / 4 + 1 / 2) * θ with hP
  have hd (θ : ℝ) : HasDerivAt P ((1 + ballooningShear s α θ ^ 2) * (-sin θ) ^ 2 -
      α * (cos θ + ballooningShear s α θ * sin θ) * (1 + cos θ) ^ 2) θ := by
    have hs := hasDerivAt_sin θ
    have hc := hasDerivAt_cos θ
    have hi := hasDerivAt_id' θ
    refine (((((((((((hc.fun_pow 2).fun_mul hs).const_mul _).fun_add
      ((hc.fun_mul hs).const_mul _)).fun_sub
      (((hc.fun_mul hs).fun_mul (hi.fun_pow 2)).const_mul _)).fun_add (hs.const_mul _)).fun_add
      ((hi.fun_pow 3).const_mul _)).fun_sub ((hi.fun_mul (hc.fun_pow 3)).const_mul _)).fun_add
      ((hi.fun_mul (hc.fun_pow 2)).const_mul _)).fun_add ((hi.fun_mul hc).const_mul _)).fun_add
      (hi.const_mul _)).congr_deriv ?_
    simp only [ballooningShear, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (-(2 * cos θ * α ^ 2 / 3) - 2 * cos θ * α * s / 9 + 2 * cos θ * α / 3 -
      sin θ ^ 2 * α ^ 2 + 2 * sin θ * α * s * θ - α ^ 2 + α * s / 2 + α - s ^ 2 * θ ^ 2 / 2 -
      s ^ 2 / 4 - 1 / 2) * sin_sq_add_cos_sq θ
  have hcont : Continuous fun θ => (1 + ballooningShear s α θ ^ 2) * (-sin θ) ^ 2 -
      α * (cos θ + ballooningShear s α θ * sin θ) * (1 + cos θ) ^ 2 := by
    unfold ballooningShear
    fun_prop
  rw [ballooningEnergy, integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hcont.intervalIntegrable _ _)]
  simp only [hP, sin_neg, cos_neg, sin_pi, cos_pi]
  ring

/-- The point `s = α = 1` is unstable. The energy of the trial function is
`π (2 π² - 23) / 6 < 0`. -/
lemma ballooning_unstable_point :
    ballooningEnergy 1 1 (-π) π (fun θ => 1 + cos θ) (fun θ => -sin θ) < 0 := by
  rw [ballooningEnergy_trial]
  have h1 := pi_lt_d2
  have h2 := pi_pos
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  nlinarith

end Plasma
