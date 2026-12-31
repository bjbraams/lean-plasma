/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Magnetohydrodynamics.Ballooning
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# A stable region of the `s`–`α` model

A bound on the pressure gradient below which ballooning modes are stable.

## i. Overview

The potential energy of a ballooning mode `X(θ)` in the `s`–`α` model is, with
`Λ = s θ - α sin θ`,

`∫ ((1 + Λ²) X'² - α (cos θ + Λ sin θ) X²) dθ`.

The function `Λ sin θ` grows along the field line, but it changes sign. An integration by parts
removes this growth. For every constant `c` the energy is equal to

`∫ (X'² + (Λ X')² + 2 (c - α cos θ) (Λ X') X + (c Λ' - α cos θ (1 + Λ')) X²) dθ`,

since the difference is the integral of the derivative of `(c - α cos θ) Λ X²`. For
`c = (s + α) / 2` the quadratic form in `Λ X'` and `X` is nonnegative at all angles if

`(s - α)² ≥ 4 α`, and `0 ≤ α ≤ 1` or `0 ≤ α ≤ s`.

The energy of every trial function is then at least `∫ X'² dθ`, and the model is stable. The radial
wave number is zero here, `θ₀ = 0`, so that modes with `θ₀ ≠ 0` are not covered. For
positive shear this is the region `s ≥ α + 2 √α`. In particular every value `s ≠ 0` of the shear has
a positive critical pressure gradient. The condition is sufficient for stability but not necessary.
The trial function `1 + cos θ` gives a sufficient condition for instability. Together they enclose
the boundary of the first stable region. At `s = 1` the critical value of `α` lies between
`3 - 2 √2 ≈ 0.17` and `0.81`. The second stable region at large `α` is not treated.

## ii. Key results

- `Plasma.IsBallooningStable` : The stability of a point of the model.
- `Plasma.ballooningEnergy_eq` : The energy after the integration by parts.
- `Plasma.integral_sq_le_ballooningEnergy` : The lower bound for the energy.
- `Plasma.isBallooningStable_of_le` : The stable region `s ≥ α + 2 √α`.
- `Plasma.eventually_isBallooningStable` : Stability for a small pressure gradient.
- `Plasma.not_isBallooningStable_of_trial` : An unstable region.
- `Plasma.ballooning_boundary_unit_shear` : Bounds for the boundary at `s = 1`.

## iii. Table of contents

- A. The integration by parts
- B. The stable region
- C. The boundary

## iv. References

* J. W. Connor, R. J. Hastie and J. B. Taylor, Shear, periodicity, and plasma ballooning modes.
  [ref: connor_hastie_taylor_1978]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Real MeasureTheory intervalIntegral Filter Topology

/-!

## A. The integration by parts

-/

/-- The point `(s, α)` of the model is stable if no trial function that vanishes at the ends of an
interval has a negative potential energy. -/
def IsBallooningStable (s α : ℝ) : Prop :=
  ∀ (a b : ℝ) (X X' : ℝ → ℝ), a ≤ b → (∀ θ, HasDerivAt X (X' θ) θ) → Continuous X' → X a = 0 →
    X b = 0 → 0 ≤ ballooningEnergy s α a b X X'

variable {s α a b : ℝ} {X X' : ℝ → ℝ}

/-- The potential energy after the addition of the derivative of `(c - α cos θ) Λ X²`. -/
lemma ballooningEnergy_eq (c : ℝ) (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX' : Continuous X')
    (ha : X a = 0) (hb : X b = 0) :
    ballooningEnergy s α a b X X' = ∫ θ in a..b, (X' θ ^ 2 + (ballooningShear s α θ * X' θ) ^ 2 +
      2 * (c - α * cos θ) * (ballooningShear s α θ * X' θ) * X θ +
        (c * (s - α * cos θ) - α * cos θ * (1 + (s - α * cos θ))) * X θ ^ 2) := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun θ => (hX θ).continuousAt
  have hd (θ : ℝ) : HasDerivAt (fun θ => (c - α * cos θ) * ballooningShear s α θ * X θ ^ 2)
      (α * sin θ * ballooningShear s α θ * X θ ^ 2 + (c - α * cos θ) * (s - α * cos θ) * X θ ^ 2 +
        2 * (c - α * cos θ) * ballooningShear s α θ * X θ * X' θ) θ := by
    have h1 : HasDerivAt (ballooningShear s α) (s - α * cos θ) θ :=
      (((hasDerivAt_id' θ).const_mul s).fun_sub ((hasDerivAt_sin θ).const_mul α)).congr_deriv
        (by ring)
    refine ((((hasDerivAt_cos θ).const_mul α).const_sub c |>.fun_mul h1).fun_mul
      ((hX θ).fun_pow 2)).congr_deriv ?_
    push_cast
    ring
  have hL : Continuous (ballooningShear s α) := by
    unfold ballooningShear
    fun_prop
  have h0 := integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ => α * sin θ * ballooningShear s α θ * X θ ^ 2 +
      (c - α * cos θ) * (s - α * cos θ) * X θ ^ 2 +
        2 * (c - α * cos θ) * ballooningShear s α θ * X θ * X' θ).intervalIntegrable a b)
  rw [ha, hb, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero] at h0
  rw [← add_zero (ballooningEnergy s α a b X X'), ← h0, ballooningEnergy, ← integral_add
    ((by fun_prop : Continuous _).intervalIntegrable a b)
    ((by fun_prop : Continuous _).intervalIntegrable a b)]
  refine integral_congr fun θ _ => ?_
  ring

/-!

## B. The stable region

-/

/-- The quadratic form in the energy is nonnegative. The discriminant is linear in `cos θ`, so that
it is sufficient to consider `cos θ = ± 1`. -/
private lemma ballooning_form_nonneg (hα : 0 ≤ α) (h : 4 * α ≤ (s - α) ^ 2) (h' : α ≤ 1 ∨ α ≤ s)
    {C : ℝ} (hC : |C| ≤ 1) (y x : ℝ) :
    0 ≤ y ^ 2 + 2 * ((s + α) / 2 - α * C) * y * x +
      ((s + α) / 2 * (s - α * C) - α * C * (1 + (s - α * C))) * x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hC
  have hm : 3 * α ^ 2 - 2 * α * s - 4 * α ≤ s ^ 2 := by
    rcases h' with h' | h'
    · nlinarith [sq_nonneg (s + α), mul_nonneg hα (sub_nonneg.mpr h')]
    · nlinarith [mul_nonneg hα (sub_nonneg.mpr h'), sq_nonneg (s - α)]
  have hdisc : 0 ≤ (s + α) / 2 * (s - α * C) - α * C * (1 + (s - α * C)) -
      ((s + α) / 2 - α * C) ^ 2 := by
    have e : (s + α) / 2 * (s - α * C) - α * C * (1 + (s - α * C)) - ((s + α) / 2 - α * C) ^ 2 =
        (1 + C) / 2 * (((s - α) ^ 2 - 4 * α) / 4) +
          (1 - C) / 2 * ((s ^ 2 - (3 * α ^ 2 - 2 * α * s - 4 * α)) / 4) := by
      ring
    rw [e]
    have e1 : 0 ≤ (1 + C) / 2 := by linarith
    have e2 : 0 ≤ (1 - C) / 2 := by linarith
    have e3 : 0 ≤ ((s - α) ^ 2 - 4 * α) / 4 := by linarith
    have e4 : 0 ≤ (s ^ 2 - (3 * α ^ 2 - 2 * α * s - 4 * α)) / 4 := by linarith
    positivity
  have e : y ^ 2 + 2 * ((s + α) / 2 - α * C) * y * x +
      ((s + α) / 2 * (s - α * C) - α * C * (1 + (s - α * C))) * x ^ 2 =
        (y + ((s + α) / 2 - α * C) * x) ^ 2 + ((s + α) / 2 * (s - α * C) -
          α * C * (1 + (s - α * C)) - ((s + α) / 2 - α * C) ^ 2) * x ^ 2 := by
    ring
  rw [e]
  positivity

/-- In the region `(s - α)² ≥ 4 α` with `0 ≤ α ≤ 1` or `0 ≤ α ≤ s` the potential energy is at least
`∫ X'² dθ`. -/
lemma integral_sq_le_ballooningEnergy (hα : 0 ≤ α) (h : 4 * α ≤ (s - α) ^ 2)
    (h' : α ≤ 1 ∨ α ≤ s) (hab : a ≤ b) (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX' : Continuous X')
    (ha : X a = 0) (hb : X b = 0) :
    ∫ θ in a..b, X' θ ^ 2 ≤ ballooningEnergy s α a b X X' := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun θ => (hX θ).continuousAt
  have hL : Continuous (ballooningShear s α) := by
    unfold ballooningShear
    fun_prop
  rw [ballooningEnergy_eq ((s + α) / 2) hX hX' ha hb]
  refine integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable a b)
    ((by fun_prop : Continuous _).intervalIntegrable a b) fun θ _ => ?_
  have h1 := ballooning_form_nonneg hα h h' (abs_cos_le_one θ) (ballooningShear s α θ * X' θ) (X θ)
  linarith

/-- The points with `(s - α)² ≥ 4 α` and `0 ≤ α ≤ 1` or `0 ≤ α ≤ s` are stable. -/
lemma isBallooningStable_of_sq (hα : 0 ≤ α) (h : 4 * α ≤ (s - α) ^ 2) (h' : α ≤ 1 ∨ α ≤ s) :
    IsBallooningStable s α := fun _ _ _ _ hab hX hX' ha hb =>
  (integral_nonneg hab fun _ _ => sq_nonneg _).trans
    (integral_sq_le_ballooningEnergy hα h h' hab hX hX' ha hb)

/-- The points with `0 ≤ α` and `s ≥ α + 2 √α` are stable. -/
lemma isBallooningStable_of_le (hα : 0 ≤ α) (h : α + 2 * √α ≤ s) : IsBallooningStable s α := by
  have h1 := sqrt_nonneg α
  have h2 := sq_sqrt hα
  refine isBallooningStable_of_sq hα ?_ (Or.inr (by linarith))
  nlinarith

/-- For every shear `s ≠ 0` the model is stable at all sufficiently small pressure gradients
`α ≥ 0`. -/
lemma eventually_isBallooningStable (hs : s ≠ 0) :
    ∀ᶠ α in 𝓝[≥] (0 : ℝ), IsBallooningStable s α := by
  have h1 : ∀ᶠ α in 𝓝 (0 : ℝ), 4 * α < (s - α) ^ 2 := by
    refine (by fun_prop : ContinuousAt (fun α : ℝ => 4 * α) 0).eventually_lt
      (by fun_prop : ContinuousAt (fun α : ℝ => (s - α) ^ 2) 0) ?_
    simpa using sq_pos_of_ne_zero hs
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Iic_mem_nhds one_pos),
    self_mem_nhdsWithin] with α h2 h3 h4
  exact isBallooningStable_of_sq h4 h2.le (Or.inl h3)

/-!

## C. The boundary

-/

/-- The points at which the trial function `1 + cos θ` has a negative energy are unstable. -/
lemma not_isBallooningStable_of_trial
    (h : 12 * α ^ 2 - 26 * α * s - 12 * α + (2 * π ^ 2 - 3) * s ^ 2 + 6 < 0) :
    ¬IsBallooningStable s α := by
  intro hst
  have h1 := hst (-π) π (fun θ => 1 + cos θ) (fun θ => -sin θ) (by linarith [pi_pos])
    (fun θ => (hasDerivAt_cos θ).const_add 1) (by fun_prop) (by simp) (by simp)
  rw [ballooningEnergy_trial] at h1
  exact absurd h1 (not_le.mpr (mul_neg_of_pos_of_neg (by positivity) h))

/-- At the shear `s = 1` the model is stable for `0 ≤ α ≤ 3 - 2 √2` and unstable for
`0.81 ≤ α ≤ 2.35`. -/
lemma ballooning_boundary_unit_shear :
    (∀ α, 0 ≤ α → α ≤ 3 - 2 * √2 → IsBallooningStable 1 α) ∧
      ∀ α, 0.81 ≤ α → α ≤ 2.35 → ¬IsBallooningStable 1 α := by
  refine ⟨fun α h0 h1 => ?_, fun α h0 h1 => ?_⟩
  · have h2 := sqrt_nonneg 2
    have h3 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have h4 : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
    refine isBallooningStable_of_sq h0 ?_ (Or.inl (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 3 + 2 * √2 - α)]
  · refine not_isBallooningStable_of_trial ?_
    have h2 := pi_lt_d2
    have h3 := pi_pos
    norm_num at h0 h1 h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]

end Plasma
