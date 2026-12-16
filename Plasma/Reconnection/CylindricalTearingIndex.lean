/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!

# The tearing stability index of a cylinder with a stepped current

## i. Overview

A tearing mode with the azimuthal mode number `m` in a cylindrical column has the flux function
`ψ(r) cos (m θ + k z)`. Outside the resistive layer it satisfies the outer equation

`F (ψ'' + ψ' / r - m² ψ / r²) + (m / r) W' ψ = 0`,

where `F = k B₀ + m B_θ / r` vanishes at the resonant surface `r_s` and `W = -μ₀ j` is proportional
to the axial current density. This module solves the equation for a uniform current density inside
the radius `r₀ < r_s` and no current outside, with an ideally conducting wall at the radius
`b > r_s`.

Where the current density is constant the solutions are combinations of `r^m` and `r^(-m)`. At the
radius `r₀` the current density has a step. The integrated form of the equation is

`(r F ψ' + m W ψ)' = m² F ψ / r + r F' ψ' + m W ψ'`.

It does not contain `W'`, and so `r F ψ' + m W ψ` is continuous at a step of the current. This gives
the jump of `ψ'` at `r₀`. The solution has at the resonant surface the jump `Δ' ψ(r_s)` of its
derivative, with

`r_s Δ' = -2 m (λ - 1 + (r₀ / b)^(2 m)) / ((1 - (r_s / b)^(2 m)) (λ - 1 + (r₀ / r_s)^(2 m)))`,

where `λ = m (1 - (r₀ / r_s)²)`. For `m ≥ 2` the denominator is positive, and the index is positive
if and only if

`m (1 - (r₀ / r_s)²) + (r₀ / b)^(2 m) < 1`.

In terms of the safety factor `q₀` in the column and the toroidal mode number `n` one has
`(r₀ / r_s)² = n q₀ / m`. Without a wall the mode is then unstable for `m - 1 < n q₀ < m`. A wall
reduces the unstable range. For `m = 1` the denominator is zero and the solution vanishes at the
resonant surface, so that the index does not exist.

## ii. Key results

- `Plasma.hasDerivAt_outerIntegrated`, `Plasma.abs_outerIntegrated_sub_le` : The integrated form of
  the outer equation and the jump at a step of the current.
- `Plasma.exists_powers_of_euler` : The solutions in a region with constant current density.
- `Plasma.IsSteppedOuterSolution` : The outer solution for the stepped current.
- `Plasma.IsSteppedOuterSolution.exists_jump` : The jump at the resonant surface.
- `Plasma.exists_isSteppedOuterSolution` : The existence of the solution.
- `Plasma.steppedTearingIndex_pos_iff` : The criterion for a positive index.
- `Plasma.steppedTearingIndex_pos_iff_safety` : The criterion in terms of the safety factor.

## iii. Table of contents

- A. The integrated equation
- B. Regions with constant current density
- C. The stepped current
- D. The tearing stability index

## iv. References

* H. P. Furth, J. Killeen and M. N. Rosenbluth, Finite-resistivity instabilities of a sheet pinch.
  [ref: furth_killeen_rosenbluth_1963]
* J. Wesson, Tokamaks. [ref: wesson_2011]
-/

@[expose] public section

namespace Plasma

open Filter Set Topology

/-!

## A. The integrated equation

-/

/-- The integrated form of the outer equation. The derivative of `r F ψ' + m W ψ` does not contain
the derivative of `W`. -/
theorem hasDerivAt_outerIntegrated {F W ψ ψ' : ℝ → ℝ} {F' W' ψ'' m r : ℝ} (hr : r ≠ 0)
    (hF : HasDerivAt F F' r) (hW : HasDerivAt W W' r) (hψ : HasDerivAt ψ (ψ' r) r)
    (hψ' : HasDerivAt ψ' ψ'' r)
    (h : F r * (ψ'' + ψ' r / r - m ^ 2 * ψ r / r ^ 2) + m / r * W' * ψ r = 0) :
    HasDerivAt (fun r => r * F r * ψ' r + m * W r * ψ r)
      (m ^ 2 * F r * ψ r / r + r * F' * ψ' r + m * W r * ψ' r) r := by
  refine ((((hasDerivAt_id' r).fun_mul hF).fun_mul hψ').fun_add
    ((hW.const_mul m).fun_mul hψ)).congr_deriv ?_
  have h1 : F r * (r * ψ'' + ψ' r - m ^ 2 * ψ r / r) + m * W' * ψ r = 0 := by
    have h2 := congrArg (r * ·) h
    simp only [mul_zero] at h2
    rw [← h2]
    field_simp
  linear_combination h1

/-- If the current density changes in a thin shell between the radii `r₁` and `r₂` then the change
of `r F ψ' + m W ψ` is at most the thickness of the shell times a constant that does not depend on
the gradient of the current density. At a step of the current density the quantity is continuous. -/
theorem abs_outerIntegrated_sub_le {F F' W W' ψ ψ' ψ'' : ℝ → ℝ} {m r₁ r₂ C : ℝ} (h₀ : 0 < r₁)
    (h₁₂ : r₁ ≤ r₂) (hF : ∀ r ∈ Icc r₁ r₂, HasDerivAt F (F' r) r)
    (hW : ∀ r ∈ Icc r₁ r₂, HasDerivAt W (W' r) r) (hψ : ∀ r ∈ Icc r₁ r₂, HasDerivAt ψ (ψ' r) r)
    (hψ' : ∀ r ∈ Icc r₁ r₂, HasDerivAt ψ' (ψ'' r) r)
    (h : ∀ r ∈ Icc r₁ r₂, F r * (ψ'' r + ψ' r / r - m ^ 2 * ψ r / r ^ 2) +
      m / r * W' r * ψ r = 0)
    (hC : ∀ r ∈ Icc r₁ r₂, |m ^ 2 * F r * ψ r / r + r * F' r * ψ' r + m * W r * ψ' r| ≤ C) :
    |(r₂ * F r₂ * ψ' r₂ + m * W r₂ * ψ r₂) - (r₁ * F r₁ * ψ' r₁ + m * W r₁ * ψ r₁)| ≤
      C * (r₂ - r₁) := by
  have h1 := (convex_Icc r₁ r₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => r * F r * ψ' r + m * W r * ψ r)
    (s := Icc r₁ r₂) (f' := fun r => m ^ 2 * F r * ψ r / r + r * F' r * ψ' r + m * W r * ψ' r)
    (fun r hr => (hasDerivAt_outerIntegrated (h₀.trans_le hr.1).ne' (hF r hr) (hW r hr)
      (hψ r hr) (hψ' r hr) (h r hr)).hasDerivWithinAt) hC
    (left_mem_Icc.mpr h₁₂) (right_mem_Icc.mpr h₁₂)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁₂)] at h1

/-!

## B. Regions with constant current density

-/

/-- A function with the derivative zero in an interval is constant there. -/
private lemma exists_const_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ r ∈ Ioo a b, HasDerivAt f 0 r) : ∃ c, ∀ r ∈ Ioo a b, f r = c := by
  refine ⟨f ((a + b) / 2), fun r hr => ?_⟩
  have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x _ => by simp)
    (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b) hr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- In a region with constant current density the solutions of the outer equation are combinations
of `(r / ρ)^m` and `(ρ / r)^m`. -/
theorem exists_powers_of_euler {ψ ψ' ψ'' : ℝ → ℝ} {m : ℕ} (hm : m ≠ 0) {a b ρ : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hρ : 0 < ρ) (hψ : ∀ r ∈ Ioo a b, HasDerivAt ψ (ψ' r) r)
    (hψ' : ∀ r ∈ Ioo a b, HasDerivAt ψ' (ψ'' r) r)
    (h : ∀ r ∈ Ioo a b, ψ'' r + ψ' r / r - (m : ℝ) ^ 2 * ψ r / r ^ 2 = 0) :
    ∃ A C : ℝ, ∀ r ∈ Ioo a b, ψ r = A * (r / ρ) ^ m + C * (ρ / r) ^ m ∧
      ψ' r = m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hpow (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r : ℝ => r ^ m) (m * r ^ m / r) r := by
    refine (hasDerivAt_pow m r).congr_deriv ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.succ_sub_one, pow_succ]
    field_simp
  have hode (r : ℝ) (hr : r ∈ Ioo a b) : r * ψ'' r + ψ' r = (m : ℝ) ^ 2 * ψ r / r := by
    have hr0 : 0 < r := ha.trans_lt hr.1
    have h1 := congrArg (r * ·) (h r hr)
    simp only [mul_zero] at h1
    rw [← sub_eq_zero, ← h1]
    field_simp
  -- The two first integrals.
  obtain ⟨c₁, hc₁⟩ := exists_const_of_deriv_zero hab
    (f := fun r => (r * ψ' r + m * ψ r) / r ^ m) fun r hr => by
      have hr0 : 0 < r := ha.trans_lt hr.1
      refine ((((hasDerivAt_id' r).fun_mul (hψ' r hr)).fun_add
        ((hψ r hr).const_mul (m : ℝ))).fun_div (hpow r hr0) (pow_pos hr0 m).ne').congr_deriv ?_
      have h1 := hode r hr
      rw [div_eq_zero_iff]
      left
      have h2 : 1 * ψ' r + r * ψ'' r + m * ψ' r = (m : ℝ) ^ 2 * ψ r / r + m * ψ' r := by
        linarith
      rw [h2]
      field_simp
      ring
  obtain ⟨c₂, hc₂⟩ := exists_const_of_deriv_zero hab
    (f := fun r => (r * ψ' r - m * ψ r) * r ^ m) fun r hr => by
      have hr0 : 0 < r := ha.trans_lt hr.1
      refine ((((hasDerivAt_id' r).fun_mul (hψ' r hr)).fun_sub
        ((hψ r hr).const_mul (m : ℝ))).fun_mul (hpow r hr0)).congr_deriv ?_
      have h1 := hode r hr
      have h2 : 1 * ψ' r + r * ψ'' r - m * ψ' r = (m : ℝ) ^ 2 * ψ r / r - m * ψ' r := by
        linarith
      rw [h2]
      field_simp
      ring
  refine ⟨c₁ * ρ ^ m / (2 * m), -(c₂ / ρ ^ m / (2 * m)), fun r hr => ?_⟩
  have hr0 : 0 < r := ha.trans_lt hr.1
  have hrm : r ^ m ≠ 0 := (pow_pos hr0 m).ne'
  have hρm : ρ ^ m ≠ 0 := (pow_pos hρ m).ne'
  rw [← hc₁ r hr, ← hc₂ r hr]
  simp only [div_pow]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-!

## C. The stepped current

-/

/-- The wave number along the field, multiplied by the field strength, for the uniform current
density `2 β / μ₀` inside the radius `r₀`. The azimuthal field is `β r` for `r ≤ r₀` and `β r₀² / r`
for `r ≥ r₀`, and the function vanishes at the resonant surface `r_s`. -/
noncomputable def steppedWaveNumber (β m r₀ rs r : ℝ) : ℝ :=
  m * β * (r₀ ^ 2 / max r r₀ ^ 2 - r₀ ^ 2 / rs ^ 2)

/-- The wave number vanishes only at the resonant surface. -/
lemma steppedWaveNumber_ne_zero {β m r₀ rs r : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (h₀ : 0 < r₀)
    (h₁ : r₀ < rs) (hr : r ≠ rs) : steppedWaveNumber β m r₀ rs r ≠ 0 := by
  have hM : 0 < max r r₀ := lt_max_of_lt_right h₀
  have hs : 0 < rs := h₀.trans h₁
  refine mul_ne_zero (mul_ne_zero hm hβ) (sub_ne_zero.mpr fun h => ?_)
  have h1 : max r r₀ ^ 2 = rs ^ 2 := by
    field_simp at h
    linarith
  have h2 : max r r₀ = rs := (pow_left_inj₀ hM.le hs.le two_ne_zero).mp h1
  rcases max_choice r r₀ with h3 | h3
  · exact hr (h3 ▸ h2)
  · exact h₁.ne (h3 ▸ h2)

/-- The function `ψ` is an outer solution for the mode number `m` and the stepped current, with the
resonant surface `r_s` and the wall `b`. It satisfies the outer equation in the three regions with
constant current density. It is bounded at the axis, continuous at `r₀` and `r_s`, and zero at the
wall. At `r₀` the quantity `r F ψ' + m W ψ` is continuous, where `W = -2 β` inside and `W = 0`
outside. -/
structure IsSteppedOuterSolution (β : ℝ) (m : ℕ) (r₀ rs b : ℝ) (ψ ψ' ψ'' : ℝ → ℝ) : Prop where
  /-- The first derivative. -/
  hasDerivAt : ∀ r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b, HasDerivAt ψ (ψ' r) r
  /-- The second derivative. -/
  hasDerivAt' : ∀ r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b, HasDerivAt ψ' (ψ'' r) r
  /-- The outer equation where the current density is constant. -/
  outer : ∀ r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b,
    steppedWaveNumber β m r₀ rs r * (ψ'' r + ψ' r / r - (m : ℝ) ^ 2 * ψ r / r ^ 2) = 0
  /-- The function is bounded at the axis. -/
  bounded : ∃ C, ∀ r ∈ Ioo 0 r₀, |ψ r| ≤ C
  /-- The function is continuous at the step of the current. -/
  step : Tendsto ψ (𝓝[<] r₀) (𝓝 (ψ r₀)) ∧ Tendsto ψ (𝓝[>] r₀) (𝓝 (ψ r₀))
  /-- The jump of the derivative at the step of the current. -/
  step' : ∃ l₁ l₂, Tendsto ψ' (𝓝[<] r₀) (𝓝 l₁) ∧ Tendsto ψ' (𝓝[>] r₀) (𝓝 l₂) ∧
    r₀ * steppedWaveNumber β m r₀ rs r₀ * l₁ + m * -(2 * β) * ψ r₀ =
      r₀ * steppedWaveNumber β m r₀ rs r₀ * l₂
  /-- The function is continuous at the resonant surface. -/
  resonant : Tendsto ψ (𝓝[<] rs) (𝓝 (ψ rs)) ∧ Tendsto ψ (𝓝[>] rs) (𝓝 (ψ rs))
  /-- The function is zero at the wall. -/
  wall : Tendsto ψ (𝓝[<] b) (𝓝 0)

/-!

## D. The tearing stability index

-/

/-- The tearing stability index for the stepped current. -/
noncomputable def steppedTearingIndex (m : ℕ) (r₀ rs b : ℝ) : ℝ :=
  -(2 * m * (m * (1 - (r₀ / rs) ^ 2) - 1 + (r₀ / b) ^ (2 * m))) /
    (rs * ((1 - (rs / b) ^ (2 * m)) * (m * (1 - (r₀ / rs) ^ 2) - 1 + (r₀ / rs) ^ (2 * m))))

variable {β r₀ rs b : ℝ} {m : ℕ} {ψ ψ' ψ'' : ℝ → ℝ}

/-- The factor `m (1 - x²) - 1 + x^(2 m)` is positive for `m ≥ 2` and `0 < x < 1`. -/
lemma tearingDenominator_pos (hm : 2 ≤ m) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < m * (1 - x ^ 2) - 1 + x ^ (2 * m) := by
  have hx : x ^ 2 < 1 := by nlinarith
  have h := one_add_mul_self_lt_rpow_one_add (s := x ^ 2 - 1) (by nlinarith [sq_nonneg x])
    (by linarith) (p := m) (by exact_mod_cast hm)
  rw [add_sub_cancel, Real.rpow_natCast, ← pow_mul] at h
  linarith

/-- The index is positive, and the mode unstable, if and only if
`m (1 - (r₀ / r_s)²) + (r₀ / b)^(2 m) < 1`. -/
theorem steppedTearingIndex_pos_iff (hm : 2 ≤ m) (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b) :
    0 < steppedTearingIndex m r₀ rs b ↔ m * (1 - (r₀ / rs) ^ 2) + (r₀ / b) ^ (2 * m) < 1 := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  have hD := tearingDenominator_pos hm (div_pos h₀ hs) ((div_lt_one hs).mpr h₁)
  have hw : 0 < 1 - (rs / b) ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr h₂) (by omega))
  have hm' : (0 : ℝ) < 2 * m := by
    have : 0 < m := by omega
    positivity
  rw [steppedTearingIndex, div_pos_iff_of_pos_right (mul_pos hs (mul_pos hw hD)), neg_pos]
  constructor
  · intro h
    have := (pos_iff_neg_of_mul_neg h).mp hm'
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hm' (by linarith)

/-- The criterion in terms of the safety factor `q₀` in the column. The safety factor increases as
`r²` outside the column and has the value `m / n` at the resonant surface, so that
`q₀ = (m / n) (r₀ / r_s)²`. -/
lemma steppedTearingIndex_pos_iff_safety (hm : 2 ≤ m) (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b)
    {n q₀ : ℝ} (hn : n ≠ 0) (hq : q₀ = m / n * (r₀ / rs) ^ 2) :
    0 < steppedTearingIndex m r₀ rs b ↔ m - 1 + (r₀ / b) ^ (2 * m) < n * q₀ := by
  have h : n * q₀ = m * (r₀ / rs) ^ 2 := by
    rw [hq]
    field_simp
  rw [steppedTearingIndex_pos_iff hm h₀ h₁ h₂, h]
  constructor <;> intro h <;> linarith

/-- The one-sided limits of the solutions at a point. -/
private lemma tendsto_powers {A C ρ r : ℝ} (hr : 0 < r) (l : Filter ℝ) (hl : l ≤ 𝓝 r) :
    Tendsto (fun r => A * (r / ρ) ^ m + C * (ρ / r) ^ m) l
        (𝓝 (A * (r / ρ) ^ m + C * (ρ / r) ^ m)) ∧
      Tendsto (fun r => m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m)) l
        (𝓝 (m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m))) := by
  have h1 : ContinuousAt (fun r : ℝ => ρ / r) r := by fun_prop (disch := exact hr.ne')
  have h2 : ContinuousAt (fun r : ℝ => (m : ℝ) / r) r := by fun_prop (disch := exact hr.ne')
  have h3 : ContinuousAt (fun r : ℝ => A * (r / ρ) ^ m) r := by fun_prop
  have h4 := (h1.pow m).const_mul C
  exact ⟨(h3.add h4).tendsto.mono_left hl, (h2.mul (h3.sub h4)).tendsto.mono_left hl⟩

/-- The jump of the logarithmic derivative in terms of the coefficients of the powers. -/
private lemma jump_algebra {μ X Y A C p M : ℝ} (hX : 0 < X) (hY : 0 < Y) (hD : 0 < μ + X ^ 2)
    (hw : 0 < 1 - Y ^ 2) (h₁ : p = μ * C * X⁻¹ + C * X) (h₂ : p = A * Y + -A * Y⁻¹) :
    M * (A * Y - -A * Y⁻¹) - M * (μ * C * X⁻¹ - C * X) =
      -(2 * M * (μ + X ^ 2 * Y ^ 2)) / ((1 - Y ^ 2) * (μ + X ^ 2)) * p := by
  have e1 : C = p * X / (μ + X ^ 2) := by
    rw [eq_div_iff hD.ne', h₁]
    field_simp
  have e2 : A = -(p * Y) / (1 - Y ^ 2) := by
    rw [eq_div_iff hw.ne', h₂]
    field_simp
    ring
  rw [e1, e2]
  field_simp
  ring

namespace IsSteppedOuterSolution

/-- At the resonant surface the derivative of every outer solution has limits on both sides. Their
difference is `Δ' ψ(r_s)`. -/
theorem exists_jump (h : IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'') (hβ : β ≠ 0) (hm : 2 ≤ m)
    (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b) :
    ∃ l₁ l₂, Tendsto ψ' (𝓝[<] rs) (𝓝 l₁) ∧ Tendsto ψ' (𝓝[>] rs) (𝓝 l₂) ∧
      l₂ - l₁ = steppedTearingIndex m r₀ rs b * ψ rs := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have heu (r : ℝ) (hr : r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b) (hne : r ≠ rs) :
      ψ'' r + ψ' r / r - (m : ℝ) ^ 2 * ψ r / r ^ 2 = 0 :=
    (mul_eq_zero.mp (h.outer r hr)).resolve_left (steppedWaveNumber_ne_zero hβ hmR h₀ h₁ hne)
  have i1 {r : ℝ} (hr : r ∈ Ioo 0 r₀) : r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b := Or.inl (Or.inl hr)
  have i2 {r : ℝ} (hr : r ∈ Ioo r₀ rs) : r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b := Or.inl (Or.inr hr)
  have i3 {r : ℝ} (hr : r ∈ Ioo rs b) : r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b := Or.inr hr
  -- The solution in the three regions.
  obtain ⟨A₁, C₁, e₁⟩ := exists_powers_of_euler hm0 le_rfl h₀ h₀
    (fun r hr => h.hasDerivAt r (i1 hr)) (fun r hr => h.hasDerivAt' r (i1 hr))
    (fun r hr => heu r (i1 hr) (hr.2.trans h₁).ne)
  obtain ⟨A₂, C₂, e₂⟩ := exists_powers_of_euler hm0 h₀.le h₁ h₀
    (fun r hr => h.hasDerivAt r (i2 hr)) (fun r hr => h.hasDerivAt' r (i2 hr))
    (fun r hr => heu r (i2 hr) hr.2.ne)
  obtain ⟨A₃, C₃, e₃⟩ := exists_powers_of_euler hm0 hs.le h₂ hb
    (fun r hr => h.hasDerivAt r (i3 hr)) (fun r hr => h.hasDerivAt' r (i3 hr))
    (fun r hr => heu r (i3 hr) hr.1.ne')
  -- The solution is bounded at the axis.
  have hC₁ : C₁ = 0 := by
    obtain ⟨K, hK⟩ := h.bounded
    by_contra hne
    have t1 : Tendsto (fun r => (r₀ / r) ^ m) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop hm0).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h₀ |>.congr fun r => by
        rw [div_eq_mul_inv])
    have t2 := t1.const_mul_atTop (abs_pos.mpr hne)
    have t3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT h₀
    obtain ⟨r, hr1, hr2⟩ := ((t2.eventually_gt_atTop (K + |A₁|)).and t3).exists
    have hr0 : 0 < r := hr2.1
    have h4 := hK r hr2
    rw [(e₁ r hr2).1] at h4
    have h5 : |A₁ * (r / r₀) ^ m| ≤ |A₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r / r₀) ^ m)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one h₀).mpr hr2.2.le))
    have h6 : |C₁ * (r₀ / r) ^ m| = |C₁| * (r₀ / r) ^ m := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₀ / r) ^ m)]
    have h7 := abs_sub_abs_le_abs_sub (C₁ * (r₀ / r) ^ m) (-(A₁ * (r / r₀) ^ m))
    rw [abs_neg, sub_neg_eq_add, add_comm (C₁ * _)] at h7
    linarith
  subst hC₁
  -- The regions as neighbourhoods.
  have n1 : ∀ᶠ r in 𝓝[<] r₀, r ∈ Ioo 0 r₀ := Ioo_mem_nhdsLT h₀
  have n2 : ∀ᶠ r in 𝓝[>] r₀, r ∈ Ioo r₀ rs := Ioo_mem_nhdsGT h₁
  have n3 : ∀ᶠ r in 𝓝[<] rs, r ∈ Ioo r₀ rs := Ioo_mem_nhdsLT h₁
  have n4 : ∀ᶠ r in 𝓝[>] rs, r ∈ Ioo rs b := Ioo_mem_nhdsGT h₂
  have n5 : ∀ᶠ r in 𝓝[<] b, r ∈ Ioo rs b := Ioo_mem_nhdsLT h₂
  have p1 := tendsto_powers (m := m) (A := A₁) (C := 0) (ρ := r₀) h₀ (𝓝[<] r₀) nhdsWithin_le_nhds
  have p2 := tendsto_powers (m := m) (A := A₂) (C := C₂) (ρ := r₀) h₀ (𝓝[>] r₀) nhdsWithin_le_nhds
  have p3 := tendsto_powers (m := m) (A := A₂) (C := C₂) (ρ := r₀) hs (𝓝[<] rs) nhdsWithin_le_nhds
  have p4 := tendsto_powers (m := m) (A := A₃) (C := C₃) (ρ := b) hs (𝓝[>] rs) nhdsWithin_le_nhds
  have p5 := tendsto_powers (m := m) (A := A₃) (C := C₃) (ρ := b) hb (𝓝[<] b) nhdsWithin_le_nhds
  have q1 := tendsto_nhds_unique (h.step.1.congr' (n1.mono fun r hr => (e₁ r hr).1)) p1.1
  have q2 := tendsto_nhds_unique (h.step.2.congr' (n2.mono fun r hr => (e₂ r hr).1)) p2.1
  have q3 := tendsto_nhds_unique (h.resonant.1.congr' (n3.mono fun r hr => (e₂ r hr).1)) p3.1
  have q4 := tendsto_nhds_unique (h.resonant.2.congr' (n4.mono fun r hr => (e₃ r hr).1)) p4.1
  have q5 := tendsto_nhds_unique (h.wall.congr' (n5.mono fun r hr => (e₃ r hr).1)) p5.1
  obtain ⟨l₁, l₂, s1, s2, s3⟩ := h.step'
  have q6 := tendsto_nhds_unique (s1.congr' (n1.mono fun r hr => (e₁ r hr).2)) p1.2
  have q7 := tendsto_nhds_unique (s2.congr' (n2.mono fun r hr => (e₂ r hr).2)) p2.2
  refine ⟨_, _, p3.2.congr' (n3.mono fun r hr => ((e₂ r hr).2).symm),
    p4.2.congr' (n4.mono fun r hr => ((e₃ r hr).2).symm), ?_⟩
  simp only [div_self h₀.ne', div_self hb.ne', one_pow, mul_one, add_zero, sub_zero]
    at q1 q2 q5 q6 q7
  have hD := tearingDenominator_pos hm (div_pos h₀ hs) ((div_lt_one hs).mpr h₁)
  have hw : 0 < 1 - (rs / b) ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr h₂) (by omega))
  -- The jump at the step gives the ratio of the two coefficients.
  have hl : 0 < 1 - (r₀ / rs) ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hs).mpr h₁) two_ne_zero)
  have hF : steppedWaveNumber β m r₀ rs r₀ = m * β * (1 - (r₀ / rs) ^ 2) := by
    rw [steppedWaveNumber, max_self, div_self (by positivity), div_pow]
  have k1 : A₂ = (m * (1 - (r₀ / rs) ^ 2) - 1) * C₂ := by
    rw [hF, q6, q7, q1] at s3
    have k0 : A₁ = A₂ + C₂ := q1.symm.trans q2
    have k2 : m * β * ((1 - (r₀ / rs) ^ 2) * (m * A₁) - 2 * A₁ -
        (1 - (r₀ / rs) ^ 2) * (m * (A₂ - C₂))) = 0 := by
      have k5 : r₀ * (m / r₀) = m := mul_div_cancel₀ _ h₀.ne'
      linear_combination s3 -
        m * β * (1 - (r₀ / rs) ^ 2) * (A₁ - (A₂ - C₂)) * k5
    have k3 := (mul_eq_zero.mp k2).resolve_left (mul_ne_zero hmR hβ)
    rw [k0] at k3
    linear_combination -k3 / 2
  have k4 : C₃ = -A₃ := by linarith
  set x := r₀ / rs with hx
  set y := rs / b with hy
  have hx0 : 0 < x := div_pos h₀ hs
  have hy0 : 0 < y := div_pos hs hb
  have hxy : r₀ / b = x * y := by
    rw [hx, hy]
    field_simp
  have e1 : rs / r₀ = x⁻¹ := by rw [hx, inv_div]
  have e2 : b / rs = y⁻¹ := by rw [hy, inv_div]
  rw [e1] at q3 ⊢
  rw [e2] at q4 ⊢
  have hD' : 0 < m * (1 - x ^ 2) - 1 + (x ^ m) ^ 2 := by rwa [← pow_mul, mul_comm m 2]
  have hw' : 0 < 1 - (y ^ m) ^ 2 := by rwa [← pow_mul, mul_comm m 2]
  rw [k1, inv_pow] at q3
  rw [k4, inv_pow] at q4
  have key := jump_algebra (M := m / rs) (pow_pos hx0 m) (pow_pos hy0 m) hD' hw' q3 q4
  rw [k1, k4, inv_pow, inv_pow, key, steppedTearingIndex, hxy, mul_pow, pow_mul', pow_mul',
    ← hx]
  field_simp

end IsSteppedOuterSolution

/-- The derivatives of `A (r / ρ)^m + C (ρ / r)^m`. -/
private lemma hasDerivAt_powers (hm : m ≠ 0) (A C : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    HasDerivAt (fun r => A * (r / ρ) ^ m + C * (ρ / r) ^ m)
        (m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m)) r ∧
      HasDerivAt (fun r => m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m))
        (-(m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m)) / r +
          (m : ℝ) ^ 2 * (A * (r / ρ) ^ m + C * (ρ / r) ^ m) / r ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r / ρ) ^ m) (m / r * (r / ρ) ^ m) r := by
    refine (((hasDerivAt_id' r).div_const ρ).fun_pow m).congr_deriv ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.succ_sub_one, pow_succ]
    field_simp
  have h2 : HasDerivAt (fun r : ℝ => (ρ / r) ^ m) (-(m / r * (ρ / r) ^ m)) r := by
    refine (((hasDerivAt_const r ρ).fun_div (hasDerivAt_id' r) hr.ne').fun_pow m).congr_deriv ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  refine ⟨((h1.const_mul A).fun_add (h2.const_mul C)).congr_deriv (by ring), ?_⟩
  refine (((hasDerivAt_const r (m : ℝ)).fun_div (hasDerivAt_id' r) hr.ne').fun_mul
    ((h1.const_mul A).fun_sub (h2.const_mul C))).congr_deriv ?_
  field_simp
  ring

/-- For `m ≥ 2` the stepped current has an outer solution that does not vanish at the resonant
surface. -/
theorem exists_isSteppedOuterSolution (β : ℝ) (hm : 2 ≤ m) (h₀ : 0 < r₀) (h₁ : r₀ < rs)
    (h₂ : rs < b) :
    ∃ ψ ψ' ψ'' : ℝ → ℝ, IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'' ∧ ψ rs ≠ 0 := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  have hm0 : m ≠ 0 := by omega
  have hx0 : 0 < r₀ / rs := div_pos h₀ hs
  have hD := tearingDenominator_pos hm hx0 ((div_lt_one hs).mpr h₁)
  have hw : 0 < 1 - (rs / b) ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr h₂) (by omega))
  set μ : ℝ := m * (1 - (r₀ / rs) ^ 2) - 1 with hμ
  set p : ℝ := μ * (rs / r₀) ^ m + 1 * (r₀ / rs) ^ m with hp
  -- The coefficient outside the resonant surface.
  set A₃ : ℝ := -(p * (rs / b) ^ m) / (1 - (rs / b) ^ (2 * m)) with hA₃
  have hout : A₃ * (rs / b) ^ m + -A₃ * (b / rs) ^ m = p := by
    have e1 : (b / rs) ^ m = ((rs / b) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
    have hY : 0 < (rs / b) ^ m := by positivity
    rw [pow_mul'] at hw hA₃
    rw [e1, hA₃]
    generalize (rs / b) ^ m = Y at *
    field_simp
    ring
  have hp0 : 0 < p := by
    have e1 : (rs / r₀) ^ m = ((r₀ / rs) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
    have hX : 0 < (r₀ / rs) ^ m := by positivity
    rw [pow_mul'] at hD
    have e2 : p = (μ + ((r₀ / rs) ^ m) ^ 2) / (r₀ / rs) ^ m := by
      rw [hp, e1]
      field_simp
    rw [e2]
    exact div_pos hD hX
  -- The coefficients in the three regions.
  set P : ℝ → ℝ → ℝ → ℝ → ℝ := fun A C ρ r => A * (r / ρ) ^ m + C * (ρ / r) ^ m with hP
  set Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun A C ρ r => m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m) with hQ
  set ψ : ℝ → ℝ := fun r =>
    if r ≤ r₀ then P (μ + 1) 0 r₀ r else if r ≤ rs then P μ 1 r₀ r else P A₃ (-A₃) b r with hψ
  set ψ' : ℝ → ℝ := fun r =>
    if r ≤ r₀ then Q (μ + 1) 0 r₀ r else if r ≤ rs then Q μ 1 r₀ r else Q A₃ (-A₃) b r with hψ'
  have v1 {r : ℝ} (hr : r ≤ r₀) : ψ r = P (μ + 1) 0 r₀ r ∧ ψ' r = Q (μ + 1) 0 r₀ r :=
    ⟨ite_eq_left hr, ite_eq_left hr⟩
  have v2 {r : ℝ} (hr : r ∈ Ioc r₀ rs) : ψ r = P μ 1 r₀ r ∧ ψ' r = Q μ 1 r₀ r :=
    ⟨(ite_eq_right (not_le.mpr hr.1)).trans (ite_eq_left hr.2),
      (ite_eq_right (not_le.mpr hr.1)).trans (ite_eq_left hr.2)⟩
  have v3 {r : ℝ} (hr : rs < r) : ψ r = P A₃ (-A₃) b r ∧ ψ' r = Q A₃ (-A₃) b r :=
    ⟨(ite_eq_right (not_le.mpr (h₁.trans hr))).trans (ite_eq_right (not_le.mpr hr)),
      (ite_eq_right (not_le.mpr (h₁.trans hr))).trans (ite_eq_right (not_le.mpr hr))⟩
  have hder (r : ℝ) (hr : r ∈ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b) : HasDerivAt ψ (ψ' r) r ∧
      HasDerivAt ψ' (-ψ' r / r + (m : ℝ) ^ 2 * ψ r / r ^ 2) r := by
    rcases hr with (hr | hr) | hr
    · have hn : ∀ᶠ x in 𝓝 r, x < r₀ := gt_mem_nhds hr.2
      have h := hasDerivAt_powers hm0 (μ + 1) 0 h₀ hr.1
      rw [(v1 hr.2.le).1, (v1 hr.2.le).2]
      exact ⟨h.1.congr_of_eventuallyEq (hn.mono fun x hx => (v1 hx.le).1),
        h.2.congr_of_eventuallyEq (hn.mono fun x hx => (v1 hx.le).2)⟩
    · have hn : ∀ᶠ x in 𝓝 r, x ∈ Ioo r₀ rs := Ioo_mem_nhds hr.1 hr.2
      have h := hasDerivAt_powers hm0 μ 1 h₀ (h₀.trans hr.1)
      rw [(v2 ⟨hr.1, hr.2.le⟩).1, (v2 ⟨hr.1, hr.2.le⟩).2]
      exact ⟨h.1.congr_of_eventuallyEq (hn.mono fun x hx => (v2 ⟨hx.1, hx.2.le⟩).1),
        h.2.congr_of_eventuallyEq (hn.mono fun x hx => (v2 ⟨hx.1, hx.2.le⟩).2)⟩
    · have hn : ∀ᶠ x in 𝓝 r, rs < x := lt_mem_nhds hr.1
      have h := hasDerivAt_powers hm0 A₃ (-A₃) hb (hs.trans hr.1)
      rw [(v3 hr.1).1, (v3 hr.1).2]
      exact ⟨h.1.congr_of_eventuallyEq (hn.mono fun x hx => (v3 hx).1),
        h.2.congr_of_eventuallyEq (hn.mono fun x hx => (v3 hx).2)⟩
  have w₀ : P (μ + 1) 0 r₀ r₀ = μ + 1 := by simp [hP, div_self h₀.ne']
  have w₁ : P μ 1 r₀ r₀ = μ + 1 := by simp [hP, div_self h₀.ne']
  have n1 : ∀ᶠ r in 𝓝[<] r₀, r ≤ r₀ := eventually_mem_nhdsWithin.mono fun r hr => le_of_lt hr
  have n2 : ∀ᶠ r in 𝓝[>] r₀, r ∈ Ioc r₀ rs :=
    mem_of_superset (Ioo_mem_nhdsGT h₁) Ioo_subset_Ioc_self
  have n3 : ∀ᶠ r in 𝓝[<] rs, r ∈ Ioc r₀ rs :=
    mem_of_superset (Ioo_mem_nhdsLT h₁) Ioo_subset_Ioc_self
  have n4 : ∀ᶠ r in 𝓝[>] rs, rs < r := eventually_mem_nhdsWithin
  have n5 : ∀ᶠ r in 𝓝[<] b, rs < r := nhdsWithin_le_nhds (lt_mem_nhds h₂)
  have t1 := tendsto_powers (m := m) (A := μ + 1) (C := 0) (ρ := r₀) h₀ (𝓝[<] r₀)
    nhdsWithin_le_nhds
  have t2 := tendsto_powers (m := m) (A := μ) (C := 1) (ρ := r₀) h₀ (𝓝[>] r₀) nhdsWithin_le_nhds
  have t3 := tendsto_powers (m := m) (A := μ) (C := 1) (ρ := r₀) hs (𝓝[<] rs) nhdsWithin_le_nhds
  have t4 := tendsto_powers (m := m) (A := A₃) (C := -A₃) (ρ := b) hs (𝓝[>] rs) nhdsWithin_le_nhds
  have t5 := tendsto_powers (m := m) (A := A₃) (C := -A₃) (ρ := b) hb (𝓝[<] b) nhdsWithin_le_nhds
  have hrs : ψ rs = p := (v2 ⟨h₁, le_rfl⟩).1
  refine ⟨ψ, ψ', fun r => -ψ' r / r + (m : ℝ) ^ 2 * ψ r / r ^ 2,
    ⟨fun r hr => (hder r hr).1, fun r hr => (hder r hr).2, fun r hr => ?_, ?_, ⟨?_, ?_⟩, ?_,
      ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [show -ψ' r / r + (m : ℝ) ^ 2 * ψ r / r ^ 2 + ψ' r / r - (m : ℝ) ^ 2 * ψ r / r ^ 2 = 0 by
      ring, mul_zero]
  · refine ⟨|μ + 1|, fun r hr => ?_⟩
    have hr0 : 0 < r := hr.1
    rw [(v1 hr.2.le).1]
    simp only [hP, zero_mul, add_zero]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r / r₀) ^ m)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (by positivity) ((div_le_one h₀).mpr hr.2.le))
  · rw [(v1 le_rfl).1]
    exact t1.1.congr' (n1.mono fun r hr => (v1 hr).1.symm)
  · rw [(v1 le_rfl).1, w₀, ← w₁]
    exact t2.1.congr' (n2.mono fun r hr => (v2 hr).1.symm)
  · refine ⟨_, _, t1.2.congr' (n1.mono fun r hr => (v1 hr).2.symm),
      t2.2.congr' (n2.mono fun r hr => (v2 hr).2.symm), ?_⟩
    rw [(v1 le_rfl).1, w₀, steppedWaveNumber, max_self, div_self (by positivity), ← div_pow]
    simp only [div_self h₀.ne', one_pow, mul_one, sub_zero]
    have k5 : r₀ * (m / r₀) = m := mul_div_cancel₀ _ h₀.ne'
    have k6 : m * (1 - (r₀ / rs) ^ 2) = μ + 1 := by rw [hμ]; ring
    linear_combination (2 * m * β * (1 - (r₀ / rs) ^ 2)) * k5 + 2 * m * β * k6
  · rw [hrs]
    exact t3.1.congr' (n3.mono fun r hr => (v2 hr).1.symm)
  · rw [hrs, ← hout]
    exact t4.1.congr' (n4.mono fun r hr => (v3 hr).1.symm)
  · have h := t5.1.congr' (n5.mono fun r hr => (v3 hr).1.symm)
    simpa [div_self hb.ne'] using h
  · rw [hrs]
    exact hp0.ne'

end Plasma
