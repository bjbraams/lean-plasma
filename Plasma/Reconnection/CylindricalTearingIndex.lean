/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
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

The stability index of a column whose current ends at a radius.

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
lemma hasDerivAt_outerIntegrated {F W ψ ψ' : ℝ → ℝ} {F' W' ψ'' m r : ℝ} (hr : r ≠ 0)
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
lemma abs_outerIntegrated_sub_le {F F' W W' ψ ψ' ψ'' : ℝ → ℝ} {m r₁ r₂ C : ℝ} (h₀ : 0 < r₁)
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
lemma exists_powers_of_euler {ψ ψ' ψ'' : ℝ → ℝ} {m : ℕ} (hm : m ≠ 0) {a b ρ : ℝ} (ha : 0 ≤ a)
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
lemma steppedTearingIndex_pos_iff (hm : 2 ≤ m) (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b) :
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

/-- A combination of `(r / ρ)^m` and `(ρ / r)^m` that is bounded near the axis does not contain the
second power. -/
private lemma coeff_eq_zero_of_bounded (hm : m ≠ 0) {A C ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ r ∈ Ioo 0 ρ, |A * (r / ρ) ^ m + C * (ρ / r) ^ m| ≤ K) : C = 0 := by
  by_contra hne
  have t1 : Tendsto (fun r => (ρ / r) ^ m) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop hm).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hρ |>.congr fun r => by
      rw [div_eq_mul_inv])
  have t2 := t1.const_mul_atTop (abs_pos.mpr hne)
  have t3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  obtain ⟨r, hr1, hr2⟩ := ((t2.eventually_gt_atTop (K + |A|)).and t3).exists
  have hr0 : 0 < r := hr2.1
  have h4 := hK r hr2
  have h5 : |A * (r / ρ) ^ m| ≤ |A| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r / ρ) ^ m)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (by positivity) ((div_le_one hρ).mpr hr2.2.le))
  have h6 : |C * (ρ / r) ^ m| = |C| * (ρ / r) ^ m := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ρ / r) ^ m)]
  have h7 := abs_sub_abs_le_abs_sub (C * (ρ / r) ^ m) (-(A * (r / ρ) ^ m))
  rw [abs_neg, sub_neg_eq_add, add_comm (C * _)] at h7
  linarith

/-- The limits at a point of two functions that are equal to a combination of powers and to its
derivative on one side of the point. -/
private lemma tendsto_of_eq_powers {φ φ' : ℝ → ℝ} {A C ρ r y : ℝ} (hr : 0 < r) {l : Filter ℝ}
    [l.NeBot] (hl : l ≤ 𝓝 r) (hy : Tendsto φ l (𝓝 y))
    (h : ∀ᶠ x in l, φ x = A * (x / ρ) ^ m + C * (ρ / x) ^ m ∧
      φ' x = m / x * (A * (x / ρ) ^ m - C * (ρ / x) ^ m)) :
    y = A * (r / ρ) ^ m + C * (ρ / r) ^ m ∧
      Tendsto φ' l (𝓝 (m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m))) := by
  have p := tendsto_powers (m := m) (A := A) (C := C) (ρ := ρ) hr l hl
  exact ⟨tendsto_nhds_unique (hy.congr' (h.mono fun x hx => hx.1)) p.1,
    p.2.congr' (h.mono fun x hx => hx.2.symm)⟩

namespace IsSteppedOuterSolution

/-- In an interval without current gradient and without the resonant surface the outer solution is a
combination of two powers. -/
private lemma exists_powers (h : IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'') (hβ : β ≠ 0)
    (hm : m ≠ 0) (h₀ : 0 < r₀) (h₁ : r₀ < rs) {x y ρ : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hρ : 0 < ρ)
    (hsub : Ioo x y ⊆ Ioo 0 r₀ ∪ Ioo r₀ rs ∪ Ioo rs b) (hne : rs ∉ Ioo x y) :
    ∃ A C : ℝ, ∀ r ∈ Ioo x y, ψ r = A * (r / ρ) ^ m + C * (ρ / r) ^ m ∧
      ψ' r = m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m) :=
  exists_powers_of_euler hm hx hxy hρ (fun r hr => h.hasDerivAt r (hsub hr))
    (fun r hr => h.hasDerivAt' r (hsub hr)) fun r hr =>
      (mul_eq_zero.mp (h.outer r (hsub hr))).resolve_left
        (steppedWaveNumber_ne_zero hβ (Nat.cast_ne_zero.mpr hm) h₀ h₁ fun e => hne (e ▸ hr))

/-- The solution between the step of the current and the resonant surface. The jump of the
derivative at the step determines the ratio of the two coefficients. -/
private lemma exists_powers_middle (h : IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'') (hβ : β ≠ 0)
    (hm : m ≠ 0) (h₀ : 0 < r₀) (h₁ : r₀ < rs) :
    ∃ C : ℝ, ∀ r ∈ Ioo r₀ rs,
      ψ r = (m * (1 - (r₀ / rs) ^ 2) - 1) * C * (r / r₀) ^ m + C * (r₀ / r) ^ m ∧
        ψ' r = m / r * ((m * (1 - (r₀ / rs) ^ 2) - 1) * C * (r / r₀) ^ m - C * (r₀ / r) ^ m) := by
  obtain ⟨A₁, C₁, e₁⟩ := h.exists_powers hβ hm h₀ h₁ le_rfl h₀ h₀
    (fun r hr => Or.inl (Or.inl hr)) fun hr => hr.2.not_gt h₁
  obtain ⟨A₂, C₂, e₂⟩ := h.exists_powers hβ hm h₀ h₁ h₀.le h₁ h₀
    (fun r hr => Or.inl (Or.inr hr)) fun hr => hr.2.false
  obtain ⟨K, hK⟩ := h.bounded
  obtain rfl : C₁ = 0 := coeff_eq_zero_of_bounded hm h₀ fun r hr => (e₁ r hr).1 ▸ hK r hr
  obtain ⟨q1, p1⟩ := tendsto_of_eq_powers h₀ nhdsWithin_le_nhds h.step.1
    (mem_of_superset (Ioo_mem_nhdsLT h₀) e₁)
  obtain ⟨q2, p2⟩ := tendsto_of_eq_powers h₀ nhdsWithin_le_nhds h.step.2
    (mem_of_superset (Ioo_mem_nhdsGT h₁) e₂)
  obtain ⟨l₁, l₂, s1, s2, s3⟩ := h.step'
  have hF : steppedWaveNumber β m r₀ rs r₀ = m * β * (1 - (r₀ / rs) ^ 2) := by
    rw [steppedWaveNumber, max_self, div_self (by positivity), div_pow]
  rw [hF, tendsto_nhds_unique s1 p1, tendsto_nhds_unique s2 p2, q1] at s3
  rw [q1] at q2
  simp only [div_self h₀.ne', one_pow, mul_one, add_zero, sub_zero] at q2 s3
  have hA : A₂ = (m * (1 - (r₀ / rs) ^ 2) - 1) * C₂ := by
    have k2 : m * β * ((1 - (r₀ / rs) ^ 2) * (m * A₁) - 2 * A₁ -
        (1 - (r₀ / rs) ^ 2) * (m * (A₂ - C₂))) = 0 := by
      have k5 : r₀ * (m / r₀) = m := mul_div_cancel₀ _ h₀.ne'
      linear_combination s3 -
        m * β * (1 - (r₀ / rs) ^ 2) * (A₁ - (A₂ - C₂)) * k5
    have k3 := (mul_eq_zero.mp k2).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hm) hβ)
    rw [q2] at k3
    linear_combination -k3 / 2
  exact ⟨C₂, hA ▸ e₂⟩

/-- The solution between the resonant surface and the wall, where it is zero. -/
private lemma exists_powers_outside (h : IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'') (hβ : β ≠ 0)
    (hm : m ≠ 0) (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b) :
    ∃ A : ℝ, ∀ r ∈ Ioo rs b, ψ r = A * (r / b) ^ m + -A * (b / r) ^ m ∧
      ψ' r = m / r * (A * (r / b) ^ m - -A * (b / r) ^ m) := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  obtain ⟨A, C, e⟩ := h.exists_powers hβ hm h₀ h₁ hs.le h₂ hb (fun r hr => Or.inr hr)
    fun hr => hr.1.false
  have q := (tendsto_of_eq_powers hb nhdsWithin_le_nhds h.wall
    (mem_of_superset (Ioo_mem_nhdsLT h₂) e)).1
  simp only [div_self hb.ne', one_pow, mul_one] at q
  obtain rfl : C = -A := by linarith
  exact ⟨A, e⟩

/-- At the resonant surface the derivative of every outer solution has limits on both sides. Their
difference is `Δ' ψ(r_s)`. -/
lemma exists_jump (h : IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'') (hβ : β ≠ 0) (hm : 2 ≤ m)
    (h₀ : 0 < r₀) (h₁ : r₀ < rs) (h₂ : rs < b) :
    ∃ l₁ l₂, Tendsto ψ' (𝓝[<] rs) (𝓝 l₁) ∧ Tendsto ψ' (𝓝[>] rs) (𝓝 l₂) ∧
      l₂ - l₁ = steppedTearingIndex m r₀ rs b * ψ rs := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  have hm0 : m ≠ 0 := by omega
  -- The solution on both sides of the resonant surface and its limits there.
  obtain ⟨C, e₂⟩ := h.exists_powers_middle hβ hm0 h₀ h₁
  obtain ⟨A, e₃⟩ := h.exists_powers_outside hβ hm0 h₀ h₁ h₂
  obtain ⟨q3, p3⟩ := tendsto_of_eq_powers hs nhdsWithin_le_nhds h.resonant.1
    (mem_of_superset (Ioo_mem_nhdsLT h₁) e₂)
  obtain ⟨q4, p4⟩ := tendsto_of_eq_powers hs nhdsWithin_le_nhds h.resonant.2
    (mem_of_superset (Ioo_mem_nhdsGT h₂) e₃)
  refine ⟨_, _, p3, p4, ?_⟩
  have hD := tearingDenominator_pos hm (div_pos h₀ hs) ((div_lt_one hs).mpr h₁)
  have hw : 0 < 1 - (rs / b) ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr h₂) (by omega))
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
  rw [inv_pow] at q3 q4
  have key := jump_algebra (M := m / rs) (pow_pos hx0 m) (pow_pos hy0 m) hD' hw' q3 q4
  rw [inv_pow, inv_pow, key, steppedTearingIndex, hxy, mul_pow, pow_mul', pow_mul',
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

/-- The function that is equal to `f` up to `x`, to `g` between `x` and `y`, and to `h` beyond
`y`. -/
private noncomputable def threePiece (x y : ℝ) (f g h : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ x then f r else if r ≤ y then g r else h r

/-- The values of the function in the three regions. -/
private lemma threePiece_eq {x y : ℝ} (hxy : x < y) (f g h : ℝ → ℝ) :
    (∀ r ≤ x, threePiece x y f g h r = f r) ∧ (∀ r ∈ Ioc x y, threePiece x y f g h r = g r) ∧
      ∀ r, y < r → threePiece x y f g h r = h r :=
  ⟨fun _ hr => ite_eq_left hr,
    fun _ hr => (ite_eq_right (not_le.mpr hr.1)).trans (ite_eq_left hr.2),
    fun _ hr => (ite_eq_right (not_le.mpr (hxy.trans hr))).trans (ite_eq_right (not_le.mpr hr))⟩

/-- The derivative of the function in the open regions. -/
private lemma hasDerivAt_threePiece {x y z : ℝ} (hxy : x < y) {f g h f' g' h' : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo 0 x, HasDerivAt f (f' r) r) (hg : ∀ r ∈ Ioo x y, HasDerivAt g (g' r) r)
    (hh : ∀ r ∈ Ioo y z, HasDerivAt h (h' r) r) :
    ∀ r ∈ Ioo 0 x ∪ Ioo x y ∪ Ioo y z,
      HasDerivAt (threePiece x y f g h) (threePiece x y f' g' h' r) r := by
  obtain ⟨v1, v2, v3⟩ := threePiece_eq hxy f g h
  obtain ⟨v1', v2', v3'⟩ := threePiece_eq hxy f' g' h'
  rintro r ((hr | hr) | hr)
  · rw [v1' r hr.2.le]
    exact (hf r hr).congr_of_eventuallyEq ((gt_mem_nhds hr.2).mono fun t ht => v1 t (le_of_lt ht))
  · rw [v2' r ⟨hr.1, hr.2.le⟩]
    exact (hg r hr).congr_of_eventuallyEq
      (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun t ht => v2 t ⟨ht.1, ht.2.le⟩)
  · rw [v3' r hr.1]
    exact (hh r hr).congr_of_eventuallyEq ((lt_mem_nhds hr.1).mono v3)

/-- The limits of the function on both sides of the two boundaries. -/
private lemma tendsto_threePiece {x y : ℝ} (hxy : x < y) {f g h : ℝ → ℝ} (hf : ContinuousAt f x)
    (hgx : ContinuousAt g x) (hgy : ContinuousAt g y) (hh : ContinuousAt h y) :
    Tendsto (threePiece x y f g h) (𝓝[<] x) (𝓝 (f x)) ∧
      Tendsto (threePiece x y f g h) (𝓝[>] x) (𝓝 (g x)) ∧
      Tendsto (threePiece x y f g h) (𝓝[<] y) (𝓝 (g y)) ∧
      Tendsto (threePiece x y f g h) (𝓝[>] y) (𝓝 (h y)) := by
  obtain ⟨v1, v2, v3⟩ := threePiece_eq hxy f g h
  refine ⟨(hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
    (hgx.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
    (hgy.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
    (hh.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using (v1 r (le_of_lt hr)).symm
  · filter_upwards [Ioo_mem_nhdsGT hxy] with r hr using (v2 r ⟨hr.1, hr.2.le⟩).symm
  · filter_upwards [Ioo_mem_nhdsLT hxy] with r hr using (v2 r ⟨hr.1, hr.2.le⟩).symm
  · filter_upwards [self_mem_nhdsWithin] with r hr using (v3 r hr).symm

/-- Between the resonant surface and the wall there is a solution with a given value at the resonant
surface that is zero at the wall. -/
private lemma exists_wall_coeff (h₀ : 0 < rs) (h₂ : 0 < b)
    (hw : 0 < 1 - (rs / b) ^ (2 * m)) (p : ℝ) :
    ∃ A : ℝ, A * (rs / b) ^ m + -A * (b / rs) ^ m = p := by
  refine ⟨-(p * (rs / b) ^ m) / (1 - (rs / b) ^ (2 * m)), ?_⟩
  have e1 : (b / rs) ^ m = ((rs / b) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
  have hY : 0 < (rs / b) ^ m := by positivity
  rw [pow_mul'] at hw ⊢
  rw [e1]
  generalize (rs / b) ^ m = Y at *
  field_simp
  ring

/-- The value at the resonant surface of the solution with the coefficients `μ` and `1` is
positive. -/
private lemma resonant_value_pos {μ : ℝ} (h₀ : 0 < r₀) (hs : 0 < rs)
    (hD : 0 < μ + (r₀ / rs) ^ (2 * m)) : 0 < μ * (rs / r₀) ^ m + 1 * (r₀ / rs) ^ m := by
  have e1 : (rs / r₀) ^ m = ((r₀ / rs) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
  have hX : 0 < (r₀ / rs) ^ m := by positivity
  rw [pow_mul'] at hD
  have e2 : μ * (rs / r₀) ^ m + 1 * (r₀ / rs) ^ m =
      (μ + ((r₀ / rs) ^ m) ^ 2) / (r₀ / rs) ^ m := by
    rw [e1]
    field_simp
  rw [e2]
  exact div_pos hD hX

/-- The function with the coefficients `A₁` inside the step, `A₂` and `C₂` up to the resonant
surface, and `A₃` and `-A₃` up to the wall is an outer solution if it is continuous and if its
derivative has the jump that the step of the current requires. -/
private lemma isSteppedOuterSolution_threePiece (β : ℝ) (hm : m ≠ 0) (h₀ : 0 < r₀) (h₁ : r₀ < rs)
    (h₂ : rs < b) {A₁ A₂ C₂ A₃ : ℝ} (hA₁ : A₁ = A₂ + C₂)
    (hstep : m * (1 - (r₀ / rs) ^ 2) * C₂ = A₁)
    (hA₃ : A₃ * (rs / b) ^ m + -A₃ * (b / rs) ^ m = A₂ * (rs / r₀) ^ m + C₂ * (r₀ / rs) ^ m) :
    ∃ ψ ψ' ψ'' : ℝ → ℝ, IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'' ∧
      ψ rs = A₂ * (rs / r₀) ^ m + C₂ * (r₀ / rs) ^ m := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  set P : ℝ → ℝ → ℝ → ℝ → ℝ := fun A C ρ r => A * (r / ρ) ^ m + C * (ρ / r) ^ m with hP
  set Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun A C ρ r => m / r * (A * (r / ρ) ^ m - C * (ρ / r) ^ m) with hQ
  have hc (A C ρ : ℝ) {r : ℝ} (hr : 0 < r) : ContinuousAt (P A C ρ) r ∧ ContinuousAt (Q A C ρ) r :=
    tendsto_powers hr (𝓝 r) le_rfl
  have hd (A C : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) := hasDerivAt_powers hm A C hρ hr
  set ψ := threePiece r₀ rs (P A₁ 0 r₀) (P A₂ C₂ r₀) (P A₃ (-A₃) b)
  set ψ' := threePiece r₀ rs (Q A₁ 0 r₀) (Q A₂ C₂ r₀) (Q A₃ (-A₃) b)
  obtain ⟨v1, v2, v3⟩ := threePiece_eq h₁ (P A₁ 0 r₀) (P A₂ C₂ r₀) (P A₃ (-A₃) b)
  obtain ⟨t1, t2, t3, t4⟩ := tendsto_threePiece h₁ (hc A₁ 0 r₀ h₀).1 (hc A₂ C₂ r₀ h₀).1
    (hc A₂ C₂ r₀ hs).1 (hc A₃ (-A₃) b hs).1
  obtain ⟨t1', t2', -, -⟩ := tendsto_threePiece h₁ (hc A₁ 0 r₀ h₀).2 (hc A₂ C₂ r₀ h₀).2
    (hc A₂ C₂ r₀ hs).2 (hc A₃ (-A₃) b hs).2
  have w₁ : P A₁ 0 r₀ r₀ = A₁ := by simp [hP, div_self h₀.ne']
  have w₀ : ψ r₀ = A₁ := (v1 r₀ le_rfl).trans w₁
  have w₂ : P A₂ C₂ r₀ r₀ = A₁ := by simp [hP, div_self h₀.ne', hA₁]
  have hrs : ψ rs = P A₂ C₂ r₀ rs := v2 rs ⟨h₁, le_rfl⟩
  refine ⟨ψ, ψ', fun r => -ψ' r / r + (m : ℝ) ^ 2 * ψ r / r ^ 2,
    ⟨hasDerivAt_threePiece h₁ (fun r hr => (hd A₁ 0 h₀ hr.1).1)
      (fun r hr => (hd A₂ C₂ h₀ (h₀.trans hr.1)).1) fun r hr => (hd A₃ (-A₃) hb (hs.trans hr.1)).1,
    fun r hr => (hasDerivAt_threePiece h₁ (fun r hr => (hd A₁ 0 h₀ hr.1).2)
      (fun r hr => (hd A₂ C₂ h₀ (h₀.trans hr.1)).2) (fun r hr => (hd A₃ (-A₃) hb
        (hs.trans hr.1)).2) r hr).congr_deriv ?_, fun r hr => by ring, ⟨|A₁|, fun r hr => ?_⟩,
      ⟨?_, ?_⟩, ⟨_, _, t1', t2', ?_⟩, ⟨hrs ▸ t3, ?_⟩, ?_⟩, hrs⟩
  · simp only [ψ, ψ', threePiece]
    split_ifs <;> rfl
  · have hr0 : 0 < r := hr.1
    rw [show ψ r = P A₁ 0 r₀ r from v1 r hr.2.le]
    simp only [hP, zero_mul, add_zero]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r / r₀) ^ m)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (by positivity) ((div_le_one h₀).mpr hr.2.le))
  · rwa [w₀, ← w₁]
  · rwa [w₀, ← w₂]
  · rw [w₀, steppedWaveNumber, max_self, div_self (by positivity), ← div_pow]
    simp only [hQ, div_self h₀.ne', one_pow, mul_one, sub_zero]
    have k5 : r₀ * (m / r₀) = m := mul_div_cancel₀ _ h₀.ne'
    linear_combination (m * β * (1 - (r₀ / rs) ^ 2)) * (A₁ - (A₂ - C₂)) * k5 +
      m ^ 2 * β * (1 - (r₀ / rs) ^ 2) * hA₁ + 2 * m * β * hstep
  · rw [hrs, show P A₂ C₂ r₀ rs = P A₃ (-A₃) b rs from hA₃.symm]
    exact t4
  · have h := ((hc A₃ (-A₃) b hb).1.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio b))).congr'
        (mem_of_superset (Ioo_mem_nhdsLT h₂) fun r hr => (v3 r hr.1).symm)
    rwa [show P A₃ (-A₃) b b = 0 by simp [hP, div_self hb.ne']] at h

/-- For `m ≥ 2` the stepped current has an outer solution that does not vanish at the resonant
surface. -/
lemma exists_isSteppedOuterSolution (β : ℝ) (hm : 2 ≤ m) (h₀ : 0 < r₀) (h₁ : r₀ < rs)
    (h₂ : rs < b) :
    ∃ ψ ψ' ψ'' : ℝ → ℝ, IsSteppedOuterSolution β m r₀ rs b ψ ψ' ψ'' ∧ ψ rs ≠ 0 := by
  have hs : 0 < rs := h₀.trans h₁
  have hb : 0 < b := hs.trans h₂
  have hD := tearingDenominator_pos hm (div_pos h₀ hs) ((div_lt_one hs).mpr h₁)
  have hw : 0 < 1 - (rs / b) ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr h₂) (by omega))
  obtain ⟨A₃, hA₃⟩ := exists_wall_coeff hs hb hw
    ((m * (1 - (r₀ / rs) ^ 2) - 1) * (rs / r₀) ^ m + 1 * (r₀ / rs) ^ m)
  obtain ⟨ψ, ψ', ψ'', h, hrs⟩ := isSteppedOuterSolution_threePiece β (by omega) h₀ h₁ h₂ rfl
    (by ring) hA₃
  exact ⟨ψ, ψ', ψ'', h, hrs ▸ (resonant_value_pos h₀ hs hD).ne'⟩

end Plasma
