/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The Bennett pinch

A plasma column with uniform temperatures that its own magnetic field confines.

## i. Overview

A cylindrical plasma column with an axial current is held together by its own azimuthal magnetic
field. The Bennett equilibrium has the ion density `n₀ / (1 + r²/a²)²`, uniform temperatures and the
magnetic field `2 B₀ (r/a) / (1 + r²/a²)`. The pressure is the product of the density and the sum
`T` of the electron and ion temperatures, in units of energy. The radial balance of forces requires
`B₀² = μ₀ n₀ T / 2`. The total current `I` and the number `N` of ions per unit length then
satisfy `μ₀ I² = 8 π N T`.

The fusion power per unit length of the column is an integral of the square of the density. Most of
it comes from within a few radii `a`, although the density extends to infinity. Nothing is claimed
here about the stability of the column.

## ii. Key results

- `Plasma.BennettPinch` : The parameters of the column.
- `Plasma.BennettPinch.force_balance_iff` : The radial balance of forces.
- `Plasma.BennettPinch.bennett_relation` : The relation between current and line density.
- `Plasma.BennettPinch.integral_density`, `Plasma.BennettPinch.integral_density_sq` : The integrals
  of the density and of its square over the cross section.
- `Plasma.BennettPinch.fusionPower_per_length` : The fusion power per unit length.
- `Plasma.BennettPinch.fusionFraction` : The fraction of the fusion power within a given radius.

## iii. Table of contents

- A. The profiles
- B. The balance of forces
- C. Integrals over the cross section

## iv. References

* W. H. Bennett, Magnetically self-focussing streams. [ref: bennett_1934]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 46, for the Bennett
  pinch condition in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Filter MeasureTheory Set Topology

/-- The parameters of a Bennett pinch. -/
structure BennettPinch where
  /-- The ion density on the axis. -/
  n₀ : ℝ
  /-- The radius of the column. -/
  a : ℝ
  /-- The amplitude of the magnetic field, the value at the radius `a`. -/
  B₀ : ℝ
  /-- The radius is positive. -/
  a_pos : 0 < a

namespace BennettPinch

variable (P : BennettPinch)

/-!

## A. The profiles

-/

/-- The ion density at the radius `r`. -/
noncomputable def density (r : ℝ) : ℝ := P.n₀ / (1 + (r / P.a) ^ 2) ^ 2

/-- The azimuthal magnetic field at the radius `r`. -/
noncomputable def magneticField (r : ℝ) : ℝ := 2 * P.B₀ * (r / P.a) / (1 + (r / P.a) ^ 2)

/-- The current `2 π r B / μ₀` within the radius `r`. -/
noncomputable def enclosedCurrent (μ₀ r : ℝ) : ℝ := 2 * Real.pi * r * P.magneticField r / μ₀

/-- The number `1 + (r / a)²` is positive. -/
private lemma one_add_pos (r : ℝ) : 0 < 1 + (r / P.a) ^ 2 := by positivity

/-- The derivative of `1 + (r / a)²` is `2 r / a²`. -/
private lemma hasDerivAt_one_add (r : ℝ) :
    HasDerivAt (fun r => 1 + (r / P.a) ^ 2) (2 * r / P.a ^ 2) r := by
  refine ((((hasDerivAt_id r).div_const P.a).fun_pow 2).const_add 1).congr_deriv ?_
  have := P.a_pos.ne'
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-!

## B. The balance of forces

-/

/-- The derivative of the density. -/
lemma hasDerivAt_density (r : ℝ) :
    HasDerivAt P.density (-(4 * P.n₀ * r) / (P.a ^ 2 * (1 + (r / P.a) ^ 2) ^ 3)) r := by
  have h := (P.one_add_pos r).ne'
  refine ((hasDerivAt_const r P.n₀).fun_div ((P.hasDerivAt_one_add r).fun_pow 2)
    (pow_ne_zero 2 h)).congr_deriv ?_
  have := P.a_pos.ne'
  generalize 1 + (r / P.a) ^ 2 = D at *
  push_cast
  field_simp
  ring

/-- The radial balance of forces for the pressure `n T` at the radius `r > 0`. The gradient of the
sum of the pressure and the magnetic pressure balances the tension `B² / (μ₀ r)` of the magnetic
field lines if and only if `B₀² = μ₀ n₀ T / 2`. -/
lemma force_balance_iff {μ₀ T r : ℝ} (hμ : μ₀ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun r => P.density r * T + P.magneticField r ^ 2 / (2 * μ₀))
      (-(P.magneticField r ^ 2 / (μ₀ * r))) r ↔ P.B₀ ^ 2 = μ₀ * P.n₀ * T / 2 := by
  have ha := P.a_pos.ne'
  have hD := (P.one_add_pos r).ne'
  have hB : HasDerivAt P.magneticField
      (2 * P.B₀ / P.a * (1 - (r / P.a) ^ 2) / (1 + (r / P.a) ^ 2) ^ 2) r := by
    have h1 : HasDerivAt (fun r => 2 * P.B₀ * (r / P.a)) (2 * P.B₀ / P.a) r := by
      refine (((hasDerivAt_id r).div_const P.a).const_mul (2 * P.B₀)).congr_deriv ?_
      ring
    refine (h1.fun_div (P.hasDerivAt_one_add r) hD).congr_deriv ?_
    field_simp
    ring
  have h := ((P.hasDerivAt_density r).mul_const T).fun_add ((hB.fun_pow 2).div_const (2 * μ₀))
  have hiff : HasDerivAt (fun r => P.density r * T + P.magneticField r ^ 2 / (2 * μ₀))
      (-(P.magneticField r ^ 2 / (μ₀ * r))) r ↔
      -(4 * P.n₀ * r) / (P.a ^ 2 * (1 + (r / P.a) ^ 2) ^ 3) * T +
        (2 : ℕ) * P.magneticField r ^ (2 - 1) *
          (2 * P.B₀ / P.a * (1 - (r / P.a) ^ 2) / (1 + (r / P.a) ^ 2) ^ 2) / (2 * μ₀) =
        -(P.magneticField r ^ 2 / (μ₀ * r)) :=
    ⟨fun h' => h.unique h', fun h' => h.congr_deriv h'⟩
  have hdiff : -(4 * P.n₀ * r) / (P.a ^ 2 * (1 + (r / P.a) ^ 2) ^ 3) * T +
        (2 : ℕ) * P.magneticField r ^ (2 - 1) *
          (2 * P.B₀ / P.a * (1 - (r / P.a) ^ 2) / (1 + (r / P.a) ^ 2) ^ 2) / (2 * μ₀) +
        P.magneticField r ^ 2 / (μ₀ * r) =
      8 * r / (μ₀ * P.a ^ 2 * (1 + (r / P.a) ^ 2) ^ 3) * (P.B₀ ^ 2 - μ₀ * P.n₀ * T / 2) := by
    simp only [magneticField, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    obtain ⟨x, rfl⟩ : ∃ x, r = P.a * x := ⟨r / P.a, by field_simp⟩
    rw [mul_div_cancel_left₀ _ ha] at hD ⊢
    have hx : x ≠ 0 := right_ne_zero_of_mul hr
    field_simp
    ring
  rw [hiff, ← add_eq_zero_iff_eq_neg, hdiff, mul_eq_zero, or_iff_right (by positivity),
    sub_eq_zero]

/-!

## C. Integrals over the cross section

-/

/-- The integral of `2 π r` times a power of `(1 + r² / a²)⁻¹` from `0` to `b`. -/
private lemma hasDerivAt_primitive (k : ℕ) (r : ℝ) :
    HasDerivAt (fun r => -(Real.pi * P.a ^ 2 / (k + 1)) / (1 + (r / P.a) ^ 2) ^ (k + 1))
      (2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (k + 2)) r := by
  have h := (P.one_add_pos r).ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  refine ((hasDerivAt_const r (-(Real.pi * P.a ^ 2 / (k + 1)))).fun_div
    ((P.hasDerivAt_one_add r).fun_pow (k + 1)) (pow_ne_zero _ h)).congr_deriv ?_
  have := P.a_pos.ne'
  generalize 1 + (r / P.a) ^ 2 = D at *
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- The integral of `(1 + (r / a)²) ^ (-(k + 2))` over a disk of radius `b`. -/
private lemma integral_profile (k : ℕ) (b : ℝ) :
    ∫ r in (0 : ℝ)..b, 2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (k + 2) =
      Real.pi * P.a ^ 2 / (k + 1) * (1 - ((1 + (b / P.a) ^ 2) ^ (k + 1))⁻¹) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => P.hasDerivAt_primitive k r)]
  · simp only [zero_div, zero_pow two_ne_zero, add_zero, one_pow, div_one]
    ring
  · refine Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop)
      fun r => ?_) _ _
    exact pow_ne_zero _ (P.one_add_pos r).ne'

/-- The integral of `(1 + (r / a)²) ^ (-(k + 2))` over the plane is `π a² / (k + 1)`. -/
private lemma integral_profile_Ioi (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (k + 2) =
      Real.pi * P.a ^ 2 / (k + 1) := by
  have hlim : Tendsto (fun r => -(Real.pi * P.a ^ 2 / (k + 1)) / (1 + (r / P.a) ^ 2) ^ (k + 1))
      atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ _
    refine (tendsto_pow_atTop k.succ_ne_zero).comp (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const P.a_pos)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ => P.hasDerivAt_primitive k r) (fun r hr => ?_) hlim]
  · simp only [zero_div, zero_pow two_ne_zero, add_zero, one_pow, div_one]
    ring
  · have : 0 < r := hr
    have := Real.pi_pos
    positivity

/-- The number `N = π a² n₀` of ions per unit length of the column. -/
lemma integral_density :
    ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r = Real.pi * P.a ^ 2 * P.n₀ := by
  have h := P.integral_profile_Ioi 0
  simp only [density]
  have h1 : (fun r : ℝ => 2 * Real.pi * r * (P.n₀ / (1 + (r / P.a) ^ 2) ^ 2)) = fun r =>
      2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (0 + 2) * P.n₀ := by
    funext r
    ring
  rw [h1, integral_mul_const, h]
  simp

/-- The integral of the squared density over the cross section is `π a² n₀² / 3`. -/
lemma integral_density_sq :
    ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r ^ 2 = Real.pi * P.a ^ 2 * P.n₀ ^ 2 / 3 := by
  have h := P.integral_profile_Ioi 2
  simp only [density]
  have h1 : (fun r : ℝ => 2 * Real.pi * r * (P.n₀ / (1 + (r / P.a) ^ 2) ^ 2) ^ 2) = fun r =>
      2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (2 + 2) * P.n₀ ^ 2 := by
    funext r
    rw [div_pow, ← pow_mul]
    ring
  rw [h1, integral_mul_const, h]
  push_cast
  ring

/-- The current within the radius `r` tends to the total current `4 π a B₀ / μ₀`. -/
lemma tendsto_enclosedCurrent (μ₀ : ℝ) :
    Tendsto (P.enclosedCurrent μ₀) atTop (𝓝 (4 * Real.pi * P.a * P.B₀ / μ₀)) := by
  have ha := P.a_pos.ne'
  have hlim : Tendsto (fun r => (1 + (r / P.a) ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const P.a_pos))).inv_tendsto_atTop
  have h := (hlim.const_sub 1).const_mul (4 * Real.pi * P.a * P.B₀ / μ₀)
  rw [sub_zero, mul_one] at h
  refine h.congr fun r => ?_
  have hD := (P.one_add_pos r).ne'
  rw [enclosedCurrent, magneticField]
  have h1 : 1 - (1 + (r / P.a) ^ 2)⁻¹ = (r / P.a) ^ 2 / (1 + (r / P.a) ^ 2) := by
    rw [eq_div_iff hD, sub_mul, inv_mul_cancel₀ hD]
    ring
  rw [h1]
  field_simp
  ring

/-- The Bennett relation `μ₀ I² = 8 π N T` between the total current `I`, the number `N` of ions per
unit length and the sum `T` of the electron and ion temperatures in units of energy. -/
theorem bennett_relation {μ₀ T I : ℝ} (hμ : μ₀ ≠ 0) (hbal : P.B₀ ^ 2 = μ₀ * P.n₀ * T / 2)
    (hI : Tendsto (P.enclosedCurrent μ₀) atTop (𝓝 I)) :
    μ₀ * I ^ 2 = 8 * Real.pi * (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r) * T := by
  rw [tendsto_nhds_unique hI (P.tendsto_enclosedCurrent μ₀), integral_density]
  rw [div_pow, mul_pow _ P.B₀, hbal]
  field_simp
  ring

/-- The fusion power per unit length for equal parts of deuterium and tritium, a uniform reactivity
`S` and the reaction energy `E` is `E S N² / (12 π a²)` in terms of the number `N` of ions per unit
length. -/
lemma fusionPower_per_length (S E : ℝ) :
    ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * (P.density r ^ 2 / 4 * S * E) =
      E * S * (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r) ^ 2 /
        (12 * Real.pi * P.a ^ 2) := by
  have h1 : (fun r : ℝ => 2 * Real.pi * r * (P.density r ^ 2 / 4 * S * E)) = fun r =>
      2 * Real.pi * r * P.density r ^ 2 * (S * E / 4) := by
    funext r
    ring
  have := P.a_pos.ne'
  rw [h1, integral_mul_const, integral_density_sq, integral_density]
  field_simp
  ring

/-- The fraction `1 - (1 + b² / a²)⁻³` of the fusion power comes from within the radius `b`. -/
lemma fusionFraction (hn : P.n₀ ≠ 0) (b : ℝ) :
    (∫ r in (0 : ℝ)..b, 2 * Real.pi * r * P.density r ^ 2) /
      (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r ^ 2) =
        1 - ((1 + (b / P.a) ^ 2) ^ 3)⁻¹ := by
  have h := P.integral_profile 2 b
  have h1 : (fun r : ℝ => 2 * Real.pi * r * P.density r ^ 2) = fun r =>
      2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (2 + 2) * P.n₀ ^ 2 := by
    funext r
    rw [density, div_pow, ← pow_mul]
    ring
  have := P.a_pos.ne'
  rw [integral_density_sq, h1, intervalIntegral.integral_mul_const, h]
  push_cast
  field_simp
  ring

end BennettPinch

end Plasma
