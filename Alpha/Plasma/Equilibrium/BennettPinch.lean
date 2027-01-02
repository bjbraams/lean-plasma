/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.CylindricalPinch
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
`T` of the electron and ion temperatures, in units of energy. The column is a static equilibrium in
all of space if and only if `B₀² = μ₀ n₀ T / 2`. The total current `I` and the number `N` of ions
per unit length then satisfy `μ₀ I² = 8 π N T`.

The Bennett relation holds for every profile of the pressure. The general statement is
`Plasma.IsCylindricalField.bennett_relation`. Nothing is claimed here about the stability of the
column.

## ii. Key results

- `Plasma.BennettPinch` : The parameters of the column.
- `Plasma.BennettPinch.isStaticEquilibrium_iff` : The condition for a static equilibrium.
- `Plasma.BennettPinch.current_sq` : The relation between current and line density.
- `Plasma.BennettPinch.integral_density`, `Plasma.BennettPinch.integral_density_sq` : The integrals
  of the density and of its square over the cross section.
- `Plasma.BennettPinch.fusionPower_per_length` : The fusion power per unit length.
- `Plasma.BennettPinch.fusionFraction` : The fraction of the fusion power within a given radius.

## iii. Table of contents

- A. The profiles
- B. The balance of forces
- C. Integrals over the cross section
- D. The fusion power

## iv. References

* W. H. Bennett, Magnetically self-focussing streams. [ref: bennett_1934]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 46, for the Bennett
  pinch condition in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism Filter FluidDynamics MeasureTheory Set Space Topology

/-- The parameters of a Bennett pinch. -/
structure BennettPinch where
  /-- The ion density on the axis. -/
  n₀ : ℝ
  /-- The radius of the column. -/
  a : ℝ
  /-- The amplitude of the magnetic field, the value at the radius `a`. -/
  B₀ : ℝ
  /-- The sum of the electron and ion temperatures in units of energy. -/
  T : ℝ
  /-- The density on the axis is positive. -/
  n₀_pos : 0 < n₀
  /-- The radius is positive. -/
  a_pos : 0 < a

namespace BennettPinch

variable (P : BennettPinch)

/-!

## A. The profiles

-/

/-- The ion density at the radius `r`. -/
noncomputable def density (r : ℝ) : ℝ := P.n₀ / (1 + (r / P.a) ^ 2) ^ 2

/-- The magnetic field in space. -/
noncomputable def magneticField : Space → EuclideanSpace ℝ (Fin 3) :=
  pinchField (fun s => 2 * P.B₀ / P.a / (1 + s / P.a ^ 2)) 0

/-- The pressure `n T` in space. -/
noncomputable def pressure (x : Space) : ℝ := P.n₀ * P.T / (1 + (x 0 ^ 2 + x 1 ^ 2) / P.a ^ 2) ^ 2

/-- The azimuthal magnetic field at the radius `r`. -/
noncomputable def azimuthalField (r : ℝ) : ℝ := 2 * P.B₀ * (r / P.a) / (1 + (r / P.a) ^ 2)

/-- The current `2 π r B / μ₀` within the radius `r`. -/
noncomputable def enclosedCurrent (𝓕 : FreeSpace) (r : ℝ) : ℝ :=
  2 * Real.pi * r * P.azimuthalField r / 𝓕.μ₀

/-- The magnetic field in space has only the azimuthal component `azimuthalField`. -/
lemma isCylindricalField_magneticField :
    IsCylindricalField P.magneticField P.azimuthalField 0 := by
  have h : P.azimuthalField = fun R => R * (2 * P.B₀ / P.a / (1 + R ^ 2 / P.a ^ 2)) := by
    funext R
    rw [azimuthalField, div_pow]
    ring
  rw [h]
  exact isCylindricalField_pinchField _ _

/-- The pressure is the product of the density and the temperature `T`. -/
lemma pressure_cylindricalPoint (R φ Z : ℝ) :
    P.pressure (cylindricalPoint R φ Z) = P.density R * P.T := by
  rw [pressure, sq_add_sq_cylindricalPoint, density, div_pow]
  ring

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

/-- The Bennett pinch is a static equilibrium in all of space if and only if
`B₀² = μ₀ n₀ T / 2`. -/
lemma isStaticEquilibrium_iff (𝓕 : FreeSpace) :
    IsStaticEquilibrium 𝓕 P.magneticField (fun x => 𝓕.μ₀⁻¹ • (∇ ⨯ P.magneticField) x) P.pressure ↔
      P.B₀ ^ 2 = 𝓕.μ₀ * P.n₀ * P.T / 2 := by
  have ha := P.a_pos.ne'
  have hD {s : ℝ} (hs : 0 ≤ s) : 1 + s / P.a ^ 2 ≠ 0 := by positivity
  have h1 (s : ℝ) : HasDerivAt (fun s => 1 + s / P.a ^ 2) (1 / P.a ^ 2) s :=
    ((hasDerivAt_id s).div_const _).const_add 1
  have hf {s : ℝ} (hs : 0 ≤ s) := (hasDerivAt_const s (2 * P.B₀ / P.a)).fun_div (h1 s) (hD hs)
  have hq {s : ℝ} (hs : 0 ≤ s) := (hasDerivAt_const s (P.n₀ * P.T)).fun_div ((h1 s).fun_pow 2)
    (pow_ne_zero 2 (hD hs))
  have h2 (s : ℝ) (hs : 0 < s) : (0 : ℝ → ℝ) s * _root_.deriv (0 : ℝ → ℝ) s +
      2 * P.B₀ / P.a / (1 + s / P.a ^ 2) * (2 * P.B₀ / P.a / (1 + s / P.a ^ 2) +
        s * _root_.deriv (fun s => 2 * P.B₀ / P.a / (1 + s / P.a ^ 2)) s) =
          -(𝓕.μ₀ * _root_.deriv (fun s => P.n₀ * P.T / (1 + s / P.a ^ 2) ^ 2) s) ↔
      P.B₀ ^ 2 = 𝓕.μ₀ * P.n₀ * P.T / 2 := by
    have h3 := hD hs.le
    rw [(hf hs.le).deriv, (hq hs.le).deriv, ← sub_eq_zero, ← sub_eq_zero (a := P.B₀ ^ 2)]
    have h4 : (0 : ℝ → ℝ) s * _root_.deriv (0 : ℝ → ℝ) s +
        2 * P.B₀ / P.a / (1 + s / P.a ^ 2) * (2 * P.B₀ / P.a / (1 + s / P.a ^ 2) +
          s * ((0 * (1 + s / P.a ^ 2) - 2 * P.B₀ / P.a * (1 / P.a ^ 2)) /
            (1 + s / P.a ^ 2) ^ 2)) - -(𝓕.μ₀ * ((0 * (1 + s / P.a ^ 2) ^ 2 - P.n₀ * P.T *
              ((2 : ℕ) * (1 + s / P.a ^ 2) ^ (2 - 1) * (1 / P.a ^ 2))) /
                ((1 + s / P.a ^ 2) ^ 2) ^ 2)) =
        4 / (P.a ^ 2 * (1 + s / P.a ^ 2) ^ 3) * (P.B₀ ^ 2 - 𝓕.μ₀ * P.n₀ * P.T / 2) := by
      obtain ⟨y, rfl⟩ : ∃ y, s = P.a ^ 2 * y := ⟨s / P.a ^ 2, by field_simp⟩
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)] at h3 ⊢
      simp only [Pi.zero_apply, zero_mul, zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      ring
    rw [h4, mul_eq_zero, or_iff_right]
    exact div_ne_zero four_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 h3))
  have h5 := isStaticEquilibrium_pinchField_iff 𝓕 (h := 0)
    (fun s hs => (hf hs).differentiableAt) (fun s _ => differentiableAt_const 0)
      fun s hs => (hq hs).differentiableAt
  exact h5.trans ⟨fun h => (h2 1 one_pos).mp (h 1 one_pos), fun h s hs => (h2 s hs).mpr h⟩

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
lemma tendsto_enclosedCurrent (𝓕 : FreeSpace) :
    Tendsto (P.enclosedCurrent 𝓕) atTop (𝓝 (4 * Real.pi * P.a * P.B₀ / 𝓕.μ₀)) := by
  have ha := P.a_pos.ne'
  have hlim : Tendsto (fun r => (1 + (r / P.a) ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const P.a_pos))).inv_tendsto_atTop
  have h := (hlim.const_sub 1).const_mul (4 * Real.pi * P.a * P.B₀ / 𝓕.μ₀)
  rw [sub_zero, mul_one] at h
  refine h.congr fun r => ?_
  have hD := (P.one_add_pos r).ne'
  rw [enclosedCurrent, azimuthalField]
  have h1 : 1 - (1 + (r / P.a) ^ 2)⁻¹ = (r / P.a) ^ 2 / (1 + (r / P.a) ^ 2) := by
    rw [eq_div_iff hD, sub_mul, inv_mul_cancel₀ hD]
    ring
  rw [h1]
  field_simp
  ring

/-- The Bennett relation `μ₀ I² = 8 π N T` between the total current `I`, the number `N` of ions per
unit length and the sum `T` of the electron and ion temperatures in units of energy. -/
lemma current_sq {𝓕 : FreeSpace} {I : ℝ} (heq : IsStaticEquilibrium 𝓕 P.magneticField
    (fun x => 𝓕.μ₀⁻¹ • (∇ ⨯ P.magneticField) x) P.pressure)
    (hI : Tendsto (P.enclosedCurrent 𝓕) atTop (𝓝 I)) :
    𝓕.μ₀ * I ^ 2 = 8 * Real.pi * (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r) * P.T := by
  have hμ := 𝓕.μ₀_ne_zero
  have hbal := (P.isStaticEquilibrium_iff 𝓕).mp heq
  rw [tendsto_nhds_unique hI (P.tendsto_enclosedCurrent 𝓕), integral_density]
  rw [div_pow, mul_pow _ P.B₀, hbal]
  field_simp
  ring

/-!

## D. The fusion power

-/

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
lemma fusionFraction (b : ℝ) :
    (∫ r in (0 : ℝ)..b, 2 * Real.pi * r * P.density r ^ 2) /
      (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * P.density r ^ 2) =
        1 - ((1 + (b / P.a) ^ 2) ^ 3)⁻¹ := by
  have h := P.integral_profile 2 b
  have h1 : (fun r : ℝ => 2 * Real.pi * r * P.density r ^ 2) = fun r =>
      2 * Real.pi * r / (1 + (r / P.a) ^ 2) ^ (2 + 2) * P.n₀ ^ 2 := by
    funext r
    rw [density, div_pow, ← pow_mul]
    ring
  have hn := P.n₀_pos.ne'
  have := P.a_pos.ne'
  rw [integral_density_sq, h1, intervalIntegral.integral_mul_const, h]
  push_cast
  field_simp
  ring

end BennettPinch

end Plasma
