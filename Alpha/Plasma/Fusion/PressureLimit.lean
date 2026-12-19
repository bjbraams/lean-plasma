/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.PlasmaBeta
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-!

# Fusion power at a limited pressure

The temperature that maximizes the fusion power at a given pressure.

## i. Overview

The pressure of a uniform plasma with equal electron and ion density `n` and common temperature `T`
in units of energy is `p = 2 n T`. The fusion power density of an equimolar mixture,
`n² S(T) E / 4` with reactivity `S` and reaction energy `E`, is `p² E S(T) / (16 T²)`. At fixed
pressure it is largest at the temperature that maximizes `S(T) / T²`. This temperature is at
most the one that maximizes `S`.

A confined plasma has a limited ratio `β` of the pressure to the magnetic pressure. The power
density then is at most proportional to `β² B⁴`, at fixed temperature and composition. Empirical
limits for a tokamak with current `I`, minor radius `a` and magnetic field `B` are the Troyon limit
`β ≤ β_N I / (a B)` and the Greenwald limit `n ≤ C I / (π a²)`. Their coefficients are
data with units and a domain of calibration. The results here only state the consequences.

## ii. Key results

- `Plasma.fusionPowerDensity_eq_pressure` : The power density at fixed pressure.
- `Plasma.optimal_temperature_le` : The optimal temperatures at fixed pressure and fixed density.
- `Plasma.fusionPowerDensity_eq_beta` : The proportionality with `β² B⁴`.
- `Plasma.fusionPowerDensity_le_of_troyon` : The consequence of a beta limit for a tokamak.

## iii. Table of contents

- A. Fixed pressure
- B. The limit on beta
- C. Empirical limits for a tokamak

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
* F. Troyon et al., MHD-limits to plasma confinement. [ref: troyon_1984]
* M. Greenwald, Density limits in toroidal plasmas. [ref: greenwald_2002]
-/

@[expose] public section

namespace Plasma

open Electromagnetism

/-!

## A. Fixed pressure

-/

/-- The fusion power density `n² S E / 4` of an equimolar mixture with total ion density `n`,
reactivity `S` and reaction energy `E`. -/
noncomputable def fusionPowerDensity (n S E : ℝ) : ℝ := n ^ 2 / 4 * S * E

/-- The fusion power density in terms of the pressure `p = 2 n T` and the temperature in units of
energy. -/
lemma fusionPowerDensity_eq_pressure {n T : ℝ} (hT : T ≠ 0) (S E : ℝ) :
    fusionPowerDensity n S E = (2 * n * T) ^ 2 * E / 16 * (S / T ^ 2) := by
  rw [fusionPowerDensity]
  field_simp
  ring

/-- The temperature `T₁` that maximizes `S(T) / T²`, and with it the power at fixed pressure, is at
most a temperature `T₂` that maximizes the reactivity `S`. -/
lemma optimal_temperature_le {S : ℝ → ℝ} {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (hS : 0 < S T₁) (hmax₁ : ∀ T, 0 < T → S T / T ^ 2 ≤ S T₁ / T₁ ^ 2)
    (hmax₂ : ∀ T, 0 < T → S T ≤ S T₂) : T₁ ≤ T₂ := by
  have h := hmax₁ T₂ h₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h3 : S T₁ * T₁ ^ 2 ≤ S T₁ * T₂ ^ 2 :=
    (mul_le_mul_of_nonneg_right (hmax₂ T₁ h₁) (sq_nonneg _)).trans h
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h3 hS) h₂.le

/-- At an optimal temperature for fixed pressure the logarithmic derivative of the reactivity with
respect to the temperature has the value two. The reactivity still increases there. -/
lemma logDeriv_reactivity_eq_two {S : ℝ → ℝ} {S' T : ℝ} (hT : 0 < T) (hS : 0 < S T)
    (hS' : HasDerivAt S S' T) (hmax : IsLocalMax (fun T => S T / T ^ 2) T) :
    T * S' / S T = 2 := by
  have h := hmax.hasDerivAt_eq_zero (hS'.fun_div (hasDerivAt_pow 2 T) (by positivity))
  rw [div_eq_zero_iff, or_iff_left (by positivity)] at h
  rw [div_eq_iff hS.ne']
  refine mul_left_cancel₀ hT.ne' ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  linarith

/-!

## B. The limit on beta

-/

/-- The fusion power density in terms of the plasma beta and the magnetic field `B`. At fixed
beta, temperature and composition it is proportional to `B⁴`. -/
lemma fusionPowerDensity_eq_beta (𝓕 : FreeSpace) {n T B : ℝ} (hT : T ≠ 0) (hB : B ≠ 0)
    (S E : ℝ) :
    fusionPowerDensity n S E =
      plasmaBeta 𝓕 (2 * n * T) B ^ 2 * B ^ 4 * E / (64 * 𝓕.μ₀ ^ 2) * (S / T ^ 2) := by
  have hμ := 𝓕.μ₀_ne_zero
  rw [fusionPowerDensity_eq_pressure hT, plasmaBeta]
  field_simp
  ring

/-- A bound `b` on beta bounds the fusion power density. -/
lemma fusionPowerDensity_le_of_beta (𝓕 : FreeSpace) {n T B S E b : ℝ} (hn : 0 ≤ n) (hT : 0 < T)
    (hB : B ≠ 0) (hS : 0 ≤ S) (hE : 0 ≤ E) (hb : plasmaBeta 𝓕 (2 * n * T) B ≤ b) :
    fusionPowerDensity n S E ≤ b ^ 2 * B ^ 4 * E / (64 * 𝓕.μ₀ ^ 2) * (S / T ^ 2) := by
  have hβ : 0 ≤ plasmaBeta 𝓕 (2 * n * T) B := by
    have := 𝓕.μ₀_nonneg
    rw [plasmaBeta]
    positivity
  rw [fusionPowerDensity_eq_beta 𝓕 hT.ne' hB]
  gcongr

/-!

## C. Empirical limits for a tokamak

-/

/-- The Troyon limit `β_N I / (a B)` on beta for the plasma current `I`, minor radius `a` and
magnetic field `B`. The coefficient `β_N` is an empirical input with units. -/
noncomputable def troyonLimit (βN I a B : ℝ) : ℝ := βN * I / (a * B)

/-- The Greenwald limit `C I / (π a²)` on the density for the plasma current `I` and minor radius
`a`. The coefficient `C` is an empirical input with units. -/
noncomputable def greenwaldLimit (C I a : ℝ) : ℝ := C * I / (Real.pi * a ^ 2)

/-- Under the Troyon limit the fusion power density is at most proportional to `I² B² / a²`. -/
lemma fusionPowerDensity_le_of_troyon (𝓕 : FreeSpace) {n T B S E βN I a : ℝ} (hn : 0 ≤ n)
    (hT : 0 < T) (hB : B ≠ 0) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (h : plasmaBeta 𝓕 (2 * n * T) B ≤ troyonLimit βN I a B) :
    fusionPowerDensity n S E ≤
      βN ^ 2 * I ^ 2 * B ^ 2 / a ^ 2 * E / (64 * 𝓕.μ₀ ^ 2) * (S / T ^ 2) := by
  refine (fusionPowerDensity_le_of_beta 𝓕 hn hT hB hS hE h).trans_eq ?_
  rw [troyonLimit, div_pow, mul_pow a]
  have hB4 : (βN * I) ^ 2 / (a ^ 2 * B ^ 2) * B ^ 4 = βN ^ 2 * I ^ 2 * B ^ 2 / a ^ 2 := by
    rw [← div_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hB)]
    ring
  rw [hB4]

/-- Under the Greenwald limit the fusion power density is at most proportional to `I² / a⁴`. -/
lemma fusionPowerDensity_le_of_greenwald {n S E C I a : ℝ} (hn : 0 ≤ n) (hS : 0 ≤ S)
    (hE : 0 ≤ E) (h : n ≤ greenwaldLimit C I a) :
    fusionPowerDensity n S E ≤ greenwaldLimit C I a ^ 2 / 4 * S * E := by
  rw [fusionPowerDensity]
  gcongr

end Plasma
