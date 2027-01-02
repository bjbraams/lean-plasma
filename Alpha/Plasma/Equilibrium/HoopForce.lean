/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# The hoop force on a toroidal current ring

The vertical field that keeps a toroidal current ring from expanding.

## i. Overview

A plasma ring with the major radius `R`, the minor radius `a ≪ R` and the toroidal current `I`
expands under three forces. They follow from virtual displacements of `R` at fixed `a`.

* The self-inductance of the ring is `L = μ₀ R (log (8 R / a) - 2 + l_i / 2)`. At fixed flux `L I`
  the magnetic energy `(L I)² / (2 L)` gives the force `I² L'(R) / 2`.
* The mean pressure `p` in the volume `2 π² a² R` gives the force `2 π² a² p`.
* The toroidal field has the mean-square value `B_i²` in the plasma at fixed toroidal flux, and
  excludes the vacuum field `C / R`, where `C` is fixed by the currents in the coils. Together they
  give the force `2 π² a² (B_e² - B_i²) / (2 μ₀)` with `B_e = C / R`.

The balance of pressure across the minor radius removes the toroidal field. A vertical field `B_v`
exerts the force `2 π R I B_v` and balances the ring if

`B_v = μ₀ I / (4 π R) (log (8 R / a) + β_p + l_i / 2 - 3 / 2)`.

Here `β_p = 2 μ₀ p / B_θ(a)²` is the poloidal beta and `l_i` is the internal inductance per unit
length in units of `μ₀ / (4 π)`, the mean of `B_θ²` over the cross-section divided by `B_θ(a)²`. The
expression for the self-inductance is given. It is the leading term for a thin ring.

## ii. Key results

- `Plasma.ringInductance` : The self-inductance of a thin ring.
- `Plasma.hasDerivAt_loopFluxEnergy` : The hoop force.
- `Plasma.ringForce_eq` : The total force in terms of `β_p` and `l_i`.
- `Plasma.verticalField_iff` : The vertical field that balances the ring.

## iii. Table of contents

- A. Poloidal beta and internal inductance
- B. Virtual displacements
- C. The balance by a vertical field

## iv. References

* V. D. Shafranov, Plasma equilibrium in a magnetic field. [ref: shafranov_1966]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 20, for the inductance
  of a circular loop in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Real

/-!

## A. Poloidal beta and internal inductance

-/

/-- The poloidal field `μ₀ I / (2 π a)` at the surface of a column with the current `I`. -/
noncomputable def surfacePoloidalField (𝓕 : FreeSpace) (I a : ℝ) : ℝ := 𝓕.μ₀ * I / (2 * π * a)

/-- The poloidal beta `2 μ₀ p / B_θ(a)²` for the mean pressure `p`. -/
noncomputable def poloidalBeta (𝓕 : FreeSpace) (I a p : ℝ) : ℝ :=
  2 * 𝓕.μ₀ * p / surfacePoloidalField 𝓕 I a ^ 2

/-- The normalized internal inductance `2 ∫₀ᵃ B_θ² r dr / (a² B_θ(a)²)`. -/
noncomputable def internalInductance (Bθ : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * (∫ r in (0 : ℝ)..a, r * Bθ r ^ 2) / (a ^ 2 * Bθ a ^ 2)

/-- For a uniform current density the normalized internal inductance is `1 / 2`. -/
lemma internalInductance_uniform {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) :
    internalInductance (fun r => c * r) a = 1 / 2 := by
  have h (r : ℝ) : r * (c * r) ^ 2 = c ^ 2 * r ^ 3 := by ring
  simp only [internalInductance, h, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  field_simp
  norm_num

/-- For a current on the surface the normalized internal inductance is zero. -/
lemma internalInductance_surface {Bθ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ r ∈ Set.Ico 0 a, Bθ r = 0) : internalInductance Bθ a = 0 := by
  have h1 : ∫ r in (0 : ℝ)..a, r * Bθ r ^ 2 = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have h2 : ∀ᵐ r : ℝ, r ≠ a := by simp [MeasureTheory.ae_iff]
    filter_upwards [h2] with r hr hmem
    rw [Set.uIoc_of_le ha] at hmem
    rw [h r ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hr⟩]
    ring
  rw [internalInductance, h1, mul_zero, zero_div]

/-!

## B. Virtual displacements

-/

/-- The self-inductance `μ₀ R (log (8 R / a) - 2 + l_i / 2)` of a thin ring. -/
noncomputable def ringInductance (𝓕 : FreeSpace) (a li R : ℝ) : ℝ :=
  𝓕.μ₀ * R * (log (8 * R / a) - 2 + li / 2)

variable {𝓕 : FreeSpace} {a li R I : ℝ}

/-- The derivative of the self-inductance with respect to the major radius. -/
lemma hasDerivAt_ringInductance (𝓕 : FreeSpace) (li : ℝ) (ha : a ≠ 0) (hR : R ≠ 0) :
    HasDerivAt (ringInductance 𝓕 a li) (𝓕.μ₀ * (log (8 * R / a) - 1 + li / 2)) R := by
  have h1 : HasDerivAt (fun R => log (8 * R / a)) (1 / R) R := by
    refine ((((hasDerivAt_id R).const_mul 8).div_const a).log (by simp [ha, hR])).congr_deriv ?_
    simp only [id_eq]
    field_simp
  refine (((hasDerivAt_id R).const_mul 𝓕.μ₀).fun_mul
    ((h1.sub_const 2).add_const (li / 2))).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- The hoop force. The derivative of the magnetic energy `Ψ² / (2 L)` at the fixed flux `Ψ = L I`
is `-I² L' / 2`. -/
lemma hasDerivAt_loopFluxEnergy (ha : a ≠ 0) (hR : R ≠ 0) (hL : ringInductance 𝓕 a li R ≠ 0) :
    HasDerivAt (fun R' => (ringInductance 𝓕 a li R * I) ^ 2 / (2 * ringInductance 𝓕 a li R'))
      (-(I ^ 2 * (𝓕.μ₀ * (log (8 * R / a) - 1 + li / 2)) / 2)) R := by
  have h := (((hasDerivAt_ringInductance 𝓕 li ha hR).const_mul 2).fun_inv
    (mul_ne_zero two_ne_zero hL)).const_mul ((ringInductance 𝓕 a li R * I) ^ 2)
  simp only [← div_eq_mul_inv] at h
  refine h.congr_deriv ?_
  field_simp

/-- The force of the pressure. The derivative of the internal energy
`p₀ V₀^γ V^(1 - γ) / (γ - 1)` of a plasma that expands adiabatically in the volume `2 π² a² R` is
`-2 π² a² p₀` at `V = V₀`. -/
lemma hasDerivAt_internalEnergy {γ : ℝ} (hγ : γ ≠ 1) (p₀ : ℝ) (ha : 0 < a) (hR : 0 < R) :
    HasDerivAt (fun R' => p₀ * (2 * π ^ 2 * a ^ 2 * R) ^ γ *
      (2 * π ^ 2 * a ^ 2 * R') ^ (1 - γ) / (γ - 1)) (-(2 * π ^ 2 * a ^ 2 * p₀)) R := by
  have hV : 0 < 2 * π ^ 2 * a ^ 2 * R := by positivity
  have h1 : HasDerivAt (fun R' => 2 * π ^ 2 * a ^ 2 * R') (2 * π ^ 2 * a ^ 2) R := by
    simpa using (hasDerivAt_id R).const_mul (2 * π ^ 2 * a ^ 2)
  refine (((h1.rpow_const (p := 1 - γ) (Or.inl hV.ne')).const_mul
    (p₀ * (2 * π ^ 2 * a ^ 2 * R) ^ γ)).div_const (γ - 1)).congr_deriv ?_
  have h2 : (2 * π ^ 2 * a ^ 2 * R) ^ γ * (2 * π ^ 2 * a ^ 2 * R) ^ (1 - γ - 1) = 1 := by
    rw [← rpow_add hV]
    ring_nf
    exact rpow_zero _
  rw [div_eq_iff (sub_ne_zero.mpr hγ)]
  linear_combination (p₀ * (2 * π ^ 2 * a ^ 2) * (1 - γ)) * h2

/-- The force of the toroidal field in the plasma. The derivative of its energy
`(Ψ / (π a²))² 2 π² a² R / (2 μ₀)` at the fixed toroidal flux `Ψ = π a² B_i` is
`-2 π² a² (-B_i² / (2 μ₀))`. -/
lemma hasDerivAt_toroidalEnergy (Bi : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun R' => (π * a ^ 2 * Bi / (π * a ^ 2)) ^ 2 * (2 * π ^ 2 * a ^ 2 * R') /
      (2 * 𝓕.μ₀)) (2 * π ^ 2 * a ^ 2 * (Bi ^ 2 / (2 * 𝓕.μ₀))) R := by
  have h1 : π * a ^ 2 * Bi / (π * a ^ 2) = Bi := mul_div_cancel_left₀ _ (by positivity)
  simp only [h1]
  refine (((hasDerivAt_id R).const_mul (2 * π ^ 2 * a ^ 2)).const_mul (Bi ^ 2)).div_const (2 * 𝓕.μ₀)
    |>.congr_deriv ?_
  ring

/-- The force of the excluded vacuum field. At fixed currents in the coils the force is the
derivative of the field energy, from which the energy `(C / R)² 2 π² a² R / (2 μ₀)` in the volume of
the plasma is missing. -/
lemma hasDerivAt_excludedEnergy (C : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun R' => -((C / R') ^ 2 * (2 * π ^ 2 * a ^ 2 * R') / (2 * 𝓕.μ₀)))
      (2 * π ^ 2 * a ^ 2 * ((C / R) ^ 2 / (2 * 𝓕.μ₀))) R := by
  have h1 : (fun R' => -((C / R') ^ 2 * (2 * π ^ 2 * a ^ 2 * R') / (2 * 𝓕.μ₀))) =
      fun R' => -(C ^ 2 * (2 * π ^ 2 * a ^ 2) / (2 * 𝓕.μ₀)) * R'⁻¹ := by
    funext R'
    rcases eq_or_ne R' 0 with rfl | h
    · simp
    · field_simp
  rw [h1]
  refine ((hasDerivAt_inv hR).const_mul _).congr_deriv ?_
  field_simp

/-- The total radial force on the ring, the sum of the hoop force and of the forces of the pressure
and of the toroidal field inside and outside the plasma. -/
noncomputable def ringForce (𝓕 : FreeSpace) (a li R I p Bi Be : ℝ) : ℝ :=
  I ^ 2 * (𝓕.μ₀ * (log (8 * R / a) - 1 + li / 2)) / 2 +
    2 * π ^ 2 * a ^ 2 * (p + (Be ^ 2 - Bi ^ 2) / (2 * 𝓕.μ₀))

/-!

## C. The balance by a vertical field

-/

/-- With the balance of pressure over the minor radius the total radial force on the ring is
`μ₀ I² / 2 (log (8 R / a) + β_p + l_i / 2 - 3 / 2)`. -/
lemma ringForce_eq {p Bi Be : ℝ} (ha : a ≠ 0) (hI : I ≠ 0)
    (hbal : p + Bi ^ 2 / (2 * 𝓕.μ₀) = (Be ^ 2 + surfacePoloidalField 𝓕 I a ^ 2) / (2 * 𝓕.μ₀)) :
    ringForce 𝓕 a li R I p Bi Be =
      𝓕.μ₀ * I ^ 2 / 2 * (log (8 * R / a) + poloidalBeta 𝓕 I a p + li / 2 - 3 / 2) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hπ := pi_ne_zero
  have h1 : (Be ^ 2 - Bi ^ 2) / (2 * 𝓕.μ₀) = p - surfacePoloidalField 𝓕 I a ^ 2 / (2 * 𝓕.μ₀) := by
    rw [add_div] at hbal
    rw [sub_div]
    linarith
  rw [ringForce, h1, poloidalBeta, surfacePoloidalField]
  field_simp
  ring

/-- The force `2 π R I B_v` of a vertical field balances the ring if and only if the field has the
value `μ₀ I / (4 π R) (log (8 R / a) + β_p + l_i / 2 - 3 / 2)`. -/
lemma verticalField_iff {p Bi Be Bv : ℝ} (ha : a ≠ 0) (hR : R ≠ 0) (hI : I ≠ 0)
    (hbal : p + Bi ^ 2 / (2 * 𝓕.μ₀) = (Be ^ 2 + surfacePoloidalField 𝓕 I a ^ 2) / (2 * 𝓕.μ₀)) :
    2 * π * R * I * Bv = ringForce 𝓕 a li R I p Bi Be ↔
      Bv = 𝓕.μ₀ * I / (4 * π * R) *
        (log (8 * R / a) + poloidalBeta 𝓕 I a p + li / 2 - 3 / 2) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hπ := pi_ne_zero
  rw [ringForce_eq ha hI hbal]
  generalize log (8 * R / a) + poloidalBeta 𝓕 I a p + li / 2 - 3 / 2 = Λ
  constructor
  · intro h
    field_simp
    have h2 : I * (2 * (2 * π * R * Bv) - 𝓕.μ₀ * I * Λ) = 0 := by linear_combination 2 * h
    have h3 := (mul_eq_zero.mp h2).resolve_left hI
    linear_combination h3
  · rintro rfl
    field_simp
    ring

end Plasma
