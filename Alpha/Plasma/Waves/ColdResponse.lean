/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.ColdPlasma
public import Mathlib.LinearAlgebra.Matrix.Hermitian
/-!

# The dielectric tensor of a cold magnetized plasma

The permittivity of a cold plasma from the linear motion of its particles.

## i. Overview

In a cold plasma the particles of each species move with a single velocity. An electric field that
oscillates as `exp (-i ω t)` in a uniform magnetic field along the third axis drives a velocity that
follows from the linearized momentum equation. The resulting current density determines the
dielectric tensor, with elements `S`, `D` and `P`.

The frequency must be different from zero and from the gyrofrequency of every species. At such real
frequencies the dielectric tensor is Hermitian, so that no power is absorbed. Reversal of the
magnetic field gives the transposed tensor.

For electrons over fixed ions the element `S` vanishes at the upper hybrid frequency.

## ii. Key results

- `Plasma.ColdPermittivity.tensor` : The dielectric tensor.
- `Plasma.IsColdVelocity` : The linearized momentum equation of a cold species.
- `Plasma.tensor_mulVec_eq` : The dielectric tensor from the momentum equations.
- `Plasma.ColdPermittivity.waveMatrix_eq` : The wave equation in terms of the dielectric tensor.
- `Plasma.ColdPermittivity.tensor_isHermitian` : The dielectric tensor is Hermitian.
- `Plasma.S_eq_zero_iff_upperHybrid` : The upper hybrid resonance.

## iii. Table of contents

- A. The dielectric tensor
- B. The response of a species
- C. The upper hybrid resonance

## iv. References

* T. H. Stix, Waves in Plasmas, on waves in a cold plasma. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism Complex Matrix

/-!

## A. The dielectric tensor

-/

namespace ColdPermittivity

variable (K : ColdPermittivity)

/-- The dielectric tensor for a magnetic field along the third axis. -/
noncomputable def tensor : Matrix (Fin 3) (Fin 3) ℂ :=
  !![K.S, -I * K.D, 0; I * K.D, K.S, 0; 0, 0, K.P]

/-- The dielectric tensor is Hermitian. -/
lemma tensor_isHermitian : K.tensor.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensor]

/-- For a refractive index vector `N (sin θ, 0, cos θ)` the matrix of the wave equation is
`N N - N² + K`, with the product of components without complex conjugation. -/
lemma waveMatrix_eq (N θ : ℂ) : K.waveMatrix N θ =
    vecMulVec ![N * sin θ, 0, N * cos θ] ![N * sin θ, 0, N * cos θ] - (N ^ 2) • 1 + K.tensor := by
  have h := sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [waveMatrix, tensor]
  · linear_combination -N ^ 2 * h
  · ring
  · ring
  · ring
  · linear_combination -N ^ 2 * h

end ColdPermittivity

/-- Reversal of the magnetic field transposes the dielectric tensor. -/
lemma tensor_coldPermittivity_neg {ι : Type} [Fintype ι] (𝓕 : FreeSpace)
    (s : ι → PlasmaSpecies) (B ω : ℝ) : (coldPermittivity 𝓕 s (-B) ω).tensor =
      (coldPermittivity 𝓕 s B ω).tensor.transpose := by
  rw [coldPermittivity_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [ColdPermittivity.tensor, ColdPermittivity.S, ColdPermittivity.D] <;> ring

/-!

## B. The response of a species

-/

/-- The velocity amplitude `v` satisfies the linearized momentum equation
`-i ω m v = q (E + v ⨯ B)` of a cold species in a field with amplitude `E` and a magnetic field `B`
along the third axis. -/
structure IsColdVelocity (s : ChargedParticle) (B ω : ℝ) (E v : Fin 3 → ℂ) : Prop where
  /-- The first component `-i ω m v₀ = q (E₀ + v₁ B)`. -/
  momentum_zero : -I * ω * s.mass * v 0 = s.charge * (E 0 + v 1 * B)
  /-- The second component `-i ω m v₁ = q (E₁ - v₀ B)`. -/
  momentum_one : -I * ω * s.mass * v 1 = s.charge * (E 1 - v 0 * B)
  /-- The third component `-i ω m v₂ = q E₂`. -/
  momentum_two : -I * ω * s.mass * v 2 = s.charge * E 2

/-- The circular components of the velocity. The component `v₀ + i v₁` has a resonance where the
frequency is equal to the signed gyrofrequency. -/
lemma IsColdVelocity.circular {s : ChargedParticle} {B ω : ℝ} {E v : Fin 3 → ℂ}
    (h : IsColdVelocity s B ω E v) :
    (ω - s.gyrofrequency B) * (v 0 + I * v 1) = I * (s.charge / s.mass) * (E 0 + I * E 1) ∧
      (ω + s.gyrofrequency B) * (v 0 - I * v 1) = I * (s.charge / s.mass) * (E 0 - I * E 1) := by
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hg : (s.gyrofrequency B : ℂ) = s.charge * B / s.mass := by
    rw [ChargedParticle.gyrofrequency]
    push_cast
    rfl
  have h0 := h.momentum_zero
  have h1 := h.momentum_one
  rw [hg]
  constructor
  · field_simp
    linear_combination I * h0 - h1 + (ω * s.mass * v 0 - s.charge * E 1) * I_sq
  · field_simp
    linear_combination I * h0 + h1 + (ω * s.mass * v 0 + s.charge * E 1) * I_sq

section

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → PlasmaSpecies} {B ω : ℝ}
  {E : Fin 3 → ℂ} {v : ι → Fin 3 → ℂ}

/-- The contribution of one species to the components of `K E - E`. -/
private lemma species_response {s : PlasmaSpecies} {v : Fin 3 → ℂ} (hω : ω ≠ 0)
    (h₁ : ω - s.gyrofrequency B ≠ 0) (h₂ : ω + s.gyrofrequency B ≠ 0)
    (h : IsColdVelocity s.toChargedParticle B ω E v) :
    I / (𝓕.ε₀ * ω) * (s.charge * s.numberDensity * (v 0 + I * v 1)) =
        -((s.plasmaFrequency 𝓕 ^ 2 / (ω * (ω - s.gyrofrequency B)) : ℝ) : ℂ) * (E 0 + I * E 1) ∧
      I / (𝓕.ε₀ * ω) * (s.charge * s.numberDensity * (v 0 - I * v 1)) =
        -((s.plasmaFrequency 𝓕 ^ 2 / (ω * (ω + s.gyrofrequency B)) : ℝ) : ℂ) * (E 0 - I * E 1) ∧
      I / (𝓕.ε₀ * ω) * (s.charge * s.numberDensity * v 2) =
        -((s.plasmaFrequency 𝓕 ^ 2 / ω ^ 2 : ℝ) : ℂ) * E 2 := by
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have h₁' : (ω - s.gyrofrequency B : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (ω + s.gyrofrequency B : ℂ) ≠ 0 := by exact_mod_cast h₂
  obtain ⟨hp, hm'⟩ := h.circular
  have hp' := eq_div_of_mul_eq h₁' ((mul_comm _ _).trans hp)
  have hm'' := eq_div_of_mul_eq h₂' ((mul_comm _ _).trans hm')
  have hz : v 2 = I * (s.charge / s.mass) * E 2 / ω := by
    rw [eq_div_iff hω']
    field_simp
    linear_combination I * h.momentum_two + ω * s.mass * v 2 * I_sq
  rw [s.plasmaFrequency_sq 𝓕, hp', hm'', hz]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;>
  · field_simp
    rw [I_sq]
    ring

/-- The dielectric tensor of a cold plasma. If the velocity of every species satisfies the
linearized momentum equation, the field `K E` is the sum of `E` and the contribution
`i J / (ε₀ ω)` of the current density `J = ∑ q n v`. -/
lemma tensor_mulVec_eq (hω : ω ≠ 0) (h₁ : ∀ i, ω - (s i).gyrofrequency B ≠ 0)
    (h₂ : ∀ i, ω + (s i).gyrofrequency B ≠ 0)
    (h : ∀ i, IsColdVelocity (s i).toChargedParticle B ω E (v i)) :
    (coldPermittivity 𝓕 s B ω).tensor.mulVec E =
      fun j => E j + I / (𝓕.ε₀ * ω) * ∑ i, (s i).charge * (s i).numberDensity * v i j := by
  have hr (i : ι) := species_response (𝓕 := 𝓕) hω (h₁ i) (h₂ i) (h i)
  set K := coldPermittivity 𝓕 s B ω with hK
  have hL : (K.L : ℂ) * (E 0 + I * E 1) = (E 0 + I * E 1) +
      I / (𝓕.ε₀ * ω) * ∑ i, (s i).charge * (s i).numberDensity * (v i 0 + I * v i 1) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => (hr i).1, ← Finset.sum_mul, hK]
    simp only [coldPermittivity]
    push_cast
    rw [Finset.sum_neg_distrib]
    ring
  have hR : (K.R : ℂ) * (E 0 - I * E 1) = (E 0 - I * E 1) +
      I / (𝓕.ε₀ * ω) * ∑ i, (s i).charge * (s i).numberDensity * (v i 0 - I * v i 1) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => (hr i).2.1, ← Finset.sum_mul, hK]
    simp only [coldPermittivity]
    push_cast
    rw [Finset.sum_neg_distrib]
    ring
  have hP : (K.P : ℂ) * E 2 = E 2 +
      I / (𝓕.ε₀ * ω) * ∑ i, (s i).charge * (s i).numberDensity * v i 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => (hr i).2.2, ← Finset.sum_mul, hK]
    simp only [coldPermittivity]
    push_cast
    rw [Finset.sum_neg_distrib]
    ring
  simp only [mul_add, mul_sub, mul_left_comm _ I, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hL hR
  funext j
  fin_cases j
  · simp [ColdPermittivity.tensor, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ColdPermittivity.S, ColdPermittivity.D]
    linear_combination (hL + hR) / 2
  · simp [ColdPermittivity.tensor, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ColdPermittivity.S, ColdPermittivity.D]
    linear_combination -I * (hL - hR) / 2 + ((K.R + K.L) / 2 * E 1 - E 1 -
      I / (𝓕.ε₀ * ω) * ∑ i, (s i).charge * (s i).numberDensity * v i 1) * I_sq
  · simpa [ColdPermittivity.tensor, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hP

end

/-!

## C. The upper hybrid resonance

-/

/-- The element `S` of a plasma with one moving species is `1 - ω_p² / (ω² - Ω²)`. -/
lemma S_coldPermittivity_unique (𝓕 : FreeSpace) (s : PlasmaSpecies) {B ω : ℝ} (hω : ω ≠ 0)
    (h₁ : ω - s.gyrofrequency B ≠ 0) (h₂ : ω + s.gyrofrequency B ≠ 0) :
    (coldPermittivity 𝓕 (fun _ : Unit => s) B ω).S =
      1 - s.plasmaFrequency 𝓕 ^ 2 / (ω ^ 2 - s.gyrofrequency B ^ 2) := by
  have h : ω ^ 2 - s.gyrofrequency B ^ 2 = (ω - s.gyrofrequency B) * (ω + s.gyrofrequency B) := by
    ring
  rw [h]
  simp only [ColdPermittivity.S, coldPermittivity, Finset.univ_unique, Finset.sum_singleton]
  field_simp
  ring

/-- For electrons over fixed ions the element `S` vanishes exactly at the upper hybrid frequency,
`ω² = ω_p² + Ω²`. -/
lemma S_eq_zero_iff_upperHybrid (𝓕 : FreeSpace) (s : PlasmaSpecies) {B ω : ℝ} (hω : ω ≠ 0)
    (h₁ : ω - s.gyrofrequency B ≠ 0) (h₂ : ω + s.gyrofrequency B ≠ 0) :
    (coldPermittivity 𝓕 (fun _ : Unit => s) B ω).S = 0 ↔
      ω ^ 2 = s.plasmaFrequency 𝓕 ^ 2 + s.gyrofrequency B ^ 2 := by
  have h : ω ^ 2 - s.gyrofrequency B ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h₂ h₁
  rw [S_coldPermittivity_unique 𝓕 s hω h₁ h₂, sub_eq_zero, eq_comm, div_eq_one_iff_eq h]
  constructor <;> intro h <;> linarith

end Plasma
