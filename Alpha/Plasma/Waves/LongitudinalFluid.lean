/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Species.PlasmaFrequency
public import Mathlib.Analysis.Complex.Basic
/-!

# Langmuir waves and ion sound in fluid models

The frequencies of electron and ion waves with a pressure.

## i. Overview

In a Langmuir wave the electrons oscillate at high frequency and the ions do not move. In ion sound
the ions move slowly and the electrons have time to reach equilibrium in the potential. Both waves
are treated here for longitudinal perturbations proportional to `exp (i (k x - ω t))` of a uniform
plasma at rest. The pressure of each moving species responds adiabatically, so that the perturbation
of the pressure is `γ k_B T` times the perturbation of the density.

The linearized equations of the fluid models are the starting point, and the results are exact for
them. In ion sound the ions are singly charged and have the density of the electrons. The kinetic
theory gives Landau damping in addition. For Langmuir waves it agrees with the fluid model for `γ =
3` and small `k λ_D`. Ion sound is weakly damped only if the ions are much colder than the electrons
and much heavier.

## ii. Key results

- `Plasma.exists_langmuirMode_iff` : The relation `ω² = ω_p² + γ k² k_B T / m` for Langmuir waves.
- `Plasma.exists_coldLangmuirMode_iff` : Cold particles oscillate at the plasma frequency.
- `Plasma.exists_ionSoundMode_iff` : The relation for ion sound with the correction for charge
  separation.
- `Plasma.exists_quasineutralSoundMode_iff` : The relation for ion sound in a quasineutral plasma.

## iii. Table of contents

- A. Langmuir waves
- B. Ion sound
- C. Quasineutral ion sound

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on electrostatic waves. [ref: nicholson_1983]
* D. Bohm and E. P. Gross, Theory of plasma oscillations. A. Origin of medium-like behavior.
  [ref: bohm_gross_1949a]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 28 and 29, for the
  plasma frequency and the ion sound velocity in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism Complex

variable (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : ChargedParticle)

/-!

## A. Langmuir waves

-/

/-- The amplitudes `n₁` of the density, `v₁` of the velocity and `E₁` of the electric field satisfy
the linearized equations of continuity and momentum and Gauss's law, for a species of density `n`
and temperature `T` with adiabatic index `γ` and a fixed neutralizing background. -/
structure IsLangmuirMode (T : Temperature) (γ n k : ℝ) (ω n₁ v₁ E₁ : ℂ) : Prop where
  /-- The continuity equation `ω n₁ = k n v₁`. -/
  continuity : ω * n₁ = k * n * v₁
  /-- The momentum equation `-i ω m n v₁ = q n E₁ - i k γ k_B T n₁`. -/
  momentum : -I * ω * (s.mass * n * v₁) =
    s.charge * n * E₁ - I * k * (γ * ((kB * T : ℝ) : ℂ) * n₁)
  /-- Gauss's law `i k ε₀ E₁ = q n₁`. -/
  gauss : I * k * 𝓕.ε₀ * E₁ = s.charge * n₁

variable {𝓕 kB s} {T Te Ti : Temperature} {γ γe γi n k : ℝ} {ω : ℂ}

/-- The dispersion relation of Langmuir waves. There is a wave with a nonzero electric field if and
only if `ω² = ω_p² + γ k² k_B T / m`. For `γ = 3` this is the relation of Bohm and Gross. -/
lemma exists_langmuirMode_iff (hk : k ≠ 0) (hn : 0 < n) (hq : s.charge ≠ 0) :
    (∃ n₁ v₁ E₁, E₁ ≠ 0 ∧ IsLangmuirMode 𝓕 kB s T γ n k ω n₁ v₁ E₁) ↔
      ω ^ 2 = ((s.plasmaFrequency 𝓕 n ^ 2 + γ * k ^ 2 * (kB * T) / s.mass : ℝ) : ℂ) := by
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have hq' : (s.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hrhs : ω ^ 2 = ((s.plasmaFrequency 𝓕 n ^ 2 + γ * k ^ 2 * (kB * T) / s.mass : ℝ) : ℂ) ↔
      ω ^ 2 * (s.mass * 𝓕.ε₀) =
        n * s.charge ^ 2 + γ * k ^ 2 * ((kB * T : ℝ) : ℂ) * 𝓕.ε₀ := by
    rw [s.plasmaFrequency_sq 𝓕 hn.le, ← eq_div_iff (mul_ne_zero hm hε)]
    refine Eq.congr_right ?_
    push_cast
    field_simp
  rw [hrhs]
  constructor
  · rintro ⟨n₁, v₁, E₁, hE, h⟩
    have h1 := h.continuity
    have h2 := h.momentum
    have h3 := h.gauss
    have hn₁ : n₁ ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h3
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hk') hε) hE h3
    refine mul_right_cancel₀ hn₁ ?_
    linear_combination s.mass * 𝓕.ε₀ * ω * h1 + I * k * 𝓕.ε₀ * h2 + s.charge * n * h3 +
      (k * 𝓕.ε₀ * ω * s.mass * n * v₁ - k ^ 2 * 𝓕.ε₀ * γ * ((kB * T : ℝ) : ℂ) * n₁) * I_sq
  · intro h
    refine ⟨1, ω / (k * n), s.charge / (I * k * 𝓕.ε₀), ?_, ?_, ?_, ?_⟩
    · exact div_ne_zero hq' (mul_ne_zero (mul_ne_zero I_ne_zero hk') hε)
    · field_simp
    · have hI : s.charge / (I * k * 𝓕.ε₀) = -I * (s.charge / (k * 𝓕.ε₀)) := by
        rw [mul_assoc, div_mul_eq_div_div_swap, div_I]
        ring
      rw [hI]
      field_simp
      linear_combination -h
    · field_simp [I_ne_zero]

/-- Cold particles over a fixed neutralizing background oscillate at the plasma frequency for every
wavenumber. -/
lemma exists_coldLangmuirMode_iff (hk : k ≠ 0) (hn : 0 < n) (hq : s.charge ≠ 0) :
    (∃ n₁ v₁ E₁, E₁ ≠ 0 ∧ IsLangmuirMode 𝓕 kB s 0 γ n k ω n₁ v₁ E₁) ↔
      ω = s.plasmaFrequency 𝓕 n ∨ ω = -s.plasmaFrequency 𝓕 n := by
  have h0 : (((0 : Temperature) : ℝ)) = 0 := rfl
  rw [exists_langmuirMode_iff hk hn hq, h0, mul_zero, mul_zero, zero_div, add_zero, ofReal_pow,
    sq_eq_sq_iff_eq_or_eq_neg]

/-!

## B. Ion sound

-/

variable (𝓕 kB s) in
/-- The amplitudes `ni` of the ion density, `vi` of the ion velocity, `ne` of the electron density
and `φ` of the potential satisfy the linearized equations of ion sound. The ions are the species
`s` of density `n`. The electrons have the opposite charge and are in equilibrium at temperature
`Te` in the potential. -/
structure IsIonSoundMode (Te Ti : Temperature) (γi n k : ℝ) (ω ni vi ne φ : ℂ) : Prop where
  /-- The ion continuity equation `ω nᵢ = k n vᵢ`. -/
  continuity : ω * ni = k * n * vi
  /-- The ion momentum equation `ω m n vᵢ = k (q n φ + γᵢ k_B Tᵢ nᵢ)`. -/
  momentum : ω * (s.mass * n * vi) =
    k * (s.charge * n * φ + γi * ((kB * Ti : ℝ) : ℂ) * ni)
  /-- The Boltzmann relation of the electrons, `k_B Tₑ nₑ = n q φ`. -/
  electrons : ((kB * Te : ℝ) : ℂ) * ne = n * s.charge * φ
  /-- Poisson's equation `ε₀ k² φ = q (nᵢ - nₑ)`. -/
  poisson : 𝓕.ε₀ * k ^ 2 * φ = s.charge * (ni - ne)

variable (𝓕 kB s) in
/-- The squared phase speed of ion sound,
`(γᵢ k_B Tᵢ + k_B Tₑ / (1 + k² λ_D²)) / m`, with the Debye length of the electrons. -/
noncomputable def ionSoundSpeedSq (Te Ti : Temperature) (γi n k : ℝ) : ℝ :=
  (γi * (kB * Ti) + kB * Te / (1 + k ^ 2 * s.debyeLength 𝓕 kB Te n ^ 2)) / s.mass

/-- The squared frequency `k² c²` of ion sound as a quotient of polynomials in the parameters of the
plasma. -/
private lemma sq_mul_ionSoundSpeedSq_eq (hn : 0 < n) (hq : s.charge ≠ 0) (hT : 0 < (Te : ℝ)) :
    k ^ 2 * ionSoundSpeedSq 𝓕 kB s Te Ti γi n k =
      k ^ 2 * (γi * (kB * Ti) * (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te)) +
        kB * Te * (n * s.charge ^ 2)) /
          (s.mass * (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te))) := by
  have hε := 𝓕.ε₀_pos
  have hτ : 0 < (kB : ℝ) * Te := mul_pos kB.val_pos hT
  have hmR := s.mass_ne_zero
  have hl : s.debyeLength 𝓕 kB Te n ^ 2 = 𝓕.ε₀ * (kB * Te) / (n * s.charge ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hwR : 0 < n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te) := by positivity
  have h1 : 1 + k ^ 2 * (𝓕.ε₀ * (kB * Te) / (n * s.charge ^ 2)) =
      (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te)) / (n * s.charge ^ 2) := by
    field_simp
  rw [ionSoundSpeedSq, hl, h1]
  generalize (kB : ℝ) * Te = τ at *
  field_simp

/-- The dispersion relation of ion sound. There is a wave with a perturbed ion density if and only
if `ω² = k² c²`, where `c²` is the squared phase speed of ion sound at wavenumber `k`. -/
lemma exists_ionSoundMode_iff (hk : k ≠ 0) (hn : 0 < n) (hq : s.charge ≠ 0)
    (hT : 0 < (Te : ℝ)) :
    (∃ ni vi ne φ, ni ≠ 0 ∧ IsIonSoundMode 𝓕 kB s Te Ti γi n k ω ni vi ne φ) ↔
      ω ^ 2 = ((k ^ 2 * ionSoundSpeedSq 𝓕 kB s Te Ti γi n k : ℝ) : ℂ) := by
  have hε := 𝓕.ε₀_pos
  have hτ : 0 < (kB : ℝ) * Te := mul_pos kB.val_pos hT
  have hwR : 0 < n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te) := by positivity
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have hq' : (s.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hτ' : ((kB * Te : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hw : (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ) : ℂ) ≠ 0 := by
    have := ofReal_ne_zero.mpr hwR.ne'
    push_cast at this ⊢
    exact this
  have hrhs : ω ^ 2 = ((k ^ 2 * ionSoundSpeedSq 𝓕 kB s Te Ti γi n k : ℝ) : ℂ) ↔
      ω ^ 2 * (s.mass * (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ))) =
        k ^ 2 * (γi * ((kB * Ti : ℝ) : ℂ) *
          (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) +
            ((kB * Te : ℝ) : ℂ) * (n * s.charge ^ 2)) := by
    rw [sq_mul_ionSoundSpeedSq_eq hn hq hT, ← eq_div_iff (mul_ne_zero hm hw)]
    refine Eq.congr_right ?_
    push_cast
    rfl
  rw [hrhs]
  constructor
  · rintro ⟨ni, vi, ne, φ, hni, h1, h2, h3, h4⟩
    refine mul_right_cancel₀ hni ?_
    have h5 : ((kB * Te : ℝ) : ℂ) * s.charge * ni =
        (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) * φ := by
      linear_combination s.charge * h3 - ((kB * Te : ℝ) : ℂ) * h4
    linear_combination (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) *
      (s.mass * ω * h1 + k * h2) - k ^ 2 * n * s.charge * h5
  · intro h
    refine ⟨n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ),
      ω * (n * s.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) / (k * n),
      n * s.charge ^ 2, ((kB * Te : ℝ) : ℂ) * s.charge, hw, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h
    · ring
    · ring

/-!

## C. Quasineutral ion sound

-/

variable (kB s) in
/-- The amplitudes `n₁` of the common perturbation of the ion and electron densities, `vi` of the
ion velocity and `φ` of the potential satisfy the linearized equations of ion sound in a
quasineutral plasma. The pressure of the electrons responds with the adiabatic index `γe`, and their
inertia is neglected. -/
structure IsQuasineutralSoundMode (Te Ti : Temperature) (γe γi n k : ℝ) (ω n₁ vi φ : ℂ) :
    Prop where
  /-- The ion continuity equation `ω n₁ = k n vᵢ`. -/
  continuity : ω * n₁ = k * n * vi
  /-- The ion momentum equation `ω m n vᵢ = k (q n φ + γᵢ k_B Tᵢ n₁)`. -/
  momentum : ω * (s.mass * n * vi) =
    k * (s.charge * n * φ + γi * ((kB * Ti : ℝ) : ℂ) * n₁)
  /-- The electron pressure balances the electric force, `γₑ k_B Tₑ n₁ = n q φ`. -/
  electrons : γe * ((kB * Te : ℝ) : ℂ) * n₁ = n * s.charge * φ

/-- The dispersion relation of ion sound in a quasineutral plasma is
`ω² = k² (γᵢ k_B Tᵢ + γₑ k_B Tₑ) / m`. -/
lemma exists_quasineutralSoundMode_iff (hk : k ≠ 0) (hn : n ≠ 0) (hq : s.charge ≠ 0) :
    (∃ n₁ vi φ, n₁ ≠ 0 ∧ IsQuasineutralSoundMode kB s Te Ti γe γi n k ω n₁ vi φ) ↔
      ω ^ 2 = ((k ^ 2 * ((γi * (kB * Ti) + γe * (kB * Te)) / s.mass) : ℝ) : ℂ) := by
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
  have hq' : (s.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hrhs : ω ^ 2 = ((k ^ 2 * ((γi * (kB * Ti) + γe * (kB * Te)) / s.mass) : ℝ) : ℂ) ↔
      ω ^ 2 * s.mass = k ^ 2 * (γi * ((kB * Ti : ℝ) : ℂ) + γe * ((kB * Te : ℝ) : ℂ)) := by
    rw [← eq_div_iff hm]
    refine Eq.congr_right ?_
    push_cast
    ring
  rw [hrhs]
  constructor
  · rintro ⟨n₁, vi, φ, hn₁, h1, h2, h3⟩
    refine mul_right_cancel₀ hn₁ ?_
    linear_combination s.mass * ω * h1 + k * h2 - k ^ 2 * h3
  · intro h
    refine ⟨1, ω / (k * n), γe * ((kB * Te : ℝ) : ℂ) / (n * s.charge), one_ne_zero, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h
    · field_simp

/-- For wavelengths much longer than the Debye length the phase speed of ion sound approaches that
in a quasineutral plasma with isothermal electrons. -/
lemma tendsto_ionSoundSpeedSq :
    Filter.Tendsto (ionSoundSpeedSq 𝓕 kB s Te Ti γi n) (nhds 0)
      (nhds ((γi * (kB * Ti) + kB * Te) / s.mass)) := by
  have h : ContinuousAt (ionSoundSpeedSq 𝓕 kB s Te Ti γi n) 0 := by
    unfold ionSoundSpeedSq
    refine ContinuousAt.div_const (continuousAt_const.add (continuousAt_const.div ?_ ?_)) _
    · fun_prop
    · positivity
  have h' := h.tendsto
  rwa [show ionSoundSpeedSq 𝓕 kB s Te Ti γi n 0 = (γi * (kB * Ti) + kB * Te) / s.mass by
    simp [ionSoundSpeedSq]] at h'

end Plasma
