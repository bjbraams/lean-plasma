/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DebyeLength
public import Mathlib.Analysis.Complex.Basic
/-!

# Ion sound in fluid models

The frequencies of slow longitudinal waves of the ions.

## i. Overview

In ion sound the ions move slowly and the electrons have time to reach equilibrium in the potential.
The pressure of the electrons gives the restoring force, and the ions give the inertia. Longitudinal
perturbations proportional to `exp (i (k x - ω t))` of a uniform plasma at rest are treated here.
The pressure of the ions responds adiabatically, so that the perturbation of the pressure is
`γ k_B T` times the perturbation of the density.

The linearized equations of the fluid models are the starting point, and the results are exact for
them. The ions are singly charged and have the density of the electrons. In kinetic theory ion sound
is weakly damped only if the ions are much colder than the electrons and much heavier. The
corresponding fast wave of the electrons is in `Alpha.Plasma.LangmuirMode`.

## ii. Key results

- `Plasma.exists_ionSoundMode_iff` : The relation for ion sound with the correction for charge
  separation.
- `Plasma.exists_quasineutralSoundMode_iff` : The relation for ion sound in a quasineutral plasma.

## iii. Table of contents

- A. Ion sound
- B. Quasineutral ion sound

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on electrostatic waves. [ref: nicholson_1983]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29, for the ion sound
  velocity in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism Complex

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {S : PlasmaSpecies} {Te Ti : Temperature}
  {γe γi k : ℝ} {ω : ℂ}

/-!

## A. Ion sound

-/

variable (𝓕 kB S) in
/-- The amplitudes `ni` of the ion density, `vi` of the ion velocity, `ne` of the electron density
and `φ` of the potential satisfy the linearized equations of ion sound. The ions are the species
`S`. The electrons have the opposite charge and are in equilibrium at temperature
`Te` in the potential. -/
structure IsIonSoundMode (Te Ti : Temperature) (γi k : ℝ) (ω ni vi ne φ : ℂ) : Prop where
  /-- The ion continuity equation `ω nᵢ = k n vᵢ`. -/
  continuity : ω * ni = k * S.numberDensity * vi
  /-- The ion momentum equation `ω m n vᵢ = k (q n φ + γᵢ k_B Tᵢ nᵢ)`. -/
  momentum : ω * (S.mass * S.numberDensity * vi) =
    k * (S.charge * S.numberDensity * φ + γi * ((kB * Ti : ℝ) : ℂ) * ni)
  /-- The Boltzmann relation of the electrons, `k_B Tₑ nₑ = n q φ`. -/
  electrons : ((kB * Te : ℝ) : ℂ) * ne = S.numberDensity * S.charge * φ
  /-- Poisson's equation `ε₀ k² φ = q (nᵢ - nₑ)`. -/
  poisson : 𝓕.ε₀ * k ^ 2 * φ = S.charge * (ni - ne)

variable (𝓕 kB S) in
/-- The squared phase speed of ion sound,
`(γᵢ k_B Tᵢ + k_B Tₑ / (1 + k² λ_D²)) / m`, with the Debye length of the electrons. -/
noncomputable def ionSoundSpeedSq (Te Ti : Temperature) (γi k : ℝ) : ℝ :=
  (γi * (kB * Ti) + kB * Te / (1 + k ^ 2 * S.debyeLength 𝓕 kB Te ^ 2)) / S.mass

/-- The squared frequency `k² c²` of ion sound as a quotient of polynomials in the parameters of the
plasma. -/
private lemma sq_mul_ionSoundSpeedSq_eq (hT : 0 < (Te : ℝ)) :
    k ^ 2 * ionSoundSpeedSq 𝓕 kB S Te Ti γi k =
      k ^ 2 * (γi * (kB * Ti) * (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te)) +
        kB * Te * (S.numberDensity * S.charge ^ 2)) /
          (S.mass * (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te))) := by
  have hε := 𝓕.ε₀_pos
  have hτ : 0 < (kB : ℝ) * Te := mul_pos kB.val_pos hT
  have hn₀ := S.numberDensity_pos
  have hq₀ := S.charge_ne_zero
  have hmR := S.mass_ne_zero
  have hl : S.debyeLength 𝓕 kB Te ^ 2 = 𝓕.ε₀ * (kB * Te) / (S.numberDensity * S.charge ^ 2) :=
    S.debyeLength_sq 𝓕 kB Te
  have hwR : 0 < S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te) := by positivity
  have h1 : 1 + k ^ 2 * (𝓕.ε₀ * (kB * Te) / (S.numberDensity * S.charge ^ 2)) =
      (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te)) /
        (S.numberDensity * S.charge ^ 2) := by
    field_simp
  rw [ionSoundSpeedSq, hl, h1]
  generalize (kB : ℝ) * Te = τ at *
  field_simp

/-- The dispersion relation of ion sound. There is a wave with a perturbed ion density if and only
if `ω² = k² c²`, where `c²` is the squared phase speed of ion sound at wavenumber `k`. -/
lemma exists_ionSoundMode_iff (hk : k ≠ 0)
    (hT : 0 < (Te : ℝ)) :
    (∃ ni vi ne φ, ni ≠ 0 ∧ IsIonSoundMode 𝓕 kB S Te Ti γi k ω ni vi ne φ) ↔
      ω ^ 2 = ((k ^ 2 * ionSoundSpeedSq 𝓕 kB S Te Ti γi k : ℝ) : ℂ) := by
  have hε := 𝓕.ε₀_pos
  have hτ : 0 < (kB : ℝ) * Te := mul_pos kB.val_pos hT
  have hn₀ := S.numberDensity_pos
  have hq₀ := S.charge_ne_zero
  have hwR : 0 < S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * (kB * Te) := by positivity
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hq' : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  have hτ' : ((kB * Te : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hw : (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ) : ℂ) ≠ 0 := by
    have := ofReal_ne_zero.mpr hwR.ne'
    push_cast at this ⊢
    exact this
  have hrhs : ω ^ 2 = ((k ^ 2 * ionSoundSpeedSq 𝓕 kB S Te Ti γi k : ℝ) : ℂ) ↔
      ω ^ 2 * (S.mass * (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ))) =
        k ^ 2 * (γi * ((kB * Ti : ℝ) : ℂ) *
          (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) +
            ((kB * Te : ℝ) : ℂ) * (S.numberDensity * S.charge ^ 2)) := by
    rw [sq_mul_ionSoundSpeedSq_eq hT, ← eq_div_iff (mul_ne_zero hm hw)]
    refine Eq.congr_right ?_
    push_cast
    rfl
  rw [hrhs]
  constructor
  · rintro ⟨ni, vi, ne, φ, hni, h1, h2, h3, h4⟩
    refine mul_right_cancel₀ hni ?_
    have h5 : ((kB * Te : ℝ) : ℂ) * S.charge * ni =
        (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) * φ := by
      linear_combination S.charge * h3 - ((kB * Te : ℝ) : ℂ) * h4
    linear_combination (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) *
      (S.mass * ω * h1 + k * h2) - k ^ 2 * S.numberDensity * S.charge * h5
  · intro h
    refine ⟨S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ),
      ω * (S.numberDensity * S.charge ^ 2 + k ^ 2 * 𝓕.ε₀ * ((kB * Te : ℝ) : ℂ)) /
        (k * S.numberDensity),
      S.numberDensity * S.charge ^ 2, ((kB * Te : ℝ) : ℂ) * S.charge, hw, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h
    · ring
    · ring

/-!

## B. Quasineutral ion sound

-/

variable (kB S) in
/-- The amplitudes `n₁` of the common perturbation of the ion and electron densities, `vi` of the
ion velocity and `φ` of the potential satisfy the linearized equations of ion sound in a
quasineutral plasma. The pressure of the electrons responds with the adiabatic index `γe`, and their
inertia is neglected. -/
structure IsQuasineutralSoundMode (Te Ti : Temperature) (γe γi k : ℝ) (ω n₁ vi φ : ℂ) :
    Prop where
  /-- The ion continuity equation `ω n₁ = k n vᵢ`. -/
  continuity : ω * n₁ = k * S.numberDensity * vi
  /-- The ion momentum equation `ω m n vᵢ = k (q n φ + γᵢ k_B Tᵢ n₁)`. -/
  momentum : ω * (S.mass * S.numberDensity * vi) =
    k * (S.charge * S.numberDensity * φ + γi * ((kB * Ti : ℝ) : ℂ) * n₁)
  /-- The electron pressure balances the electric force, `γₑ k_B Tₑ n₁ = n q φ`. -/
  electrons : γe * ((kB * Te : ℝ) : ℂ) * n₁ = S.numberDensity * S.charge * φ

/-- The dispersion relation of ion sound in a quasineutral plasma is
`ω² = k² (γᵢ k_B Tᵢ + γₑ k_B Tₑ) / m`. -/
lemma exists_quasineutralSoundMode_iff (hk : k ≠ 0) :
    (∃ n₁ vi φ, n₁ ≠ 0 ∧ IsQuasineutralSoundMode kB S Te Ti γe γi k ω n₁ vi φ) ↔
      ω ^ 2 = ((k ^ 2 * ((γi * (kB * Ti) + γe * (kB * Te)) / S.mass) : ℝ) : ℂ) := by
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hq' : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  have hrhs : ω ^ 2 = ((k ^ 2 * ((γi * (kB * Ti) + γe * (kB * Te)) / S.mass) : ℝ) : ℂ) ↔
      ω ^ 2 * S.mass = k ^ 2 * (γi * ((kB * Ti : ℝ) : ℂ) + γe * ((kB * Te : ℝ) : ℂ)) := by
    rw [← eq_div_iff hm]
    refine Eq.congr_right ?_
    push_cast
    ring
  rw [hrhs]
  constructor
  · rintro ⟨n₁, vi, φ, hn₁, h1, h2, h3⟩
    refine mul_right_cancel₀ hn₁ ?_
    linear_combination S.mass * ω * h1 + k * h2 - k ^ 2 * h3
  · intro h
    refine ⟨1, ω / (k * S.numberDensity), γe * ((kB * Te : ℝ) : ℂ) / (S.numberDensity * S.charge),
      one_ne_zero, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h
    · field_simp

/-- For wavelengths much longer than the Debye length the phase speed of ion sound approaches that
in a quasineutral plasma with isothermal electrons. -/
lemma tendsto_ionSoundSpeedSq :
    Filter.Tendsto (ionSoundSpeedSq 𝓕 kB S Te Ti γi) (nhds 0)
      (nhds ((γi * (kB * Ti) + kB * Te) / S.mass)) := by
  have h : ContinuousAt (ionSoundSpeedSq 𝓕 kB S Te Ti γi) 0 := by
    unfold ionSoundSpeedSq
    refine ContinuousAt.div_const (continuousAt_const.add (continuousAt_const.div ?_ ?_)) _
    · fun_prop
    · positivity
  have h' := h.tendsto
  rwa [show ionSoundSpeedSq 𝓕 kB S Te Ti γi 0 = (γi * (kB * Ti) + kB * Te) / S.mass by
    simp [ionSoundSpeedSq]] at h'

end Plasma
