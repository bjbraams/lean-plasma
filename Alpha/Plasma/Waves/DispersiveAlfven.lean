/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.DriftWaveDispersion
public import Alpha.FluidDynamics.Magnetohydrodynamics.MagnetohydrodynamicWaves
public import Alpha.Plasma.InertialLength
/-!

# Inertial and kinetic Alfvén waves

Shear waves with a short wavelength across the field have a parallel electric field.

## i. Overview

The shear wave of an ideal conducting fluid has no electric field along the magnetic field. A
parallel field arises if the wavelength across the magnetic field is short. It is calculated here in
a reduced two-fluid model of low frequency in a uniform plasma with singly charged cold ions of mass
`m_i`, electrons of charge `q` and mass `m`, density `n` and magnetic field `B`.

The perturbations vary as `exp (i (k_⊥ x + k_∥ z - ω t))`. The fields are given by the potential `φ`
and the parallel component `A` of the vector potential, so that `E_∥ = -i k_∥ φ + i ω A`. This
excludes the compression of the magnetic field and is valid for a small ratio of the pressure to the
magnetic pressure. The parallel current is carried by the electrons, `J = q n u`, and satisfies
`k_⊥² A = μ₀ J`. The ions have the polarization current across the magnetic field, which balances
the divergence of the parallel current. This assumes a frequency far below the ion gyrofrequency.
These relations between the amplitudes are assumed. They are not derived from the equations of the
two fluids.

The electrons are described in two separate orderings.

- If the phase speed `ω / k_∥` is large compared with the electron thermal speed, then the pressure
  is negligible and the parallel electric field balances the electron inertia. The inertial Alfvén
  wave has `ω² (1 + k_⊥² d²) = k_∥² v_A²` with the electron inertial length `d`.
- If the phase speed is small compared with the electron thermal speed, then the inertia is
  negligible and the parallel electric field balances the pressure of isothermal electrons. The
  kinetic Alfvén wave has `ω² = k_∥² v_A² (1 + k_⊥² ρ_s²)`, where `ρ_s` is the gyroradius of ions
  with the electron temperature.

The parallel electric fields have opposite signs. Relative to the perpendicular field they are
`k_∥ k_⊥ d² / (1 + k_⊥² d²)` in the first case and `-k_∥ k_⊥ ρ_s²` in the second.

A model with both effects gives `ω² (1 + k_⊥² d²) = k_∥² v_A² (1 + k_⊥² ρ_s²)`. Its parallel
electric field vanishes for `d = ρ_s`, where the thermal speed `√(k_B T / m)` of the electrons is
equal to the Alfvén speed. The ratio `ρ_s² / d²` is `k_B T / (m v_A²)`, so that the inertial
ordering belongs to a low and the kinetic ordering to a high ratio of these speeds. In the kinetic
ordering the electrons are treated as an isothermal fluid. Landau damping and the finite gyroradius
of warm ions are not included.

## ii. Key results

- `Plasma.IsShearAlfvenField` : The equations that are common to the two orderings.
- `Plasma.exists_inertialAlfvenMode_iff`, `Plasma.exists_kineticAlfvenMode_iff` : The dispersion
  relations.
- `Plasma.IsInertialAlfvenMode.parallelField`, `Plasma.IsKineticAlfvenMode.parallelField` : The
  parallel electric fields.
- `Plasma.exists_warmAlfvenMode_iff`, `Plasma.IsWarmAlfvenMode.parallelField` : The model with both
  effects.
- `Plasma.soundGyroradius_div_inertialLength_sq` : The parameter that separates the orderings.

## iii. Table of contents

- A. The equations
- B. The electric field and the current
- C. The electrons with inertia and pressure
- D. The two orderings
- E. The comparison of the orderings

## iv. References

* D. G. Swanson, Plasma Waves, second edition, on low-frequency waves in a warm plasma.
  [ref: swanson_2003]
* R. D. Hazeltine and F. L. Waelbroeck, The Framework of Plasma Physics.
  [ref: hazeltine_waelbroeck_2004]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Electromagnetism

/-!

## A. The equations

-/

/-- The amplitudes of the potential `φ`, the parallel vector potential `A`, the parallel electric
field `E`, the parallel velocity `u` and the density `n₁` of the electrons satisfy the equations
that are common to the two orderings. The density of mass is `n m_i`. -/
structure IsShearAlfvenField (𝓕 : FreeSpace) (S : PlasmaSpecies) (mi B kperp kpar : ℝ)
    (ω φ A E u n₁ : ℂ) : Prop where
  /-- The parallel electric field in terms of the potentials. -/
  field : E = -I * kpar * φ + I * ω * A
  /-- Ampère's law for the parallel current `q n u`. -/
  ampere : kperp ^ 2 * A = 𝓕.μ₀ * (S.charge * S.numberDensity * u)
  /-- The divergence of the parallel current balances that of the polarization current of the
  ions. -/
  current : kpar * (S.charge * S.numberDensity * u) =
    ω * (S.numberDensity * mi / B ^ 2 : ℝ) * kperp ^ 2 * φ
  /-- The conservation of the number of electrons. -/
  continuity : ω * n₁ = kpar * S.numberDensity * u

/-- The equations with electron inertia and without electron pressure. -/
structure IsInertialAlfvenMode (𝓕 : FreeSpace) (S : PlasmaSpecies) (mi B kperp kpar : ℝ)
    (ω φ A E u n₁ : ℂ) : Prop extends
    IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁ where
  /-- The parallel electric field accelerates the electrons. -/
  electrons : -I * ω * (S.mass * S.numberDensity * u) = S.charge * S.numberDensity * E

/-- The equations with the pressure of isothermal electrons and without electron inertia. -/
structure IsKineticAlfvenMode (𝓕 : FreeSpace) (kB : BoltzmannConstant) (S : PlasmaSpecies)
    (T : Temperature) (mi B kperp kpar : ℝ) (ω φ A E u n₁ : ℂ) : Prop extends
    IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁ where
  /-- The parallel electric field balances the pressure gradient of the electrons. -/
  electrons : 0 = S.charge * S.numberDensity * E - I * kpar * ((kB * T : ℝ) * n₁)

/-- The equations with the inertia and the pressure of isothermal electrons. -/
structure IsWarmAlfvenMode (𝓕 : FreeSpace) (kB : BoltzmannConstant) (S : PlasmaSpecies)
    (T : Temperature) (mi B kperp kpar : ℝ) (ω φ A E u n₁ : ℂ) : Prop extends
    IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁ where
  /-- The parallel momentum balance of the electrons. -/
  electrons : -I * ω * (S.mass * S.numberDensity * u) =
    S.charge * S.numberDensity * E - I * kpar * ((kB * T : ℝ) * n₁)

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {S : PlasmaSpecies} {T : Temperature}
  {mi B kperp kpar : ℝ} {ω φ A E u n₁ : ℂ}

/-!

## B. The electric field and the current

-/

/-- The relation between the two potentials, `ω φ = k_∥ v_A² A`. -/
lemma IsShearAlfvenField.potential_eq (h : IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁)
    (hk : kperp ≠ 0) (hρ : S.numberDensity * mi ≠ 0) (hB : B ≠ 0) :
    ω * φ = kpar * (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ) * A := by
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  have hk' : (kperp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn' : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr (left_ne_zero_of_mul hρ)
  have hmi' : (mi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (right_ne_zero_of_mul hρ)
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB
  have h1 := h.ampere
  have h2 := h.current
  have h3 : (kperp : ℂ) ^ 2 * (kpar * A) =
      kperp ^ 2 * (𝓕.μ₀ * (S.numberDensity * mi / B ^ 2) * (ω * φ)) := by
    push_cast at h2
    linear_combination (kpar : ℂ) * h1 + (𝓕.μ₀ : ℂ) * h2
  have h4 := mul_left_cancel₀ (pow_ne_zero 2 hk') h3
  have h5 : (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ) *
      (𝓕.μ₀ * (S.numberDensity * mi / B ^ 2)) = 1 := by
    rw [alfvenSpeedSq]
    push_cast
    field_simp
  linear_combination -(ω * φ) * h5 - (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ) * h4

/-- The parallel electric field measures the deviation of the frequency from that of the ideal
shear wave. -/
lemma IsShearAlfvenField.mul_field (h : IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁)
    (hk : kperp ≠ 0) (hρ : S.numberDensity * mi ≠ 0) (hB : B ≠ 0) :
    ω * E = I * (ω ^ 2 - kpar ^ 2 * (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ)) * A := by
  rw [h.field]
  linear_combination -(I * (kpar : ℂ)) * h.potential_eq hk hρ hB

/-- In an ideal fluid, without a parallel electric field, the frequency is that of the shear
wave. -/
lemma IsShearAlfvenField.ideal (h : IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A 0 u n₁)
    (hk : kperp ≠ 0) (hρ : S.numberDensity * mi ≠ 0) (hB : B ≠ 0) (hA : A ≠ 0) :
    ω ^ 2 = ((kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ) : ℂ) := by
  have h1 := h.mul_field hk hρ hB
  rw [mul_zero, eq_comm, mul_eq_zero, or_iff_left hA, mul_eq_zero, or_iff_right I_ne_zero,
    sub_eq_zero] at h1
  rw [h1]
  push_cast
  rfl

/-!

## C. The electrons with inertia and pressure

-/

/-- The parallel electric field that follows from the equation of motion of electrons with the
inertia `M` and the thermal energy `K` per particle. -/
private lemma mul_field_of_electronMomentum {M K : ℝ}
    (h : IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁)
    (he : -I * ω * (M * S.numberDensity * u) =
      S.charge * S.numberDensity * E - I * kpar * (K * n₁)) :
    ω * E = I * (kpar ^ 2 * (K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ) -
      ω ^ 2 * (M / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ)) * kperp ^ 2 * A := by
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  have hn' : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hq' : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  have h1 := h.ampere
  have h2 := h.continuity
  push_cast
  field_simp
  linear_combination (-(ω * (𝓕.μ₀ : ℂ) * S.charge)) * he + I * kpar * K * 𝓕.μ₀ * S.charge * h2 -
    I * (kpar ^ 2 * K - ω ^ 2 * M) * h1

/-- The solutions for electrons with the inertia `M` and the thermal energy `K` per particle. One of
these numbers vanishes in each of the two orderings. -/
private lemma electronModel (hk : kperp ≠ 0) (hkpar : kpar ≠ 0) (hmi : 0 < mi)
    (hB : B ≠ 0) {M K : ℝ} (hK : 0 ≤ K) :
    ((∃ φ A E u n₁, A ≠ 0 ∧ IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁ ∧
        -I * ω * (M * S.numberDensity * u) = S.charge * S.numberDensity * E - I * kpar * (K * n₁)) ↔
      ω ^ 2 * (1 + kperp ^ 2 * (M / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ)) =
        kpar ^ 2 * ((alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ) +
          kperp ^ 2 * (K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ))) ∧
    ∀ φ A E u n₁, IsShearAlfvenField 𝓕 S mi B kperp kpar ω φ A E u n₁ → ω ≠ 0 →
      -I * ω * (M * S.numberDensity * u) = S.charge * S.numberDensity * E - I * kpar * (K * n₁) →
      ω * E = I * (kpar ^ 2 * (K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ) -
        ω ^ 2 * (M / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) : ℝ)) * kperp ^ 2 * A := by
  have hμR := 𝓕.μ₀_pos
  have hn := S.numberDensity_pos
  have hq := S.charge_ne_zero
  have hρ : S.numberDensity * mi ≠ 0 := (mul_pos S.numberDensity_pos hmi).ne'
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμR.ne'
  have hn' : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hq' : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  have hk' : (kperp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hkpar' : (kpar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hkpar
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB
  have hmi' : (mi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hmi.ne'
  have hv : 0 < alfvenSpeedSq 𝓕 B (S.numberDensity * mi) := by
    rw [alfvenSpeedSq]
    positivity
  have hv' : (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  refine ⟨⟨?_, fun h => ?_⟩, fun φ A E u n₁ h _ he =>
    mul_field_of_electronMomentum h he⟩
  · rintro ⟨φ, A, E, u, n₁, hA, h, he⟩
    have h1 := mul_field_of_electronMomentum h he
    rw [h.mul_field hk hρ hB] at h1
    have h2 : I * A ≠ 0 := mul_ne_zero I_ne_zero hA
    refine mul_left_cancel₀ h2 ?_
    linear_combination h1
  · have hω : ω ≠ 0 := by
      rintro rfl
      have h1 : ((kpar ^ 2 * (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) +
          kperp ^ 2 * (K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)))) : ℝ) : ℂ) = 0 := by
        rw [zero_pow two_ne_zero, zero_mul] at h
        rw [h]
        push_cast
        ring
      have h2 := ofReal_eq_zero.mp h1
      have h3 : 0 < kpar ^ 2 * (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) +
          kperp ^ 2 * (K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)))) := by positivity
      exact h3.ne' h2
    set v : ℂ := (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ) with hvdef
    have hvμ : v * (𝓕.μ₀ * (S.numberDensity * mi / B ^ 2)) = 1 := by
      rw [hvdef, alfvenSpeedSq]
      push_cast
      field_simp
    refine ⟨kpar * v / ω, 1, -I * kpar * (kpar * v / ω) + I * ω * 1,
      kperp ^ 2 / (𝓕.μ₀ * S.charge * S.numberDensity),
      kpar * S.numberDensity * (kperp ^ 2 / (𝓕.μ₀ * S.charge * S.numberDensity)) / ω,
      one_ne_zero, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · field_simp
    · push_cast
      field_simp
      field_simp at hvμ
      linear_combination -hvμ
    · field_simp
    · push_cast at h
      field_simp at h ⊢
      linear_combination -h

/-- The parallel electric field in the model with the squared lengths `D` for the inertia and `R`
for the pressure, if the dispersion relation holds. -/
private lemma field_eq_of_dispersion {k l v D R : ℂ} (hω : ω ≠ 0) (hD : 1 + k ^ 2 * D ≠ 0)
    (h1 : ω * E = I * (l ^ 2 * (v * R) - ω ^ 2 * D) * k ^ 2 * A) (h2 : ω * φ = l * v * A)
    (h3 : ω ^ 2 * (1 + k ^ 2 * D) = l ^ 2 * (v + k ^ 2 * (v * R))) :
    E = l * k * (D - R) / (1 + k ^ 2 * D) * (-I * k * φ) := by
  rw [div_mul_eq_mul_div, eq_div_iff hD]
  refine mul_left_cancel₀ hω ?_
  linear_combination (1 + k ^ 2 * D) * h1 - I * k ^ 2 * A * D * h3 + I * l * k ^ 2 * (D - R) * h2

/-- The product of the squared Alfvén speed and the squared ion sound gyroradius. -/
private lemma alfvenSpeedSq_mul_soundGyroradius_sq (S : PlasmaSpecies) (𝓕 : FreeSpace)
    (hmi : 0 < mi) (hB : B ≠ 0) {K : ℝ} (hK : 0 < K) :
    alfvenSpeedSq 𝓕 B (S.numberDensity * mi) * soundGyroradius K mi S.charge B ^ 2 =
      K / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) := by
  have hμ := 𝓕.μ₀_pos
  rw [soundGyroradius_sq hK hmi, alfvenSpeedSq]
  field_simp

/-- A frequency that satisfies one of the dispersion relations is not zero. -/
private lemma frequency_ne_zero {x y : ℝ} (hy : 0 < y) (h : ω ^ 2 * (x : ℂ) = (y : ℂ)) :
    ω ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, zero_mul, eq_comm, ofReal_eq_zero] at h
  exact hy.ne' h

/-!

## D. The two orderings

-/

/-- The dispersion relation of the inertial Alfvén wave, `ω² (1 + k_⊥² d²) = k_∥² v_A²`, where `d`
is the inertial length of the electrons. -/
lemma exists_inertialAlfvenMode_iff (hk : kperp ≠ 0) (hkpar : kpar ≠ 0)
    (hmi : 0 < mi) (hB : B ≠ 0) :
    (∃ φ A E u n₁, A ≠ 0 ∧ IsInertialAlfvenMode 𝓕 S mi B kperp kpar ω φ A E u n₁) ↔
      ω ^ 2 * (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2 : ℝ) =
        (kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ) := by
  have h := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := S.mass) le_rfl).1
  rw [S.inertialLength_sq 𝓕]
  refine Iff.trans ?_ (h.trans ?_)
  · refine exists_congr fun φ => exists_congr fun A => exists_congr fun E => exists_congr fun u =>
      exists_congr fun n₁ => and_congr_right fun _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · rw [h.electrons]
      simp
    · rw [h.2]
      simp
  · push_cast
    simp

/-- The dispersion relation of the kinetic Alfvén wave, `ω² = k_∥² v_A² (1 + k_⊥² ρ_s²)`, where
`ρ_s` is the gyroradius of the ions for the temperature of the electrons. -/
lemma exists_kineticAlfvenMode_iff (hT : 0 < (T : ℝ)) (hk : kperp ≠ 0) (hkpar : kpar ≠ 0)
    (hmi : 0 < mi) (hB : B ≠ 0) :
    (∃ φ A E u n₁, A ≠ 0 ∧ IsKineticAlfvenMode 𝓕 kB S T mi B kperp kpar ω φ A E u n₁) ↔
      ω ^ 2 = (kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) *
        (1 + kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2) : ℝ) := by
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have h := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := 0) hK.le).1
  rw [← alfvenSpeedSq_mul_soundGyroradius_sq S 𝓕 hmi hB hK] at h
  refine Iff.trans ?_ (h.trans ?_)
  · refine exists_congr fun φ => exists_congr fun A => exists_congr fun E => exists_congr fun u =>
      exists_congr fun n₁ => and_congr_right fun _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · rw [← h.electrons]
      simp
    · rw [← h.2]
      simp
  · push_cast
    simp only [zero_div, mul_zero, add_zero, mul_one]
    rw [mul_assoc, mul_add (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ), mul_one,
      mul_left_comm (_ ^ 2 : ℂ)]

/-- The dispersion relation with the inertia and the pressure of the electrons,
`ω² (1 + k_⊥² d²) = k_∥² v_A² (1 + k_⊥² ρ_s²)`. -/
lemma exists_warmAlfvenMode_iff (hT : 0 < (T : ℝ)) (hk : kperp ≠ 0) (hkpar : kpar ≠ 0)
    (hmi : 0 < mi) (hB : B ≠ 0) :
    (∃ φ A E u n₁, A ≠ 0 ∧ IsWarmAlfvenMode 𝓕 kB S T mi B kperp kpar ω φ A E u n₁) ↔
      ω ^ 2 * (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2 : ℝ) =
        (kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) *
          (1 + kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2) : ℝ) := by
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have h := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := S.mass) hK.le).1
  rw [← alfvenSpeedSq_mul_soundGyroradius_sq S 𝓕 hmi hB hK, ← S.inertialLength_sq 𝓕] at h
  refine Iff.trans ?_ (h.trans ?_)
  · exact exists_congr fun φ => exists_congr fun A => exists_congr fun E => exists_congr fun u =>
      exists_congr fun n₁ => and_congr_right fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  · push_cast
    rw [mul_assoc ((kpar : ℂ) ^ 2), mul_add (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℂ), mul_one,
      mul_left_comm ((kperp : ℂ) ^ 2)]

/-!

## E. The comparison of the orderings

-/

/-- The squared Alfvén speed is positive. -/
private lemma alfvenSpeedSq_pos (S : PlasmaSpecies) (𝓕 : FreeSpace) (hmi : 0 < mi) (hB : B ≠ 0) :
    0 < alfvenSpeedSq 𝓕 B (S.numberDensity * mi) := by
  have hn := S.numberDensity_pos
  have hμ := 𝓕.μ₀_pos
  rw [alfvenSpeedSq]
  positivity

/-- The parallel electric field of the inertial Alfvén wave relative to the perpendicular field
`-i k_⊥ φ` is `k_∥ k_⊥ d² / (1 + k_⊥² d²)`. -/
lemma IsInertialAlfvenMode.parallelField
    (h : IsInertialAlfvenMode 𝓕 S mi B kperp kpar ω φ A E u n₁) (hk : kperp ≠ 0) (hkpar : kpar ≠ 0)
    (hmi : 0 < mi) (hB : B ≠ 0)
    (hA : A ≠ 0) :
    E = (kpar * kperp * S.inertialLength 𝓕 ^ 2 / (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) : ℝ) *
      (-I * kperp * φ) := by
  have hv := alfvenSpeedSq_pos S 𝓕 hmi hB
  have hdis := (exists_inertialAlfvenMode_iff hk hkpar hmi hB).mp ⟨φ, A, E, u, n₁, hA, h⟩
  have hω := frequency_ne_zero (by positivity) hdis
  have h1 := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := S.mass) le_rfl).2
    φ A E u n₁ h.1 hω (by rw [h.electrons]; simp)
  rw [← S.inertialLength_sq 𝓕] at h1
  have hD : (1 : ℂ) + kperp ^ 2 * (S.inertialLength 𝓕 ^ 2 : ℝ) ≠ 0 := by
    have : 0 < 1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h2 := field_eq_of_dispersion (v := (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ))
    (R := 0) hω hD
    (by rw [h1]; simp) (h.potential_eq hk (mul_pos S.numberDensity_pos hmi).ne' hB)
    (by push_cast at hdis ⊢; rw [hdis]; ring)
  rw [h2]
  push_cast
  ring

/-- The parallel electric field of the kinetic Alfvén wave relative to the perpendicular field
`-i k_⊥ φ` is `-k_∥ k_⊥ ρ_s²`. It is opposite to that of the inertial wave. -/
lemma IsKineticAlfvenMode.parallelField (hT : 0 < (T : ℝ))
    (h : IsKineticAlfvenMode 𝓕 kB S T mi B kperp kpar ω φ A E u n₁) (hk : kperp ≠ 0)
    (hkpar : kpar ≠ 0) (hmi : 0 < mi) (hB : B ≠ 0)
    (hA : A ≠ 0) :
    E = (-(kpar * kperp * soundGyroradius (kB * T) mi S.charge B ^ 2) : ℝ) *
      (-I * kperp * φ) := by
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hv := alfvenSpeedSq_pos S 𝓕 hmi hB
  have hdis := (exists_kineticAlfvenMode_iff hT hk hkpar hmi hB).mp ⟨φ, A, E, u, n₁, hA, h⟩
  have hdis' := hdis
  rw [← mul_one (ω ^ 2), ← ofReal_one] at hdis'
  have hω := frequency_ne_zero (by positivity) hdis'
  have h1 := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := 0) hK.le).2
    φ A E u n₁ h.1 hω (by rw [← h.electrons]; simp)
  rw [← alfvenSpeedSq_mul_soundGyroradius_sq S 𝓕 hmi hB hK] at h1
  have h2 := field_eq_of_dispersion (D := 0)
    (R := (soundGyroradius (kB * T) mi S.charge B ^ 2 : ℝ)) (k := kperp)
    (v := (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ)) hω (by simp) (by rw [h1]; push_cast; simp)
    (h.potential_eq hk (mul_pos S.numberDensity_pos hmi).ne' hB) (by rw [hdis]; push_cast; ring)
  rw [h2]
  push_cast
  ring

/-- The parallel electric field in the model with the inertia and the pressure of the electrons. -/
lemma IsWarmAlfvenMode.parallelField (hT : 0 < (T : ℝ))
    (h : IsWarmAlfvenMode 𝓕 kB S T mi B kperp kpar ω φ A E u n₁) (hk : kperp ≠ 0) (hkpar : kpar ≠ 0)
    (hmi : 0 < mi) (hB : B ≠ 0)
    (hA : A ≠ 0) :
    E = (kpar * kperp * (S.inertialLength 𝓕 ^ 2 - soundGyroradius (kB * T) mi S.charge B ^ 2) /
      (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) : ℝ) * (-I * kperp * φ) := by
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hv := alfvenSpeedSq_pos S 𝓕 hmi hB
  have hdis := (exists_warmAlfvenMode_iff hT hk hkpar hmi hB).mp ⟨φ, A, E, u, n₁, hA, h⟩
  have hω := frequency_ne_zero (by positivity) hdis
  have h1 := (electronModel (S := S) (𝓕 := 𝓕) (ω := ω) hk hkpar hmi hB (M := S.mass) hK.le).2
    φ A E u n₁ h.1 hω h.electrons
  rw [← alfvenSpeedSq_mul_soundGyroradius_sq S 𝓕 hmi hB hK, ← S.inertialLength_sq 𝓕] at h1
  have hD : (1 : ℂ) + kperp ^ 2 * (S.inertialLength 𝓕 ^ 2 : ℝ) ≠ 0 := by
    have : 0 < 1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h2 := field_eq_of_dispersion (v := (alfvenSpeedSq 𝓕 B (S.numberDensity * mi) : ℝ))
    (R := (soundGyroradius (kB * T) mi S.charge B ^ 2 : ℝ)) hω hD
    (by rw [h1]; push_cast; ring) (h.potential_eq hk (mul_pos S.numberDensity_pos hmi).ne' hB)
    (by push_cast at hdis ⊢; rw [hdis]; ring)
  rw [h2]
  push_cast
  ring

/-- The parameter that separates the orderings is the squared ratio of the isothermal sound speed
`√(k_B T / m)` of the electrons and the Alfvén speed. -/
lemma soundGyroradius_div_inertialLength_sq (S : PlasmaSpecies) (𝓕 : FreeSpace)
    (kB : BoltzmannConstant) (hT : 0 < (T : ℝ)) (hmi : 0 < mi) (hB : B ≠ 0) :
    soundGyroradius (kB * T) mi S.charge B ^ 2 / S.inertialLength 𝓕 ^ 2 =
      kB * T / S.mass / alfvenSpeedSq 𝓕 B (S.numberDensity * mi) := by
  have hn := S.numberDensity_pos
  have hq := S.charge_ne_zero
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hμ := 𝓕.μ₀_pos
  have hm := S.mass_pos
  rw [soundGyroradius_sq hK hmi, S.inertialLength_sq 𝓕, alfvenSpeedSq]
  field_simp

/-- The consistency of the inertial ordering. For the inertial Alfvén wave the ratio
`k_∥² (k_B T / m) / ω²` of the neglected pressure to the inertia is `(ρ_s² / d²) (1 + k_⊥² d²)`. It
bounds the relative correction `k_⊥² ρ_s²` of `ω²` by the pressure. -/
lemma inertialOrdering {W : ℝ} (hT : 0 < (T : ℝ)) (hkpar : kpar ≠ 0) (hmi : 0 < mi) (hB : B ≠ 0)
    (hW : W * (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) =
      kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi)) :
    kpar ^ 2 * (kB * T / S.mass) / W =
        soundGyroradius (kB * T) mi S.charge B ^ 2 / S.inertialLength 𝓕 ^ 2 *
          (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) ∧
      kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2 ≤
        kpar ^ 2 * (kB * T / S.mass) / W := by
  have hv := alfvenSpeedSq_pos S 𝓕 hmi hB
  have hd : 0 < S.inertialLength 𝓕 ^ 2 := pow_pos (S.inertialLength_pos 𝓕) 2
  have h1 : W = kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) /
      (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) := by
    rw [eq_div_iff (by positivity), hW]
  have h2 : kpar ^ 2 * (kB * T / S.mass) / W =
      soundGyroradius (kB * T) mi S.charge B ^ 2 / S.inertialLength 𝓕 ^ 2 *
        (1 + kperp ^ 2 * S.inertialLength 𝓕 ^ 2) := by
    rw [soundGyroradius_div_inertialLength_sq S 𝓕 kB hT hmi hB, h1]
    field_simp
  refine ⟨h2, ?_⟩
  rw [h2, mul_add, mul_one]
  have h3 : soundGyroradius (kB * T) mi S.charge B ^ 2 / S.inertialLength 𝓕 ^ 2 *
      (kperp ^ 2 * S.inertialLength 𝓕 ^ 2) =
        kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
    ring
  rw [h3]
  exact le_add_of_nonneg_left (by positivity)

/-- The consistency of the kinetic ordering. For the kinetic Alfvén wave the ratio
`ω² / (k_∥² k_B T / m)` of the neglected inertia to the pressure is `(d² / ρ_s²) (1 + k_⊥² ρ_s²)`.
It bounds the relative correction `k_⊥² d²` by the inertia. -/
lemma kineticOrdering {W : ℝ} (hT : 0 < (T : ℝ)) (hkpar : kpar ≠ 0) (hmi : 0 < mi) (hB : B ≠ 0)
    (hW : W = kpar ^ 2 * alfvenSpeedSq 𝓕 B (S.numberDensity * mi) *
      (1 + kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2)) :
    W / (kpar ^ 2 * (kB * T / S.mass)) =
        S.inertialLength 𝓕 ^ 2 / soundGyroradius (kB * T) mi S.charge B ^ 2 *
          (1 + kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2) ∧
      kperp ^ 2 * S.inertialLength 𝓕 ^ 2 ≤ W / (kpar ^ 2 * (kB * T / S.mass)) := by
  have hq := S.charge_ne_zero
  have hK : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hv := alfvenSpeedSq_pos S 𝓕 hmi hB
  have hm := S.mass_pos
  have hg : 0 < soundGyroradius (kB * T) mi S.charge B ^ 2 := by
    rw [soundGyroradius_sq hK hmi]
    positivity
  have h2 : W / (kpar ^ 2 * (kB * T / S.mass)) =
      S.inertialLength 𝓕 ^ 2 / soundGyroradius (kB * T) mi S.charge B ^ 2 *
        (1 + kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2) := by
    rw [← inv_div (soundGyroradius _ _ _ _ ^ 2),
      soundGyroradius_div_inertialLength_sq S 𝓕 kB hT hmi hB, hW]
    field_simp
  refine ⟨h2, ?_⟩
  rw [h2, mul_add, mul_one]
  have h3 : S.inertialLength 𝓕 ^ 2 / soundGyroradius (kB * T) mi S.charge B ^ 2 *
      (kperp ^ 2 * soundGyroradius (kB * T) mi S.charge B ^ 2) =
        kperp ^ 2 * S.inertialLength 𝓕 ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hg.ne']
    ring
  rw [h3]
  exact le_add_of_nonneg_left (by positivity)

end Plasma
