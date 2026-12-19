/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.DriftWaveDispersion
public import Alpha.Plasma.DriftWaves.HasegawaMima
/-!

# Plane waves of the Hasegawa–Mima equation and of the fluid equations

The frequencies of drift waves in the reduced model and in the ion fluid model.

## i. Overview

The Hasegawa–Mima equation is written in units in which a length `ℓ`, the time `1 / (ε Ω)` and the
potential `ε σ T / e` are equal to one. Here `Ω = e B / m` is the gyrofrequency of the ions, `ε` is
the small parameter of the derivation from the fluid equations, and `σ = ℓ² / ρ²` with the sound
gyroradius `ρ = √(T / m) / |Ω|`. The periods of the plane have the length `2 π ℓ`. A density with
the scale length `L` has the coefficient `κ = ℓ / (ε L)`.

A plane wave with the wave numbers `k` and `l` in these units satisfies the equation if its
frequency is `κ l / (σ + k² + l²)`. In physical units the wave numbers are `k / ℓ` and `l / ℓ` and
the frequency is

`ω_* / (1 + (k² + l²) ρ² / ℓ²)`, `ω_* = (l / ℓ) T / (e B L)`.

This is the frequency of the drift wave of the linear equations for warm electrons and cold ions.
The small parameter cancels. More precisely, a plane wave is a solution of the Hasegawa–Mima
equation if and only if the same wave in physical units is the potential of a drift wave. A single
wave has no nonlinear term, so the amplitude is arbitrary.

## ii. Key results

- `Plasma.hasegawaMimaSize`, `Plasma.hasegawaMimaGradient` : The coefficients `σ` and `κ`.
- `Plasma.hasegawaMima_frequency_eq` : The frequency in physical units.
- `Plasma.isHasegawaMima_wave_iff_isDriftWave` : The equivalence for plane waves.

## iii. Table of contents

- A. The frequency in physical units
- B. The plane waves

## iv. References

* A. Hasegawa and K. Mima, Pseudo-three-dimensional turbulence in magnetized nonuniform plasma.
  [ref: hasegawa_mima_1978]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open PeriodicPlane

/-!

## A. The frequency in physical units

-/

/-- The coefficient `σ = ℓ² / ρ²` of the Hasegawa–Mima equation, where `ℓ` is the unit of length and
`ρ` is the sound gyroradius. -/
noncomputable def hasegawaMimaSize (ℓ T m e B : ℝ) : ℝ := (ℓ / soundGyroradius T m e B) ^ 2

/-- The coefficient `κ = ℓ / (ε L)` of the Hasegawa–Mima equation for a density with the scale
length `L`, where `ℓ` is the unit of length and `1 / (ε Ω)` is the unit of time. -/
noncomputable def hasegawaMimaGradient (ε ℓ L : ℝ) : ℝ := ℓ / (ε * L)

variable {ε ℓ L T m e B : ℝ}

/-- The sound gyroradius is positive. -/
lemma soundGyroradius_pos (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) :
    0 < soundGyroradius T m e B := by
  unfold soundGyroradius
  positivity

/-- The frequency `κ l / (σ + k² + l²)` in the unit `ε Ω` is the frequency of a drift wave with the
wave numbers `k / ℓ` and `l / ℓ`. -/
lemma hasegawaMima_frequency_eq (hε : ε ≠ 0) (hℓ : 0 < ℓ) (hL : L ≠ 0) (hT : 0 < T) (hm : 0 < m)
    (he : e ≠ 0) (hB : B ≠ 0) (k l : ℝ) :
    ε * (e * B / m) * (hasegawaMimaGradient ε ℓ L * l /
        (hasegawaMimaSize ℓ T m e B + k ^ 2 + l ^ 2)) =
      diamagneticFrequency (l / ℓ) T e B L /
        (1 + ((k / ℓ) ^ 2 + (l / ℓ) ^ 2) * soundGyroradius T m e B ^ 2) := by
  have h2 := soundGyroradius_sq (e := e) (B := B) hT hm
  have hρ := (soundGyroradius_pos hT hm he hB).ne'
  rw [hasegawaMimaGradient, hasegawaMimaSize, diamagneticFrequency]
  set r := soundGyroradius T m e B
  have h3 : 1 + ((k / ℓ) ^ 2 + (l / ℓ) ^ 2) * r ^ 2 = r ^ 2 / ℓ ^ 2 *
      ((ℓ / r) ^ 2 + k ^ 2 + l ^ 2) := by
    field_simp
    ring
  have h4 : (ℓ / r) ^ 2 + k ^ 2 + l ^ 2 ≠ 0 := by positivity
  rw [h3]
  generalize (ℓ / r) ^ 2 + k ^ 2 + l ^ 2 = D at h4
  rw [h2]
  field_simp

/-!

## B. The plane waves

-/

/-- A plane wave satisfies the Hasegawa–Mima equation if and only if the same wave in physical units
is the potential of a drift wave of the linear fluid equations. The unit of length is `ℓ`, the unit
of time is `1 / (ε Ω)` and the unit of the potential is `ε σ T / e`. -/
lemma isHasegawaMima_wave_iff_isDriftWave {n a ω : ℝ} {k l : ℤ} (hn : n ≠ 0) (hε : ε ≠ 0)
    (hℓ : 0 < ℓ) (hL : L ≠ 0) (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0)
    (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) :
    IsHasegawaMima (hasegawaMimaSize ℓ T m e B) (hasegawaMimaGradient ε ℓ L) (a • wave k l ω) ↔
      ∃ n₁ u v, IsDriftWave n L T m e B (fun t x y => ε * hasegawaMimaSize ℓ T m e B * T / e *
        (a • wave k l ω) (ε * (e * B / m) * t, x / ℓ, y / ℓ)) n₁ u v := by
  have h1 : (fun t x y => ε * hasegawaMimaSize ℓ T m e B * T / e *
      (a • wave k l ω) (ε * (e * B / m) * t, x / ℓ, y / ℓ)) =
      fun t x y : ℝ => ε * hasegawaMimaSize ℓ T m e B * T / e * a *
        Real.cos (k / ℓ * x + l / ℓ * y - ε * (e * B / m) * ω * t) := by
    funext t x y
    rw [smul_apply, wave_apply, ← mul_assoc]
    congr 2
    ring
  have h2 : (k / ℓ) ^ 2 + (l / ℓ) ^ 2 ≠ 0 := by
    rw [div_pow, div_pow, ← add_div]
    exact div_ne_zero hkl (pow_ne_zero 2 hℓ.ne')
  have hσ : 0 < hasegawaMimaSize ℓ T m e B :=
    pow_pos (div_pos hℓ (soundGyroradius_pos hT hm he hB)) 2
  rw [isHasegawaMima_wave_iff hσ.le ha hkl, h1, isDriftWave_iff hn hL hT hm he hB
    (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hε hσ.ne') hT.ne') he) ha) h2,
    ← hasegawaMima_frequency_eq hε hℓ hL hT hm he hB]
  exact (mul_right_injective₀ (mul_ne_zero hε (div_ne_zero (mul_ne_zero he hB) hm.ne'))).eq_iff.symm

end Plasma
