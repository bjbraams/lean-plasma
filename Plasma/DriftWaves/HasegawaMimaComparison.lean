/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.DriftWaves.DriftWaveDispersion
public import Plasma.DriftWaves.HasegawaMima
/-!

# Plane waves of the Hasegawa–Mima equation and of the fluid equations

## i. Overview

The Hasegawa–Mima equation is written in units in which the sound gyroradius
`ρ = √(T / m) / |Ω|`, the time `1 / (ε Ω)` and the potential `ε T / e` are equal to one. Here
`Ω = e B / m` is the gyrofrequency of the ions and `ε` is the small parameter of the derivation from
the fluid equations. A density with the scale length `L` has the coefficient `κ = ρ / (ε L)`.

A plane wave with the wave numbers `k` and `l` in these units satisfies the equation if its
frequency is `κ l / (1 + k² + l²)`. In physical units the wave numbers are `k / ρ` and `l / ρ` and
the frequency is

`ω_* / (1 + k² + l²)`, `ω_* = (l / ρ) T / (e B L)`.

This is the frequency of the drift wave of the linear equations for warm electrons and cold ions.
The small parameter cancels. More precisely, a plane wave is a solution of the Hasegawa–Mima
equation if and only if the same wave in physical units is the potential of a drift wave. A single
wave has no nonlinear term, so the amplitude is arbitrary.

## ii. Key results

- `Plasma.hasegawaMimaGradient` : The coefficient `κ`.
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

open PeriodicPlane

/-!

## A. The frequency in physical units

-/

/-- The coefficient `κ = ρ / (ε L)` of the Hasegawa–Mima equation for a density with the scale
length `L`, where `ρ` is the sound gyroradius and `1 / (ε Ω)` is the unit of time. -/
noncomputable def hasegawaMimaGradient (ε L T m e B : ℝ) : ℝ := soundGyroradius T m e B / (ε * L)

variable {ε L T m e B : ℝ}

/-- The sound gyroradius is positive. -/
lemma soundGyroradius_pos (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) :
    0 < soundGyroradius T m e B := by
  unfold soundGyroradius
  positivity

/-- The frequency `κ l / (1 + k² + l²)` in the unit `ε Ω` is the frequency of a drift wave with the
wave numbers `k / ρ` and `l / ρ`. -/
theorem hasegawaMima_frequency_eq (hε : ε ≠ 0) (hL : L ≠ 0) (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0)
    (hB : B ≠ 0) (k l : ℝ) :
    ε * (e * B / m) * (hasegawaMimaGradient ε L T m e B * l / (1 + k ^ 2 + l ^ 2)) =
      diamagneticFrequency (l / soundGyroradius T m e B) T e B L /
        (1 + ((k / soundGyroradius T m e B) ^ 2 + (l / soundGyroradius T m e B) ^ 2) *
          soundGyroradius T m e B ^ 2) := by
  have h2 := soundGyroradius_sq (e := e) (B := B) hT hm
  have hρ := (soundGyroradius_pos hT hm he hB).ne'
  rw [hasegawaMimaGradient, diamagneticFrequency]
  set r := soundGyroradius T m e B
  have h3 : 1 + ((k / r) ^ 2 + (l / r) ^ 2) * r ^ 2 = 1 + k ^ 2 + l ^ 2 := by
    field_simp
    ring
  have h4 : 1 + k ^ 2 + l ^ 2 ≠ 0 := by positivity
  rw [h3]
  field_simp at h2 ⊢
  linear_combination l * h2

/-!

## B. The plane waves

-/

/-- A plane wave satisfies the Hasegawa–Mima equation if and only if the same wave in physical units
is the potential of a drift wave of the linear fluid equations. The unit of length is the sound
gyroradius, the unit of time is `1 / (ε Ω)` and the unit of the potential is `ε T / e`. -/
theorem isHasegawaMima_wave_iff_isDriftWave {n a ω : ℝ} {k l : ℤ} (hn : n ≠ 0) (hε : ε ≠ 0)
    (hL : L ≠ 0) (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0)
    (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) :
    IsHasegawaMima (hasegawaMimaGradient ε L T m e B) (a • wave k l ω) ↔
      ∃ n₁ u v, IsDriftWave n L T m e B (fun t x y => ε * T / e * (a • wave k l ω)
        (ε * (e * B / m) * t, x / soundGyroradius T m e B, y / soundGyroradius T m e B))
          n₁ u v := by
  have hρ := (soundGyroradius_pos hT hm he hB).ne'
  have h1 : (fun t x y => ε * T / e * (a • wave k l ω)
      (ε * (e * B / m) * t, x / soundGyroradius T m e B, y / soundGyroradius T m e B)) =
      fun t x y : ℝ => ε * T / e * a * Real.cos (k / soundGyroradius T m e B * x +
        l / soundGyroradius T m e B * y - ε * (e * B / m) * ω * t) := by
    funext t x y
    rw [smul_apply, wave_apply, ← mul_assoc]
    congr 2
    ring
  have h2 : (k / soundGyroradius T m e B) ^ 2 + (l / soundGyroradius T m e B) ^ 2 ≠ 0 := by
    rw [div_pow, div_pow, ← add_div]
    exact div_ne_zero hkl (pow_ne_zero 2 hρ)
  rw [isHasegawaMima_wave_iff ha hkl, h1, isDriftWave_iff hn hL hT hm he hB
    (mul_ne_zero (div_ne_zero (mul_ne_zero hε hT.ne') he) ha) h2,
    ← hasegawaMima_frequency_eq hε hL hT hm he hB]
  exact (mul_right_injective₀ (mul_ne_zero hε (div_ne_zero (mul_ne_zero he hB) hm.ne'))).eq_iff.symm

end Plasma
