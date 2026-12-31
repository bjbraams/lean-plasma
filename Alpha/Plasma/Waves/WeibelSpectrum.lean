/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.WeibelInstability
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionSquare
/-!

# Growing transverse waves do not oscillate

The unstable roots of an anisotropic plasma have frequency zero.

## i. Overview

A transverse wave in a plasma without a magnetic field, with a bi-Maxwellian velocity distribution,
has the dispersion relation

`ω² - c² k² - ω_p² (1 - A (1 + ζ Z(ζ))) = 0`, with `ζ = ω / (k v_T)`,

where `A = T₁ / T₂` is the ratio of the temperatures across and along the wavevector. For a growing
wave `1 + ζ Z(ζ)` is the mean value of `t² / (t² - ζ²)` with the weight `exp (-t²)`. Its imaginary
part has the sign of the imaginary part of `ω²`. The two terms of the dispersion relation that
depend on `ω` therefore have imaginary parts of the same sign, and both vanish. This shows that `ω²`
is real and that the frequency of a growing wave is imaginary.

The Weibel instability thus grows without oscillations. The criterion
`c² k² < ω_p² (T₁ / T₂ - 1)` for purely growing waves is the criterion for all growing waves, and a
plasma with `T₁ ≤ T₂` is stable for transverse waves of this polarization.

## ii. Key results

- `Plasma.transverseDispersion_eq_zero_re` : Growing waves have a purely imaginary frequency.
- `Plasma.existsUnique_growing_transverseDispersion_iff` : The criterion for all growing waves.
- `ClassicalMechanics.ChargedParticle.weibel_stable_iff` : Stability for all wavenumbers.

## iii. Table of contents

- A. The frequency of a growing wave
- B. The criterion for instability

## iv. References

* E. S. Weibel, Spontaneously growing transverse waves in a plasma due to an anisotropic velocity
  distribution, Physical Review Letters 2, 83 (1959). [ref: weibel_1959]
-/

@[expose] public section

open ClassicalMechanics
open KineticTheory
open Complex Electromagnetism

namespace Plasma

variable {c P A v k : ℝ} {ω : ℂ}

/-!

## A. The frequency of a growing wave

-/

/-- A growing solution of the dispersion relation of transverse waves does not oscillate. -/
lemma transverseDispersion_eq_zero_re (hv : 0 < v) (hk : 0 < k) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hω : 0 < ω.im) (h : transverseDispersion c P A v k ω = 0) : ω.re = 0 := by
  have hkv := mul_pos hk hv
  set ζ : ℂ := ω / (k * v) with hζ
  have hζω : ω = ((k * v : ℝ) : ℂ) * ζ := by
    have h1 : (k : ℂ) * v ≠ 0 := by exact_mod_cast hkv.ne'
    rw [hζ]
    push_cast
    exact (mul_div_cancel₀ ω h1).symm
  have hζim : 0 < ζ.im := by
    rw [hζω, im_ofReal_mul] at hω
    exact (mul_pos_iff_of_pos_left hkv).mp hω
  obtain ⟨d, hd, h1⟩ := exists_im_one_add_mul_plasmaDispersion hζim
  have h2 := congrArg Complex.im h
  have h3 : transverseDispersion c P A v k ω = ((((k * v) ^ 2 : ℝ) : ℂ) * ζ ^ 2 -
      (((c * k) ^ 2 + P : ℝ) : ℂ)) + ((P * A : ℝ) : ℂ) * (1 + ζ * plasmaDispersion ζ) := by
    rw [transverseDispersion, ← hζ]
    nth_rewrite 1 [hζω]
    push_cast
    ring
  rw [h3, add_im, sub_im, im_ofReal_mul, im_ofReal_mul, ofReal_im, h1, zero_im] at h2
  have h4 : (ζ ^ 2).im = 0 := by
    have h5 : ((k * v) ^ 2 + P * A * d) * (ζ ^ 2).im = 0 := by linarith
    refine (mul_eq_zero.mp h5).resolve_left (ne_of_gt ?_)
    have : 0 ≤ P * A * d := by positivity
    positivity
  have h6 : (ζ ^ 2).im = 2 * (ζ.re * ζ.im) := by
    rw [sq, mul_im]
    ring
  rw [h6] at h4
  have h7 : ζ.re = 0 := by
    have h8 := (mul_eq_zero.mp h4).resolve_left two_ne_zero
    exact (mul_eq_zero.mp h8).resolve_right hζim.ne'
  rw [hζω, re_ofReal_mul, h7, mul_zero]

/-!

## B. The criterion for instability

-/

/-- A growing transverse wave with the wavenumber `k` exists if and only if
`c² k² < ω_p² (T₁ / T₂ - 1)`. There is then exactly one growing solution. -/
lemma existsUnique_growing_transverseDispersion_iff (hv : 0 < v) (hk : 0 < k) (hP : 0 ≤ P)
    (hA : 0 ≤ A) :
    (∃! ω : ℂ, 0 < ω.im ∧ transverseDispersion c P A v k ω = 0) ↔
      (c * k) ^ 2 < P * (A - 1) := by
  have him {ω : ℂ} (hω : 0 < ω.im) (h : transverseDispersion c P A v k ω = 0) :
      ω = I * ω.im := by
    refine Complex.ext ?_ ?_
    · simpa using transverseDispersion_eq_zero_re hv hk hP hA hω h
    · simp
  rw [← exists_growing_transverseDispersion_iff hv hk hP hA]
  constructor
  · rintro ⟨ω, ⟨hω, h⟩, -⟩
    exact ⟨ω.im, hω, by rwa [← him hω h]⟩
  · rintro ⟨γ, hγ, h⟩
    refine ⟨I * γ, ⟨by simpa using hγ, h⟩, fun ω ⟨hω, h'⟩ => ?_⟩
    have h1 := him hω h'
    rw [h1] at h'
    rw [h1, growing_transverseDispersion_unique hv hk hP hA hω hγ h' h]

/-- If `ω_p² (T₁ / T₂ - 1) ≤ c² k²`, then no transverse wave with the wavenumber `k` grows. -/
lemma transverseDispersion_ne_zero_of_le (hv : 0 < v) (hk : 0 < k) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (h : P * (A - 1) ≤ (c * k) ^ 2) (hω : 0 < ω.im) : transverseDispersion c P A v k ω ≠ 0 := by
  intro h0
  have h1 : ω = I * ω.im := by
    refine Complex.ext ?_ ?_
    · simpa using transverseDispersion_eq_zero_re hv hk hP hA hω h0
    · simp
  rw [h1] at h0
  exact not_lt.mpr h ((exists_growing_transverseDispersion_iff hv hk hP hA).mp ⟨_, hω, h0⟩)

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

/-- A bi-Maxwellian plasma is stable for transverse waves of all wavenumbers along an axis with the
temperature `T₂`, with the electric field along an axis with the temperature `T₁`, if and only if
`T₁ ≤ T₂`. -/
lemma weibel_stable_iff (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : ChargedParticle)
    {T₁ T₂ : Temperature} {n : ℝ} (hq : s.charge ≠ 0) (hn : 0 < n) (hT₁ : 0 < (T₁ : ℝ))
    (hT₂ : 0 < (T₂ : ℝ)) :
    (∀ (k : ℝ) (ω E₁ B₁ : ℂ) (f₁ : ℝ × ℝ → ℂ), 0 < k → 0 < ω.im →
      IsTransverseMode 𝓕 kB s T₁ T₂ n k ω E₁ B₁ f₁ → E₁ = 0) ↔ (T₁ : ℝ) ≤ T₂ := by
  have hv := thermalSpeed_pos s.mass_pos kB T₂ hT₂
  have hP := pow_pos (s.plasmaFrequency_pos 𝓕 hq hn) 2
  have hA : 0 ≤ (T₁ : ℝ) / T₂ := div_nonneg T₁.val.2 hT₂.le
  constructor
  · intro h
    by_contra hlt
    obtain ⟨k, hk, γ, hγ, E₁, B₁, f₁, hE, h0⟩ :=
      (exists_weibel_instability_iff 𝓕 kB s hq hn hT₁ hT₂).mpr (not_le.mp hlt)
    exact hE (h k _ E₁ B₁ f₁ hk (by simpa using hγ) h0)
  · intro h k ω E₁ B₁ f₁ hk hω hmode
    by_contra hE
    refine transverseDispersion_ne_zero_of_le hv hk hP.le hA ?_ hω
      ((exists_isTransverseMode_iff hk hn.le hω hT₁ hT₂).mp ⟨E₁, B₁, f₁, hE, hmode⟩)
    have h1 : (T₁ : ℝ) / T₂ ≤ 1 := (div_le_one hT₂).mpr h
    exact (mul_nonpos_of_nonneg_of_nonpos hP.le (by linarith)).trans (sq_nonneg _)

end ClassicalMechanics.ChargedParticle
