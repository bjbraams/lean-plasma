/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.LandauDielectric
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionRoot
/-!

# Landau damping of long plasma waves

The frequency and the damping rate of plasma waves with a small wavenumber.

## i. Overview

A plasma wave in a Maxwellian plasma with wavenumber `k` has a complex frequency `ω` at which the
dielectric function is zero. The dielectric function is meant here as an entire function of `ω`,
that is, with its continuation from the upper to the lower half-plane. Let `d = k λ_D` be the
product of the wavenumber and the Debye length. For small `d` there is a simple zero near the plasma
frequency `ω_p`. Its real and imaginary parts are

- `(Re ω / ω_p)² = 1 + 3 d² + O(d⁴)`,
- `Im ω / ω_p = -√(π / 8) d⁻³ exp (-1 / (2 d²) - 3 / 2) (1 + O(d²))`.

The first formula is the Bohm–Gross dispersion relation. The second is the rate of Landau damping.
The rate is smaller than every power of `d`, so the error `O(d⁴)` of the first formula says nothing
about it. The error of the second formula is relative to the rate, and the sign of `Im ω` follows.

The dielectric function is the one of the linearized equations only for `Im ω > 0`. A zero of its
continuation with `Im ω < 0` is not a solution of these equations with the frequency `ω`. It gives a
term `exp (-i ω t)` in the field at long times, by the theorem in
`Alpha.Plasma.Waves.LandauAsymptotics`. That this term dominates for small `d` would require that
the other zeros have a larger damping rate, which is not proved here.

The constants in the error bounds do not depend on the species, its density or its temperature.
Only one species responds to the wave. The other species are a fixed neutralizing background.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.landauDampingRate` : The leading term of the damping rate.
- `ClassicalMechanics.ChargedParticle.landauDielectric_eq_zero_iff` : The dispersion relation.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_landauDielectric` : The derivative with respect to
  the frequency.
- `ClassicalMechanics.ChargedParticle.exists_landauDielectric_eq_zero` : The weakly damped plasma
  wave.

## iii. Table of contents

- A. The dispersion relation
- B. The weakly damped wave

## iv. References

* L. Landau, On the vibrations of the electronic plasma. [ref: landau_1946]
* D. Bohm and E. P. Gross, Theory of plasma oscillations. A. Origin of medium-like behavior, on
  the real part of the frequency. [ref: bohm_gross_1949a]
* D. R. Nicholson, Introduction to Plasma Theory, on Landau damping. [ref: nicholson_1983]
-/

@[expose] public section

open ClassicalMechanics
open KineticTheory
open Electromagnetism Complex

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {s : ChargedParticle} {T : Temperature} {n k : ℝ}

/-!

## A. The dispersion relation

-/

/-- The leading term `ω_p √(π / 8) d⁻³ exp (-1 / (2 d²) - 3 / 2)` of the damping rate of a plasma
wave with wavenumber `k` in a Maxwellian plasma. Here `d = k λ_D`. -/
noncomputable def landauDampingRate (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : ChargedParticle)
    (T : Temperature) (n k : ℝ) : ℝ :=
  s.plasmaFrequency 𝓕 n * (√(Real.pi / 8) / (k * s.debyeLength 𝓕 kB T n) ^ 3 *
    Real.exp (-1 / (2 * (k * s.debyeLength 𝓕 kB T n) ^ 2) - 3 / 2))

/-- The Debye length is positive. -/
lemma debyeLength_pos (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ)) :
    0 < s.debyeLength 𝓕 kB T n := by
  have hε := 𝓕.ε₀_pos
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  exact Real.sqrt_pos.mpr (by positivity)

/-- The leading term of the damping rate is positive. -/
lemma landauDampingRate_pos (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k) :
    0 < landauDampingRate 𝓕 kB s T n k := by
  have h1 := s.plasmaFrequency_pos 𝓕 hq hn
  have h2 : 0 < s.debyeLength 𝓕 kB T n := debyeLength_pos hq hn hT
  have h3 : 0 < √(Real.pi / 8) := Real.sqrt_pos.mpr (by positivity)
  rw [landauDampingRate]
  positivity

/-- A zero `ω` of the dielectric function satisfies `d² + 1 + ζ Z ζ = 0` with `d = k λ_D`,
`ζ = ω / (k v_T)` and the plasma dispersion function `Z`. -/
lemma landauDielectric_eq_zero_iff (hk : k * s.debyeLength 𝓕 kB T n ≠ 0) (ω : ℂ) :
    s.landauDielectric 𝓕 kB T n k ω = 0 ↔
      ((k * s.debyeLength 𝓕 kB T n : ℝ) : ℂ) ^ 2 + 1 + ω / (k * thermalSpeed s.mass kB T) *
        plasmaDispersion (ω / (k * thermalSpeed s.mass kB T)) = 0 := by
  have hd : ((k * s.debyeLength 𝓕 kB T n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  rw [landauDielectric, ← mul_pow, ofReal_pow, ← mul_right_inj' (pow_ne_zero 2 hd), mul_zero,
    mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hd), mul_one, add_assoc]

/-- The derivative of the dielectric function with respect to the frequency. -/
lemma hasDerivAt_landauDielectric (ω : ℂ) :
    HasDerivAt (s.landauDielectric 𝓕 kB T n k)
      ((plasmaDispersion (ω / (k * thermalSpeed s.mass kB T)) - 2 *
          (ω / (k * thermalSpeed s.mass kB T)) *
        (1 + ω / (k * thermalSpeed s.mass kB T) * plasmaDispersion
            (ω / (k * thermalSpeed s.mass kB T)))) /
        (k * thermalSpeed s.mass kB T) / (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2 : ℝ)) ω := by
  have h1 : HasDerivAt (fun ω : ℂ => ω / (k * thermalSpeed s.mass kB T))
      (1 / (k * thermalSpeed s.mass kB T)) ω := (hasDerivAt_id ω).div_const _
  have h2 := (h1.fun_mul ((hasDerivAt_plasmaDispersion _).comp ω h1)).const_add 1
  refine ((h2.div_const ((k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2 : ℝ) : ℂ)).const_add 1).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-!

## B. The weakly damped wave

-/

/-- The velocity `k v_T` is `√2 d ω_p` with `d = k λ_D`. -/
private lemma mul_thermalSpeed_eq (hq : s.charge ≠ 0) (hn : 0 < n) (k : ℝ) :
    k * thermalSpeed s.mass kB T =
      √2 * (k * s.debyeLength 𝓕 kB T n) * s.plasmaFrequency 𝓕 n := by
  have hvT : thermalSpeed s.mass kB T = √2 * (s.debyeLength 𝓕 kB T n * s.plasmaFrequency 𝓕 n) := by
    rw [s.debyeLength_mul_plasmaFrequency 𝓕 kB T hq hn, thermalSpeed_eq_sqrt_two_mul,
      rmsVelocityComponent]
  rw [hvT]
  ring

/-- The relative error of the leading term of the damping rate. The number `y` is the imaginary part
of `ω / ω_p`, and its leading term has a relative error of at most `ε`. -/
private lemma abs_neg_im_div_landauDampingRate_sub_one_le (hq : s.charge ≠ 0) (hn : 0 < n)
    (hT : 0 < (T : ℝ)) (hk : 0 < k) {y ε : ℝ}
    (h : |y + √(Real.pi / 8) / (k * s.debyeLength 𝓕 kB T n) ^ 3 *
        Real.exp (-1 / (2 * (k * s.debyeLength 𝓕 kB T n) ^ 2) - 3 / 2)| ≤
      ε * (√(Real.pi / 8) / (k * s.debyeLength 𝓕 kB T n) ^ 3 *
        Real.exp (-1 / (2 * (k * s.debyeLength 𝓕 kB T n) ^ 2) - 3 / 2))) :
    |-(s.plasmaFrequency 𝓕 n * y) / landauDampingRate 𝓕 kB s T n k - 1| ≤ ε := by
  have hp := s.plasmaFrequency_pos 𝓕 hq hn
  have hγ : 0 < landauDampingRate 𝓕 kB s T n k := landauDampingRate_pos hq hn hT hk
  have h1 : -(s.plasmaFrequency 𝓕 n * y) / landauDampingRate 𝓕 kB s T n k - 1 =
      -(s.plasmaFrequency 𝓕 n * y + landauDampingRate 𝓕 kB s T n k) /
        landauDampingRate 𝓕 kB s T n k := by
    field_simp
    ring
  rw [h1, abs_div, abs_neg, abs_of_pos hγ, div_le_iff₀ hγ, landauDampingRate, ← mul_add, abs_mul,
    abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans (le_of_eq ?_)
  ring

/-- A relative error below one of a positive damping rate `γ` leaves the sign of the imaginary part
of the frequency negative. -/
private lemma neg_of_abs_neg_div_sub_one_lt {y γ : ℝ} (hγ : 0 < γ) (h : |-y / γ - 1| < 1) :
    y < 0 := by
  by_contra h1
  have h2 : -y / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
  linarith [(abs_lt.mp h).1]

/-- Landau damping of long waves. There are constants `d₀` and `C` such that for every Maxwellian
plasma and every wavenumber `k` with `0 < d < d₀`, where `d = k λ_D`, the dielectric function has
exactly one zero `ω` with `|ω / ω_p - 1| ≤ 1 / 20`. The zero is simple and lies in the lower
half-plane. The square of `Re ω / ω_p` is `1 + 3 d²` with an error of at most `C d⁴`. The damping
rate `-Im ω` is equal to `landauDampingRate` with a relative error of at most `C d²`. -/
theorem exists_landauDielectric_eq_zero :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : ChargedParticle)
      (T : Temperature) (n k : ℝ), s.charge ≠ 0 → 0 < n → 0 < (T : ℝ) → 0 < k →
      k * s.debyeLength 𝓕 kB T n < d₀ → ∃ ω : ℂ,
        s.landauDielectric 𝓕 kB T n k ω = 0 ∧ deriv (s.landauDielectric 𝓕 kB T n k) ω ≠ 0 ∧
        ‖ω / s.plasmaFrequency 𝓕 n - 1‖ ≤ 1 / 20 ∧
        (∀ ω' : ℂ, ‖ω' / s.plasmaFrequency 𝓕 n - 1‖ ≤ 1 / 20 →
          s.landauDielectric 𝓕 kB T n k ω' = 0 → ω' = ω) ∧
        |(ω.re / s.plasmaFrequency 𝓕 n) ^ 2 - (1 + 3 * (k * s.debyeLength 𝓕 kB T n) ^ 2)| ≤
          C * (k * s.debyeLength 𝓕 kB T n) ^ 4 ∧
        ω.im < 0 ∧
        |-ω.im / landauDampingRate 𝓕 kB s T n k - 1| ≤
          C * (k * s.debyeLength 𝓕 kB T n) ^ 2 := by
  obtain ⟨d₁, C, hd₁, hC, h⟩ := exists_zero_plasmaDispersion
  refine ⟨min d₁ (min 1 (1 / C)), C, by positivity, hC,
    fun 𝓕 kB s T n k hq hn hT hk hkd => ?_⟩
  have hl : 0 < s.debyeLength 𝓕 kB T n := debyeLength_pos hq hn hT
  have hp := s.plasmaFrequency_pos 𝓕 hq hn
  have hγ : 0 < landauDampingRate 𝓕 kB s T n k := landauDampingRate_pos hq hn hT hk
  set d : ℝ := k * s.debyeLength 𝓕 kB T n with hd
  have hd0 : 0 < d := mul_pos hk hl
  have hd1 : d < 1 := hkd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCd : C * d ^ 2 < 1 := by
    have h1 : d < 1 / C := hkd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hC] at h1
    nlinarith
  have hkvC : (k * thermalSpeed s.mass kB T : ℂ) = ((√2 * d : ℝ) : ℂ) * s.plasmaFrequency 𝓕 n := by
    exact_mod_cast congrArg ofReal (mul_thermalSpeed_eq (𝓕 := 𝓕) hq hn k)
  have hkv0 : (k * thermalSpeed s.mass kB T : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hk (thermalSpeed_pos s.mass_pos kB T hT)).ne'
  have hpC : (s.plasmaFrequency 𝓕 n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hsC : ((√2 * d : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hscale (ω : ℂ) : ω / s.plasmaFrequency 𝓕 n =
      ((√2 * d : ℝ) : ℂ) * (ω / (k * thermalSpeed s.mass kB T)) := by
    rw [hkvC]
    field_simp
  obtain ⟨z, hz0, hzs, hz1, huniq, hre, him⟩ := h d hd0 (hkd.trans_le (min_le_left _ _))
  set ω : ℂ := s.plasmaFrequency 𝓕 n * (((√2 * d : ℝ) : ℂ) * z) with hω
  have hωz : ω / (k * thermalSpeed s.mass kB T) = z := by
    rw [hω, hkvC]
    field_simp
  have hωre : ω.re = s.plasmaFrequency 𝓕 n * (√2 * d * z.re) := by
    rw [hω, re_ofReal_mul, re_ofReal_mul]
  have hωim : ω.im = s.plasmaFrequency 𝓕 n * (√2 * d * z.im) := by
    rw [hω, im_ofReal_mul, im_ofReal_mul]
  have hrate : |-ω.im / landauDampingRate 𝓕 kB s T n k - 1| ≤ C * d ^ 2 := by
    rw [hωim]
    exact abs_neg_im_div_landauDampingRate_sub_one_le hq hn hT hk him
  refine ⟨ω, ?_, ?_, ?_, fun ω' hω' h0 => ?_, ?_, ?_, hrate⟩
  · rw [landauDielectric_eq_zero_iff hd0.ne', hωz]
    exact hz0
  · rw [(hasDerivAt_landauDielectric ω).deriv, hωz]
    refine div_ne_zero (div_ne_zero hzs hkv0) (ofReal_ne_zero.mpr ?_)
    positivity
  · rw [hscale, hωz]
    exact hz1
  · rw [landauDielectric_eq_zero_iff hd0.ne'] at h0
    rw [hscale] at hω'
    rw [hω, ← huniq _ hω' h0, ← hscale, mul_div_cancel₀ _ hpC]
  · rw [hωre, mul_div_cancel_left₀ _ hp.ne']
    exact hre
  · exact neg_of_abs_neg_div_sub_one_lt hγ (hrate.trans_lt hCd)

end ClassicalMechanics.ChargedParticle
