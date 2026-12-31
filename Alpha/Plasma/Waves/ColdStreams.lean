/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Species.PlasmaFrequency
public import Mathlib.Analysis.Complex.Basic
/-!

# Longitudinal waves in cold streaming plasmas

The dispersion relation and the instability of cold beams.

## i. Overview

Several cold species stream with velocities `U i` along a common direction. A small longitudinal
perturbation that varies as `exp (i (k x - ω t))` has density amplitudes `n₁ i`, velocity amplitudes
`v₁ i` and the electric field amplitude `E₁`. The linearized continuity equation, momentum equation
and Gauss's law have a nonzero solution exactly when `1 = ∑ i, ω_p(i)² / (ω - k U i)²`, provided no
stream is in resonance with the wave.

For two streams of one species with equal densities and the velocities `U` and `-U` this relation is
quadratic in `ω ^ 2`. A wave that grows in time exists exactly when `0 < k² U² < ω_p²`, where `ω_p`
is the plasma frequency for the total density. This is the two-stream instability.

The equations are those of perturbations of a uniform state without an electric field. In such a
state the total charge density of the streams and of a possible background is zero, and the total
current is zero. The dispersion relation does not contain these conditions.

## ii. Key results

- `Plasma.IsColdStreamMode` : The linearized equations for the amplitudes.
- `Plasma.exists_coldStreamMode_iff` : The dispersion relation for cold streams.
- `Plasma.twoStream_dispersion_iff` : The dispersion relation for two equal streams as a polynomial.
- `Plasma.exists_growing_twoStreamMode_iff` : The two-stream instability.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. Two equal streams

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 48 and 49, for the
  instability of two electron streams in a table of beam instabilities. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism Complex

/-!

## A. The linearized equations

-/

variable {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle) (n : ι → ℝ) (U : ι → ℝ)

/-- The amplitudes of a longitudinal perturbation of cold streams satisfy the linearized continuity
equation, the linearized momentum equation and Gauss's law. The streams have number densities `n i`
and velocities `U i`. -/
structure IsColdStreamMode (k : ℝ) (ω : ℂ) (n₁ v₁ : ι → ℂ) (E₁ : ℂ) : Prop where
  /-- The continuity equation `(ω - k U_i) n₁ᵢ = k n_i v₁ᵢ` of each stream. -/
  continuity : ∀ i, (ω - k * U i) * n₁ i = k * n i * v₁ i
  /-- The momentum equation `-i (ω - k U_i) v₁ᵢ = (q_i / m_i) E₁` of each stream. -/
  momentum : ∀ i, -I * (ω - k * U i) * v₁ i = (s i).charge / (s i).mass * E₁
  /-- Gauss's law `i k ε₀ E₁ = Σ q_i n₁ᵢ`. -/
  gauss : I * k * 𝓕.ε₀ * E₁ = ∑ i, (s i).charge * n₁ i

/-!

## B. The dispersion relation

-/

variable {𝓕 s n U}

/-- The charge density amplitude of one stream in terms of the electric field. -/
lemma IsColdStreamMode.charge_mul_density {k : ℝ} {ω : ℂ} {n₁ v₁ : ι → ℂ} {E₁ : ℂ}
    (h : IsColdStreamMode 𝓕 s n U k ω n₁ v₁ E₁) (hn : ∀ i, 0 ≤ n i)
    (hω : ∀ i, ω - k * U i ≠ 0) (i : ι) :
    (s i).charge * n₁ i = I * k * 𝓕.ε₀ * E₁ *
      (((s i).plasmaFrequency 𝓕 (n i) ^ 2 : ℝ) / (ω - k * U i) ^ 2) := by
  have hm : ((s i).mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr (s i).mass_ne_zero
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hc := h.continuity i
  have hp := h.momentum i
  have hωi := hω i
  rw [(s i).plasmaFrequency_sq 𝓕 (hn i)]
  push_cast
  have hv : v₁ i = I * ((s i).charge / (s i).mass * E₁) / (ω - k * U i) := by
    rw [← hp, eq_div_iff hωi]
    linear_combination ((ω - k * U i) * v₁ i) * I_sq
  have hn₁ : n₁ i = k * n i * v₁ i / (ω - k * U i) := by
    rw [← hc, mul_div_cancel_left₀ _ hωi]
  rw [hn₁, hv]
  field_simp

/-- Away from resonance with the streams, a longitudinal perturbation with a nonzero electric field
exists exactly when the frequency satisfies the dispersion relation
`1 = ∑ i, ω_p(i)² / (ω - k U i)²`. -/
lemma exists_coldStreamMode_iff {k : ℝ} {ω : ℂ} (hk : k ≠ 0) (hn : ∀ i, 0 ≤ n i)
    (hω : ∀ i, ω - k * U i ≠ 0) :
    (∃ n₁ v₁ E₁, E₁ ≠ 0 ∧ IsColdStreamMode 𝓕 s n U k ω n₁ v₁ E₁) ↔
      1 = ∑ i, (((s i).plasmaFrequency 𝓕 (n i) ^ 2 : ℝ) : ℂ) / (ω - k * U i) ^ 2 := by
  have hkε : I * k * 𝓕.ε₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk))
      (ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero)
  constructor
  · rintro ⟨n₁, v₁, E₁, hE, h⟩
    have hg := h.gauss
    simp only [h.charge_mul_density hn hω, ← Finset.mul_sum] at hg
    exact mul_left_cancel₀ (mul_ne_zero hkε hE) (by rw [mul_one]; exact hg)
  · intro hdisp
    let v₁ : ι → ℂ := fun i => I * ((s i).charge / (s i).mass) / (ω - k * U i)
    let n₁ : ι → ℂ := fun i => k * n i * v₁ i / (ω - k * U i)
    have hcont (i : ι) : (ω - k * U i) * n₁ i = k * n i * v₁ i :=
      mul_div_cancel₀ _ (hω i)
    have hmom (i : ι) : -I * (ω - k * U i) * v₁ i = (s i).charge / (s i).mass * 1 := by
      have hv : (ω - k * U i) * v₁ i = I * ((s i).charge / (s i).mass) :=
        mul_div_cancel₀ _ (hω i)
      rw [mul_assoc, hv]
      linear_combination (-((s i).charge / (s i).mass : ℂ)) * I_sq
    have hcharge (i : ι) : (s i).charge * n₁ i = I * k * 𝓕.ε₀ *
        (((s i).plasmaFrequency 𝓕 (n i) ^ 2 : ℝ) / (ω - k * U i) ^ 2) := by
      have hm : ((s i).mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr (s i).mass_ne_zero
      have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
      have hωi := hω i
      rw [(s i).plasmaFrequency_sq 𝓕 (hn i)]
      push_cast
      simp only [n₁, v₁]
      field_simp
    refine ⟨n₁, v₁, 1, one_ne_zero, hcont, hmom, ?_⟩
    simp only [hcharge, ← Finset.mul_sum, ← hdisp]

/-!

## C. Two equal streams

-/

/-- Away from resonance the dispersion relation for two equal streams with velocities `U` and `-U`
and total squared plasma frequency `W` is a quadratic equation for `ω ^ 2`, with `b = k U`. -/
lemma twoStream_dispersion_iff {ω : ℂ} {b W : ℝ} (h₁ : ω - b ≠ 0) (h₂ : ω + b ≠ 0) :
    1 = (W / 2 : ℂ) / (ω - b) ^ 2 + (W / 2 : ℂ) / (ω + b) ^ 2 ↔
      (ω ^ 2 - (b : ℂ) ^ 2) ^ 2 = W * (ω ^ 2 + (b : ℂ) ^ 2) := by
  rw [div_add_div _ _ (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂),
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂))]
  constructor <;> intro h <;> linear_combination h

/-- For `a ≥ 0` and `W > 0` a solution of the quadratic equation for `ω ^ 2` is real. -/
lemma im_sq_eq_zero_of_twoStream {ω : ℂ} {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W)
    (h : (ω ^ 2 - a) ^ 2 = W * (ω ^ 2 + a)) : (ω ^ 2).im = 0 := by
  set X := ω ^ 2 with hX
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, add_im, sub_im, mul_im, zero_mul,
    sub_zero, add_zero] at hre him
  by_contra hne
  have hsum : 2 * (X.re - a) = W := by
    apply mul_right_cancel₀ hne
    linear_combination him
  have hpos : 0 < X.im * X.im := mul_self_pos.mpr hne
  nlinarith

/-- For `a ≥ 0` and `W > 0` the polynomial form of the dispersion relation for two streams has a
root with a positive imaginary part exactly when `0 < a < W`. -/
lemma exists_growing_twoStream_iff {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W) :
    (∃ ω : ℂ, 0 < ω.im ∧ (ω ^ 2 - a) ^ 2 = W * (ω ^ 2 + a)) ↔ 0 < a ∧ a < W := by
  constructor
  · rintro ⟨ω, hω, h⟩
    have him := im_sq_eq_zero_of_twoStream ha hW h
    have hre0 : ω.re = 0 := by
      have h2 : 2 * ω.re * ω.im = 0 := by
        rw [← him, sq, mul_im]
        ring
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 hω.ne'
    have hsq : ω ^ 2 = ((-(ω.im ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [sq, mul_re, hre0, ofReal_re]
        ring
      · rw [him, ofReal_im]
    rw [hsq] at h
    have hr : (-(ω.im ^ 2) - a) ^ 2 = W * (-(ω.im ^ 2) + a) := by exact_mod_cast h
    have hy : 0 < ω.im ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg (ω.im ^ 2 + a), mul_pos hW hy]
  · rintro ⟨ha0, haW⟩
    set r := √(W ^ 2 + 8 * a * W) with hr
    have hr2 : r ^ 2 = W ^ 2 + 8 * a * W := Real.sq_sqrt (by positivity)
    have hg : 0 < (r - (2 * a + W)) / 2 := by
      have hlt : 2 * a + W < r := Real.lt_sqrt_of_sq_lt (by nlinarith)
      linarith
    refine ⟨√((r - (2 * a + W)) / 2) * I, ?_, ?_⟩
    · simpa using hg
    · have hsq : ((√((r - (2 * a + W)) / 2) : ℂ) * I) ^ 2 =
          ((-((r - (2 * a + W)) / 2) : ℝ) : ℂ) := by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hg.le]
        push_cast
        ring
      rw [hsq]
      norm_cast
      linear_combination hr2 / 4

/-- The two-stream instability. For two streams of one species, each with the density `n / 2` and
with the velocities `U` and `-U`, a longitudinal wave with the wave number `k` that grows in time
exists exactly when `0 < (k U)² < ω_p²`, where `ω_p` is the plasma frequency for the density `n`. -/
lemma exists_growing_twoStreamMode_iff (𝓕 : FreeSpace) (s : ChargedParticle) {n k : ℝ} (U : ℝ)
    (hq : s.charge ≠ 0) (hn : 0 < n) (hk : k ≠ 0) :
    (∃ ω : ℂ, 0 < ω.im ∧ ∃ n₁ v₁ E₁, E₁ ≠ 0 ∧
      IsColdStreamMode 𝓕 (fun _ : Fin 2 => s) (fun _ => n / 2) ![U, -U] k ω n₁ v₁ E₁) ↔
      0 < (k * U) ^ 2 ∧ (k * U) ^ 2 < s.plasmaFrequency 𝓕 n ^ 2 := by
  have hW : 0 < s.plasmaFrequency 𝓕 n ^ 2 := pow_pos (s.plasmaFrequency_pos 𝓕 hq hn) 2
  have hhalf : s.plasmaFrequency 𝓕 (n / 2) ^ 2 = s.plasmaFrequency 𝓕 n ^ 2 / 2 := by
    rw [s.plasmaFrequency_sq 𝓕 (by positivity), s.plasmaFrequency_sq 𝓕 hn.le]
    ring
  rw [← exists_growing_twoStream_iff (sq_nonneg _) hW]
  refine exists_congr fun ω => and_congr_right fun hω => ?_
  -- a wave that grows is not in resonance with a stream
  have hne (c : ℝ) : ω - c ≠ 0 := fun h => hω.ne' (by simpa using congrArg im h)
  have h₂ : ω + ((k * U : ℝ) : ℂ) ≠ 0 := by simpa using hne (-(k * U))
  have hres (i : Fin 2) : ω - k * (![U, -U] i : ℝ) ≠ 0 := by
    simpa using hne (k * ![U, -U] i)
  rw [exists_coldStreamMode_iff hk (fun _ => by positivity) hres, Fin.sum_univ_two, hhalf]
  have h := twoStream_dispersion_iff (W := s.plasmaFrequency 𝓕 n ^ 2) (hne (k * U)) h₂
  simpa using h

end Plasma
