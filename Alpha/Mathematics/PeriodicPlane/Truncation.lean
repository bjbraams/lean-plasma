/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.PeriodicPlane.Wave
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-!

# Fourier truncation of periodic functions on the plane

The projection of smooth periodic functions on finitely many Fourier modes.

## i. Overview

For a finite set `Λ` of wave number pairs the truncation of a smooth function of `t`, `x` and `y`
with the period `2 π` in `x` and `y` keeps the Fourier modes in `Λ`. In terms of real functions

`P f = (2 π)⁻² ∑ (∫ f c_p) c_p + (∫ f s_p) s_p`,

where `c_p` and `s_p` are the cosine and the sine of `k x + l y` for `p = (k, l)`, the sum is over
`p ∈ Λ` and the integrals are over one period in `x` and `y`. The operator is symmetric for the
integral over the plane and commutes with the derivatives. If `Λ` contains with `p` also `-p`, then
it is a projection.

## ii. Key results

- `PeriodicPlane.spatialIntegral` : The integral over the plane as a function of time.
- `PeriodicPlane.truncation` : The Fourier truncation.
- `PeriodicPlane.integral_mul_truncation` : The truncation is symmetric.
- `PeriodicPlane.truncation_dx`, `PeriodicPlane.truncation_dy` : It commutes with the derivatives.
- `PeriodicPlane.truncation_truncation` : It is a projection.

## iii. Table of contents

- A. The integral over the plane as a function of time
- B. Cosines and sines
- C. The truncation

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PeriodicPlane

/-!

## A. The integral over the plane as a function of time

-/

/-- The integral over one period in `x` and `y`, as a function that does not depend on `x`
and `y`. -/
noncomputable def spatialIntegral : PeriodicPlane →ₗ[ℝ] PeriodicPlane where
  toFun f := ⟨fun q => integral q.1 f, by
    have h : ContDiff ℝ ∞ fun t : ℝ =>
        ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y) :=
      ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
        (f := fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..2 * Real.pi, f (p.1, p.2, y))
        (contDiff_integral_y f)
    exact h.comp contDiff_fst, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  map_add' f g := by
    ext q
    exact map_add (integral q.1) f g
  map_smul' c f := by
    ext q
    exact map_smul (integral q.1) c f

/-- The value of the spatial integral. -/
lemma spatialIntegral_apply (f : PeriodicPlane) (q : ℝ × ℝ × ℝ) :
    spatialIntegral f q = integral q.1 f := rfl

/-- The derivatives of the integral with respect to `x` and `y` are zero. -/
lemma dx_spatialIntegral (f : PeriodicPlane) : dx (spatialIntegral f) = 0 := by
  ext ⟨t, x, y⟩
  exact (hasDerivAt_dx (spatialIntegral f) t x y).unique (hasDerivAt_const x (integral t f))

/-- The derivative of the integral with respect to `y` is zero. -/
lemma dy_spatialIntegral (f : PeriodicPlane) : dy (spatialIntegral f) = 0 := by
  ext ⟨t, x, y⟩
  exact (hasDerivAt_dy (spatialIntegral f) t x y).unique (hasDerivAt_const y (integral t f))

/-- The integral is a factor that does not depend on the position. -/
lemma integral_spatialIntegral_mul (f g : PeriodicPlane) (t : ℝ) :
    integral t (spatialIntegral f * g) = integral t f * integral t g := by
  rw [integral_apply (spatialIntegral f * g), integral_apply g]
  simp only [mul_apply, spatialIntegral_apply, intervalIntegral.integral_const_mul]

/-- The integral of a function times the integral of another function. -/
lemma spatialIntegral_spatialIntegral_mul (f g : PeriodicPlane) :
    spatialIntegral (spatialIntegral f * g) = spatialIntegral f * spatialIntegral g := by
  ext q
  exact integral_spatialIntegral_mul f g q.1

/-!

## B. Cosines and sines

-/

/-- The function `cos (k x + l y)`. -/
noncomputable def cosWave (p : ℤ × ℤ) : PeriodicPlane := complexWave p.1 p.2 0 1

/-- The function `sin (k x + l y)`. -/
noncomputable def sinWave (p : ℤ × ℤ) : PeriodicPlane := complexWave p.1 p.2 0 (-Complex.I)

/-- The value of the cosine wave. -/
lemma cosWave_apply (p : ℤ × ℤ) (t x y : ℝ) :
    cosWave p (t, x, y) = Real.cos (p.1 * x + p.2 * y) := by
  simp [cosWave, complexWave_apply]

/-- The value of the sine wave. -/
lemma sinWave_apply (p : ℤ × ℤ) (t x y : ℝ) :
    sinWave p (t, x, y) = Real.sin (p.1 * x + p.2 * y) := by
  simp [sinWave, complexWave_apply]

/-- The `x` derivative of a cosine wave. -/
lemma dx_cosWave (p : ℤ × ℤ) : dx (cosWave p) = (-(p.1 : ℝ)) • sinWave p := by
  rw [cosWave, sinWave, dx_complexWave, ← complexWave_smul]
  congr 1
  push_cast
  ring

/-- The `x` derivative of a sine wave. -/
lemma dx_sinWave (p : ℤ × ℤ) : dx (sinWave p) = (p.1 : ℝ) • cosWave p := by
  rw [cosWave, sinWave, dx_complexWave, ← complexWave_smul]
  congr 1
  push_cast
  linear_combination (-(p.1 : ℂ)) * Complex.I_sq

/-- The `y` derivative of a cosine wave. -/
lemma dy_cosWave (p : ℤ × ℤ) : dy (cosWave p) = (-(p.2 : ℝ)) • sinWave p := by
  rw [cosWave, sinWave, dy_complexWave, ← complexWave_smul]
  congr 1
  push_cast
  ring

/-- The `y` derivative of a sine wave. -/
lemma dy_sinWave (p : ℤ × ℤ) : dy (sinWave p) = (p.2 : ℝ) • cosWave p := by
  rw [cosWave, sinWave, dy_complexWave, ← complexWave_smul]
  congr 1
  push_cast
  linear_combination (-(p.2 : ℂ)) * Complex.I_sq

/-- The integral of the sine is zero. -/
lemma integral_sinWave (p : ℤ × ℤ) (t : ℝ) : integral t (sinWave p) = 0 := by
  by_cases h1 : p.1 = 0
  · by_cases h2 : p.2 = 0
    · have h : sinWave p = 0 := by
        ext ⟨t, x, y⟩
        simp [sinWave_apply, h1, h2]
      rw [h, map_zero]
    · have h := integral_dy (cosWave p) t
      rw [dy_cosWave, map_smul, smul_eq_mul, neg_mul, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left (by exact_mod_cast h2)
  · have h := integral_dx (cosWave p) t
    rw [dx_cosWave, map_smul, smul_eq_mul, neg_mul, neg_eq_zero, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast h1)

/-- The integral of the cosine is zero unless both wave numbers are zero. -/
lemma integral_cosWave (p : ℤ × ℤ) (t : ℝ) :
    integral t (cosWave p) = if p = 0 then (2 * Real.pi) ^ 2 else 0 := by
  split_ifs with h0
  · rw [integral_apply]
    simp [cosWave_apply, h0]
    ring
  · by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
      have h := integral_dy (sinWave p) t
      rw [dy_sinWave, map_smul, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_left (by exact_mod_cast h2)
    · have h := integral_dx (sinWave p) t
      rw [dx_sinWave, map_smul, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_left (by exact_mod_cast h1)

/-- The cosine wave is an even function of the wave vector. -/
lemma cosWave_neg (p : ℤ × ℤ) : cosWave (-p) = cosWave p := by
  ext ⟨t, x, y⟩
  rw [cosWave_apply, cosWave_apply, ← Real.cos_neg]
  congr 1
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

/-- The sine wave is an odd function of the wave vector. -/
lemma sinWave_neg (p : ℤ × ℤ) : sinWave (-p) = -sinWave p := by
  ext ⟨t, x, y⟩
  rw [neg_apply, sinWave_apply, sinWave_apply, ← Real.sin_neg]
  congr 1
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

/-- The product of two cosine waves as a sum of waves. -/
lemma cosWave_mul_cosWave (p q : ℤ × ℤ) :
    cosWave p * cosWave q = (1 / 2 : ℝ) • (cosWave (p - q) + cosWave (p + q)) := by
  ext ⟨t, x, y⟩
  simp only [mul_apply, smul_apply, add_apply, cosWave_apply]
  push_cast [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show ((p.1 : ℝ) - q.1) * x + (p.2 - q.2) * y = (p.1 * x + p.2 * y) - (q.1 * x + q.2 * y) by
    ring, show ((p.1 : ℝ) + q.1) * x + (p.2 + q.2) * y = (p.1 * x + p.2 * y) +
      (q.1 * x + q.2 * y) by ring, Real.cos_sub (p.1 * x + p.2 * y),
    Real.cos_add (p.1 * x + p.2 * y) (q.1 * x + q.2 * y)]
  ring

/-- The product of two sine waves as a sum of waves. -/
lemma sinWave_mul_sinWave (p q : ℤ × ℤ) :
    sinWave p * sinWave q = (1 / 2 : ℝ) • (cosWave (p - q) - cosWave (p + q)) := by
  ext ⟨t, x, y⟩
  simp only [mul_apply, smul_apply, sub_apply, cosWave_apply, sinWave_apply]
  push_cast [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show ((p.1 : ℝ) - q.1) * x + (p.2 - q.2) * y = (p.1 * x + p.2 * y) - (q.1 * x + q.2 * y) by
    ring, show ((p.1 : ℝ) + q.1) * x + (p.2 + q.2) * y = (p.1 * x + p.2 * y) +
      (q.1 * x + q.2 * y) by ring, Real.cos_sub (p.1 * x + p.2 * y),
    Real.cos_add (p.1 * x + p.2 * y) (q.1 * x + q.2 * y)]
  ring

/-- The product of a sine wave and a cosine wave as a sum of waves. -/
lemma sinWave_mul_cosWave (p q : ℤ × ℤ) :
    sinWave p * cosWave q = (1 / 2 : ℝ) • (sinWave (p - q) + sinWave (p + q)) := by
  ext ⟨t, x, y⟩
  simp only [mul_apply, smul_apply, add_apply, cosWave_apply, sinWave_apply]
  push_cast [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show ((p.1 : ℝ) - q.1) * x + (p.2 - q.2) * y = (p.1 * x + p.2 * y) - (q.1 * x + q.2 * y) by
    ring, show ((p.1 : ℝ) + q.1) * x + (p.2 + q.2) * y = (p.1 * x + p.2 * y) +
      (q.1 * x + q.2 * y) by ring, Real.sin_sub (p.1 * x + p.2 * y),
    Real.sin_add (p.1 * x + p.2 * y) (q.1 * x + q.2 * y)]
  ring

/-!

## C. The truncation

-/

/-- The truncation of a function to the Fourier modes with the wave numbers in `Λ`. -/
noncomputable def truncation (Λ : Finset (ℤ × ℤ)) : PeriodicPlane →ₗ[ℝ] PeriodicPlane where
  toFun f := ((2 * Real.pi) ^ 2)⁻¹ • ∑ p ∈ Λ, (spatialIntegral (f * cosWave p) * cosWave p +
    spatialIntegral (f * sinWave p) * sinWave p)
  map_add' f g := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [add_mul, map_add]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [smul_mul_assoc, map_smul, smul_add]

variable (Λ : Finset (ℤ × ℤ)) (f g : PeriodicPlane)

/-- The truncation as a finite sum of cosine and sine waves. -/
lemma truncation_eq : truncation Λ f = ((2 * Real.pi) ^ 2)⁻¹ • ∑ p ∈ Λ,
    (spatialIntegral (f * cosWave p) * cosWave p +
      spatialIntegral (f * sinWave p) * sinWave p) := rfl

/-- The integral of a function times a truncated function in terms of the Fourier coefficients. -/
lemma integral_mul_truncation_eq (t : ℝ) : integral t (f * truncation Λ g) =
    ((2 * Real.pi) ^ 2)⁻¹ * ∑ p ∈ Λ, (integral t (g * cosWave p) * integral t (f * cosWave p) +
      integral t (g * sinWave p) * integral t (f * sinWave p)) := by
  rw [truncation_eq, mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_add, map_add, mul_left_comm f, mul_left_comm f, integral_spatialIntegral_mul,
    integral_spatialIntegral_mul]

/-- The truncation is symmetric with respect to the integral over the plane. -/
lemma integral_mul_truncation (t : ℝ) :
    integral t (f * truncation Λ g) = integral t (truncation Λ f * g) := by
  rw [mul_comm (truncation Λ f), integral_mul_truncation_eq, integral_mul_truncation_eq]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The truncation commutes with the derivative with respect to `x`. -/
lemma truncation_dx : truncation Λ (dx f) = dx (truncation Λ f) := by
  rw [truncation_eq, truncation_eq, Derivation.map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : spatialIntegral (dx f * cosWave p) =
      (p.1 : ℝ) • spatialIntegral (f * sinWave p) := by
    have h1 : dx f * cosWave p = dx (f * cosWave p) + (p.1 : ℝ) • (f * sinWave p) := by
      rw [dx_mul, dx_cosWave, mul_smul_comm, neg_smul]
      ring
    ext q
    rw [h1, map_add, map_smul, add_apply, spatialIntegral_apply, integral_dx, zero_add]
  have hs : spatialIntegral (dx f * sinWave p) =
      -((p.1 : ℝ) • spatialIntegral (f * cosWave p)) := by
    have h1 : dx f * sinWave p = dx (f * sinWave p) - (p.1 : ℝ) • (f * cosWave p) := by
      rw [dx_mul, dx_sinWave, mul_smul_comm]
      ring
    ext q
    rw [h1, map_sub, map_smul, sub_apply, spatialIntegral_apply, integral_dx, zero_sub, neg_apply]
  rw [hc, hs, map_add, dx_mul, dx_mul, dx_spatialIntegral, dx_spatialIntegral, dx_cosWave,
    dx_sinWave]
  ext q
  simp only [add_apply, mul_apply, neg_apply, smul_apply, zero_apply]
  ring

/-- The truncation commutes with the derivative with respect to `y`. -/
lemma truncation_dy : truncation Λ (dy f) = dy (truncation Λ f) := by
  rw [truncation_eq, truncation_eq, Derivation.map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : spatialIntegral (dy f * cosWave p) =
      (p.2 : ℝ) • spatialIntegral (f * sinWave p) := by
    have h1 : dy f * cosWave p = dy (f * cosWave p) + (p.2 : ℝ) • (f * sinWave p) := by
      rw [dy_mul, dy_cosWave, mul_smul_comm, neg_smul]
      ring
    ext q
    rw [h1, map_add, map_smul, add_apply, spatialIntegral_apply, integral_dy, zero_add]
  have hs : spatialIntegral (dy f * sinWave p) =
      -((p.2 : ℝ) • spatialIntegral (f * cosWave p)) := by
    have h1 : dy f * sinWave p = dy (f * sinWave p) - (p.2 : ℝ) • (f * cosWave p) := by
      rw [dy_mul, dy_sinWave, mul_smul_comm]
      ring
    ext q
    rw [h1, map_sub, map_smul, sub_apply, spatialIntegral_apply, integral_dy, zero_sub, neg_apply]
  rw [hc, hs, map_add, dy_mul, dy_mul, dy_spatialIntegral, dy_spatialIntegral, dy_cosWave,
    dy_sinWave]
  ext q
  simp only [add_apply, mul_apply, neg_apply, smul_apply, zero_apply]
  ring

/-- The truncation commutes with the Laplace operator. -/
lemma truncation_laplacian : truncation Λ (laplacian f) = laplacian (truncation Λ f) := by
  simp only [laplacian, map_add, truncation_dx, truncation_dy]

variable {Λ}

/-- A cosine with wave numbers in a symmetric set `Λ` is not changed by the truncation. -/
lemma truncation_cosWave (hΛ : ∀ p ∈ Λ, -p ∈ Λ) {q : ℤ × ℤ} (hq : q ∈ Λ) :
    truncation Λ (cosWave q) = cosWave q := by
  have hπ := Real.pi_pos
  have h1 (p : ℤ × ℤ) : spatialIntegral (cosWave q * cosWave p) * cosWave p +
      spatialIntegral (cosWave q * sinWave p) * sinWave p =
        ((2 * Real.pi) ^ 2 / 2) • ((if p = q then cosWave q else 0) +
          if p = -q then cosWave q else 0) := by
    have h2 : spatialIntegral (cosWave q * sinWave p) = 0 := by
      ext r
      rw [spatialIntegral_apply, mul_comm, sinWave_mul_cosWave, map_smul, map_add,
        integral_sinWave, integral_sinWave, add_zero, smul_zero, zero_apply]
    have h3 (r : ℝ × ℝ × ℝ) : spatialIntegral (cosWave q * cosWave p) r =
        1 / 2 * ((if p = q then (2 * Real.pi) ^ 2 else 0) +
          if p = -q then (2 * Real.pi) ^ 2 else 0) := by
      rw [spatialIntegral_apply, mul_comm, cosWave_mul_cosWave, map_smul, map_add,
        integral_cosWave, integral_cosWave, smul_eq_mul]
      simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
    ext r
    rw [h2, zero_mul, add_zero, mul_apply, h3]
    by_cases h4 : p = q
    · by_cases h5 : p = -q
      · subst h4
        simp only [← h5, ite_true, smul_apply, add_apply]
        ring
      · subst h4
        simp only [h5, ite_true, ite_false, smul_apply, add_apply, zero_apply]
        ring
    · by_cases h5 : p = -q
      · simp only [h5, ite_true, smul_apply, add_apply, cosWave_neg]
        split_ifs with h6
        · exact absurd (h5.trans h6) h4
        · simp only [zero_apply]
          ring
      · simp [h4, h5]
  rw [truncation_eq, Finset.sum_congr rfl fun p _ => h1 p, ← Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Λ q, Finset.sum_ite_eq' Λ (-q), ite_eq_left hq,
    ite_eq_left (hΛ q hq), smul_smul, ← two_smul ℝ, smul_smul]
  have h2 : ((2 * Real.pi) ^ 2)⁻¹ * ((2 * Real.pi) ^ 2 / 2) * 2 = 1 := by field_simp
  rw [h2, one_smul]

/-- A sine with wave numbers in a symmetric set `Λ` is not changed by the truncation. -/
lemma truncation_sinWave (hΛ : ∀ p ∈ Λ, -p ∈ Λ) {q : ℤ × ℤ} (hq : q ∈ Λ) :
    truncation Λ (sinWave q) = sinWave q := by
  by_cases h0 : q = 0
  · have h : sinWave q = 0 := by
      ext ⟨t, x, y⟩
      simp [sinWave_apply, h0]
    rw [h, map_zero]
  · -- The sine is a derivative of the cosine.
    by_cases h1 : q.1 = 0
    · have h2 : (q.2 : ℝ) ≠ 0 := by exact_mod_cast fun h2 => h0 (Prod.ext h1 h2)
      have h3 : sinWave q = (-(q.2 : ℝ)⁻¹) • dy (cosWave q) := by
        rw [dy_cosWave, smul_smul, neg_mul_neg, inv_mul_cancel₀ h2, one_smul]
      rw [h3, map_smul, truncation_dy, truncation_cosWave hΛ hq]
    · have h2 : (q.1 : ℝ) ≠ 0 := by exact_mod_cast h1
      have h3 : sinWave q = (-(q.1 : ℝ)⁻¹) • dx (cosWave q) := by
        rw [dx_cosWave, smul_smul, neg_mul_neg, inv_mul_cancel₀ h2, one_smul]
      rw [h3, map_smul, truncation_dx, truncation_cosWave hΛ hq]

/-- A factor that depends only on time moves out of the truncation. -/
lemma truncation_spatialIntegral_mul :
    truncation Λ (spatialIntegral f * g) = spatialIntegral f * truncation Λ g := by
  rw [truncation_eq, truncation_eq, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, mul_assoc, spatialIntegral_spatialIntegral_mul,
    spatialIntegral_spatialIntegral_mul]
  ring

/-- The truncation to a symmetric set of wave numbers is a projection. -/
lemma truncation_truncation (hΛ : ∀ p ∈ Λ, -p ∈ Λ) :
    truncation Λ (truncation Λ f) = truncation Λ f := by
  conv_lhs => rw [truncation_eq Λ f]
  rw [map_smul, map_sum, truncation_eq]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_add, truncation_spatialIntegral_mul, truncation_spatialIntegral_mul,
    truncation_cosWave hΛ hp, truncation_sinWave hΛ hp]

/-- The plane wave `cos (k x + l y - ν t)` is not changed by the truncation if `Λ` is symmetric and
contains its wave numbers. -/
lemma truncation_wave (hΛ : ∀ p ∈ Λ, -p ∈ Λ) {k l : ℤ} (hkl : (k, l) ∈ Λ) (ν : ℝ) :
    truncation Λ (wave k l ν) = wave k l ν := by
  have hc : ∃ C D : PeriodicPlane, wave k l ν =
      spatialIntegral C * cosWave (k, l) + spatialIntegral D * sinWave (k, l) := by
    have hπ := Real.pi_pos
    refine ⟨((2 * Real.pi) ^ 2)⁻¹ • wave 0 0 ν,
      ((2 * Real.pi) ^ 2)⁻¹ • -complexWave 0 0 (ν * Complex.I) Complex.I, ?_⟩
    ext ⟨t, x, y⟩
    rw [PeriodicPlane.add_apply, PeriodicPlane.mul_apply, PeriodicPlane.mul_apply,
      spatialIntegral_apply, spatialIntegral_apply, map_smul, map_smul, map_neg,
      integral_apply (wave 0 0 ν), integral_apply (complexWave 0 0 (ν * Complex.I) Complex.I)]
    simp only [wave_apply, complexWave_apply, cosWave_apply, sinWave_apply]
    simp only [Int.cast_zero, zero_mul, zero_sub, Real.cos_neg, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      Real.exp_zero, one_mul]
    rw [Real.cos_sub]
    field_simp
  obtain ⟨C, D, h⟩ := hc
  rw [h, map_add, truncation_spatialIntegral_mul, truncation_spatialIntegral_mul,
    truncation_cosWave hΛ hkl, truncation_sinWave hΛ hkl]

end PeriodicPlane
