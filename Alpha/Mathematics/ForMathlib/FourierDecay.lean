/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
/-!

# The decay of the Fourier transform of a smooth function

The Fourier transform of a function with `N` integrable derivatives decays as the power `-N`.

## i. Overview

For a function `g` on a Euclidean space with `N` integrable derivatives the Fourier transform of the
derivative of order `N` is the product of the Fourier transform of `g` and `N` factors of the
frequency `k`. The Fourier transform of an integrable function is bounded by the integral of its
norm, and so `(2 π |k|)ᴺ |𝓕 g (k)|` is bounded by the integral of the norm of that derivative.

## ii. Key results

- `Real.pow_mul_norm_fourier_le` : The bound for the Fourier transform.

## iii. Table of contents

- A. The bound for the Fourier transform

## iv. References

* None.
-/

@[expose] public section

open FourierTransform MeasureTheory

open scoped Real

/-!

## A. The bound for the Fourier transform

-/

/-- The product of `(2 π |k|)ᴺ` and the Fourier transform of `g` at `k` is bounded by the integral
of the norm of the derivative of order `N` of `g`. -/
lemma Real.pow_mul_norm_fourier_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {g : V → ℂ} {N : ℕ}
    (hg : ContDiff ℝ N g) (hgi : ∀ j ≤ N, Integrable (iteratedFDeriv ℝ j g)) (k : V) :
    (2 * π * ‖k‖) ^ N * ‖𝓕 g k‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N g v‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases N.eq_zero_or_pos with rfl | hN
    · have h : ‖𝓕 g 0‖ ≤ ∫ v, ‖g v‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      simpa using h
    · rw [norm_zero, mul_zero, zero_pow hN.ne', zero_mul]
      positivity
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h1 := congrFun (Real.fourier_iteratedFDeriv (N := N) hg
    (fun j hj => hgi j (by exact_mod_cast hj)) le_rfl) k
  have h2 : ‖𝓕 (iteratedFDeriv ℝ N g) k‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N g v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1] at h2
  have h3 := (ContinuousMultilinearMap.le_opNorm
    (VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 g) k N) fun _ => k).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [VectorFourier.fourierPowSMulRight_apply] at h3
  have hkk : innerSL ℝ k k = ‖k‖ ^ 2 := by simp
  simp only [norm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    neg_apply, hkk, norm_pow, norm_neg, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_one,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat] at h3
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h3) (pow_pos hk0 N)
  rw [mul_pow, mul_pow]
  ring
