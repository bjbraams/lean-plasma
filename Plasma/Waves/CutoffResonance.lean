/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Plasma.Waves.ColdPlasma
/-!

# Cutoffs and resonances of waves in a cold plasma

## i. Overview

The square `x` of the refractive index of a wave in a cold plasma satisfies the quadratic equation
`A x² - B x + C = 0`. At a cutoff one of the solutions is zero. This happens exactly if `C = 0`,
that is if one of the elements `P`, `R` and `L` of the permittivity is zero.

At a resonance one of the solutions is unbounded. This happens where `A` tends to zero while `B`
does not. For `B > 0` the solution `2 C / (B + √(B² - 4 A C))` stays finite and tends to `C / B`,
and the other solution `(B + √(B² - 4 A C)) / (2 A)` is unbounded.

## ii. Key results

- `Plasma.ColdPermittivity.cutoff_iff` : The condition for a cutoff.
- `Plasma.tendsto_finiteRoot` : The solution that stays finite at a resonance.
- `Plasma.tendsto_resonantRoot` : The solution that is unbounded at a resonance.

## iii. Table of contents

- A. Cutoffs
- B. Resonances

## iv. References

* T. H. Stix, Waves in Plasmas, on cutoffs and resonances. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open Filter Topology

/-!

## A. Cutoffs

-/

/-- The refractive index zero satisfies the dispersion relation if and only if `P`, `R` or `L` is
zero. -/
lemma ColdPermittivity.cutoff_iff (K : ColdPermittivity) (θ : ℝ) :
    K.coeffA θ * 0 ^ 2 - K.coeffB θ * 0 + K.coeffC = 0 ↔ K.P = 0 ∨ K.R = 0 ∨ K.L = 0 := by
  simp [ColdPermittivity.coeffC, or_assoc]

/-!

## B. Resonances

-/

/-- The solution of `A x² - B x + C = 0` that stays finite for `A → 0`, where `B > 0`. -/
noncomputable def finiteRoot (A B C : ℝ) : ℝ := 2 * C / (B + √(B ^ 2 - 4 * A * C))

/-- The solution of `A x² - B x + C = 0` that is unbounded for `A → 0`, where `B > 0`. -/
noncomputable def resonantRoot (A B C : ℝ) : ℝ := (B + √(B ^ 2 - 4 * A * C)) / (2 * A)

variable {A B C : ℝ}

/-- The finite and the resonant root are the solutions of the quadratic equation. -/
lemma quadratic_iff_finiteRoot_or_resonantRoot (hA : A ≠ 0) (hB : 0 < B)
    (hd : 0 ≤ B ^ 2 - 4 * A * C) (x : ℝ) :
    A * x ^ 2 - B * x + C = 0 ↔ x = finiteRoot A B C ∨ x = resonantRoot A B C := by
  have hs := Real.sq_sqrt hd
  have hpos : 0 < B + √(B ^ 2 - 4 * A * C) := add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)
  have hf : A * x ^ 2 - B * x + C = A * ((x - finiteRoot A B C) * (x - resonantRoot A B C)) := by
    rw [finiteRoot, resonantRoot]
    generalize √(B ^ 2 - 4 * A * C) = r at *
    have hr : B + r ≠ 0 := hpos.ne'
    field_simp
    linear_combination x * hs
  rw [hf, mul_eq_zero, or_iff_right hA, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma tendsto_denominator (hB : 0 < B) :
    Tendsto (fun A => B + √(B ^ 2 - 4 * A * C)) (𝓝 0) (𝓝 (2 * B)) := by
  have h : Continuous fun A => B + √(B ^ 2 - 4 * A * C) := by fun_prop
  have h0 := h.tendsto 0
  simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq hB.le, ← two_mul] at h0
  exact h0

/-- The finite root tends to `C / B` at a resonance. -/
lemma tendsto_finiteRoot (hB : 0 < B) :
    Tendsto (fun A => finiteRoot A B C) (𝓝 0) (𝓝 (C / B)) := by
  have h := (tendsto_const_nhds (x := 2 * C)).div (tendsto_denominator (C := C) hB)
    (mul_pos two_pos hB).ne'
  rwa [mul_div_mul_left _ _ two_ne_zero] at h

/-- The resonant root is unbounded at a resonance. -/
lemma tendsto_resonantRoot (hB : 0 < B) :
    Tendsto (fun A => |resonantRoot A B C|) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun A => |B + √(B ^ 2 - 4 * A * C)|) (𝓝[≠] 0) (𝓝 |2 * B|) :=
    ((tendsto_denominator hB).mono_left nhdsWithin_le_nhds).abs
  have h2 : Tendsto (fun A : ℝ => |(2 * A)⁻¹|) (𝓝[≠] 0) atTop := by
    have h : Tendsto (fun A : ℝ => 2⁻¹ * ‖A⁻¹‖) (𝓝[≠] 0) atTop :=
      (tendsto_norm_inv_nhdsNE_zero_atTop).const_mul_atTop (by norm_num)
    refine h.congr fun A => ?_
    rw [mul_inv, abs_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine (h1.pos_mul_atTop (abs_pos.mpr (mul_pos two_pos hB).ne') h2).congr fun A => ?_
  rw [resonantRoot, div_eq_mul_inv, abs_mul]

end Plasma
