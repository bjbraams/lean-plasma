/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.ColdPlasma
public import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# Cutoffs and resonances of waves in a cold plasma

The frequencies at which the refractive index is zero or infinite.

## i. Overview

The square `x` of the refractive index of a wave in a cold plasma satisfies the quadratic equation
`A x² - B x + C = 0`. At a cutoff one of the solutions is zero. This happens exactly if `C = 0`,
that is if one of the elements `P`, `R` and `L` of the permittivity is zero.

At a resonance one of the solutions is unbounded. This happens where `A` tends to zero while `B`
does not. Let `q = B ± √(B² - 4 A C)` with the sign of `B`, so that the two terms do not cancel. The
solution `2 C / q` stays finite and tends to `C / B`, and the other solution `q / (2 A)` is
unbounded. In a cold plasma `B` is negative at a resonance, or zero. Along a change of the density,
of the magnetic field or of the direction of propagation all three coefficients change. The limits
are therefore stated for coefficients that depend on a parameter.

## ii. Key results

- `Plasma.ColdPermittivity.cutoff_iff` : The condition for a cutoff.
- `Plasma.tendsto_finiteRoot` : The solution that stays finite at a resonance.
- `Plasma.tendsto_resonantRoot` : The solution that is unbounded at a resonance.
- `Plasma.ColdPermittivity.coeffB_nonpos_of_coeffA_eq_zero` : The sign of `B` at a resonance.
- `Plasma.ColdPermittivity.tendsto_resonantRoot` : The resonance of a cold plasma.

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

/-- The number `B + √(B² - 4 A C)` for `B > 0` and `B - √(B² - 4 A C)` for `B < 0`. The two terms do
not cancel for `A → 0`. -/
noncomputable def rootDenominator (A B C : ℝ) : ℝ := B + SignType.sign B * √(B ^ 2 - 4 * A * C)

/-- The solution of `A x² - B x + C = 0` that stays finite for `A → 0`, where `B ≠ 0`. -/
noncomputable def finiteRoot (A B C : ℝ) : ℝ := 2 * C / rootDenominator A B C

/-- The solution of `A x² - B x + C = 0` that is unbounded for `A → 0`, where `B ≠ 0`. -/
noncomputable def resonantRoot (A B C : ℝ) : ℝ := rootDenominator A B C / (2 * A)

variable {A B C : ℝ}

/-- The finite and the resonant root are the solutions of the quadratic equation. -/
lemma quadratic_iff_finiteRoot_or_resonantRoot (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : 0 ≤ B ^ 2 - 4 * A * C) (x : ℝ) :
    A * x ^ 2 - B * x + C = 0 ↔ x = finiteRoot A B C ∨ x = resonantRoot A B C := by
  have hs := Real.sq_sqrt hd
  have hr0 := Real.sqrt_nonneg (B ^ 2 - 4 * A * C)
  have hq : rootDenominator A B C ≠ 0 ∧
      rootDenominator A B C ^ 2 - 2 * B * rootDenominator A B C + 4 * A * C = 0 := by
    rw [rootDenominator]
    generalize √(B ^ 2 - 4 * A * C) = r at *
    rcases hB.lt_or_gt with h | h
    · rw [sign_neg h]
      simp only [SignType.coe_neg_one, neg_one_mul]
      exact ⟨by linarith, by linear_combination hs⟩
    · rw [sign_pos h]
      simp only [SignType.coe_one, one_mul]
      exact ⟨by linarith, by linear_combination hs⟩
  have hf : A * x ^ 2 - B * x + C = A * ((x - finiteRoot A B C) * (x - resonantRoot A B C)) := by
    rw [finiteRoot, resonantRoot]
    generalize rootDenominator A B C = q at *
    have hq0 := hq.1
    field_simp
    linear_combination x * hq.2
  rw [hf, mul_eq_zero, or_iff_right hA, mul_eq_zero, sub_eq_zero, sub_eq_zero]

variable {ι : Type*} {l : Filter ι} {a b c : ι → ℝ}

/-- For `a → 0` the denominator tends to `2 B`, where `B ≠ 0` is the limit of `b`. -/
private lemma tendsto_rootDenominator (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : B ≠ 0) :
    Tendsto (fun i => rootDenominator (a i) (b i) (c i)) l (𝓝 (2 * B)) := by
  have h := ((hb.pow 2).sub ((ha.const_mul 4).mul hc)).sqrt
  simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq_eq_abs] at h
  rcases hB.lt_or_gt with h0 | h0
  · rw [abs_of_neg h0] at h
    refine ((hb.sub h).congr' ?_).trans_eq (by ring_nf)
    filter_upwards [hb.eventually_lt_const h0] with i hi
    rw [rootDenominator, sign_neg hi]
    simp only [SignType.coe_neg_one]
    ring
  · rw [abs_of_pos h0] at h
    refine ((hb.add h).congr' ?_).trans_eq (by ring_nf)
    filter_upwards [hb.eventually_const_lt h0] with i hi
    rw [rootDenominator, sign_pos hi]
    simp only [SignType.coe_one]
    ring

/-- Let the coefficients change such that `A → 0`, `B → B₀ ≠ 0` and `C → C₀`. The finite root then
tends to `C₀ / B₀`. -/
lemma tendsto_finiteRoot (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : B ≠ 0) :
    Tendsto (fun i => finiteRoot (a i) (b i) (c i)) l (𝓝 (C / B)) := by
  have h := (hc.const_mul 2).div (tendsto_rootDenominator ha hb hc hB) (mul_ne_zero two_ne_zero hB)
  rwa [mul_div_mul_left _ _ two_ne_zero] at h

/-- Let the coefficients change such that `A → 0` with `A ≠ 0`, `B → B₀ ≠ 0` and `C → C₀`. The
resonant root is then unbounded. -/
lemma tendsto_resonantRoot (ha : Tendsto a l (𝓝[≠] 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : B ≠ 0) :
    Tendsto (fun i => |resonantRoot (a i) (b i) (c i)|) l atTop := by
  have h1 := (tendsto_rootDenominator (ha.mono_right nhdsWithin_le_nhds) hb hc hB).abs
  have h2 : Tendsto (fun A : ℝ => |(2 * A)⁻¹|) (𝓝[≠] 0) atTop := by
    have h : Tendsto (fun A : ℝ => 2⁻¹ * ‖A⁻¹‖) (𝓝[≠] 0) atTop :=
      (tendsto_norm_inv_nhdsNE_zero_atTop).const_mul_atTop (by norm_num)
    refine h.congr fun A => ?_
    rw [mul_inv, abs_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine (h1.pos_mul_atTop (abs_pos.mpr (mul_ne_zero two_ne_zero hB))
    (h2.comp ha)).congr fun i => ?_
  rw [Function.comp_apply, resonantRoot, div_eq_mul_inv, abs_mul]

/-- Where the coefficient `A` of a cold plasma vanishes, the coefficient `B` is not positive, since
`B cos² θ = -(S² + D² cos² θ) sin² θ`. The limit of `B` at a resonance is therefore not positive. -/
lemma ColdPermittivity.coeffB_nonpos_of_coeffA_eq_zero {K : ColdPermittivity} {θ : ℝ}
    (h : K.coeffA θ = 0) : K.coeffB θ ≤ 0 := by
  have hs := Real.sin_sq_add_cos_sq θ
  rw [coeffA] at h
  rw [coeffB, K.R_mul_L]
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · rw [hc] at h hs
    have h1 : K.S = 0 := by nlinarith
    rw [h1]
    nlinarith [mul_nonneg (sq_nonneg K.D) (sq_nonneg (Real.sin θ))]
  · refine nonpos_of_mul_nonpos_left ?_ (sq_pos_of_ne_zero hc)
    have h1 : ((K.S ^ 2 - K.D ^ 2) * Real.sin θ ^ 2 + K.P * K.S * (1 + Real.cos θ ^ 2)) *
        Real.cos θ ^ 2 = -((K.S ^ 2 + K.D ^ 2 * Real.cos θ ^ 2) * Real.sin θ ^ 2) := by
      linear_combination K.S * (1 + Real.cos θ ^ 2) * h
    rw [h1]
    exact neg_nonpos.mpr (by positivity)

/-- At a resonance of a cold plasma, where `A → 0` while `B` has a limit other than zero, one
solution for the square of the refractive index is unbounded. The permittivity `K` and the angle `θ`
between the wave vector and the magnetic field may both change. -/
lemma ColdPermittivity.tendsto_resonantRoot {K : ι → ColdPermittivity} {θ : ι → ℝ}
    (ha : Tendsto (fun i => (K i).coeffA (θ i)) l (𝓝[≠] 0))
    (hb : Tendsto (fun i => (K i).coeffB (θ i)) l (𝓝 B))
    (hc : Tendsto (fun i => (K i).coeffC) l (𝓝 C)) (hB : B ≠ 0) :
    Tendsto (fun i => |resonantRoot ((K i).coeffA (θ i)) ((K i).coeffB (θ i)) (K i).coeffC|)
      l atTop :=
  Plasma.tendsto_resonantRoot ha hb hc hB

end Plasma
