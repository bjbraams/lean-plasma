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
does not. For `B > 0` the solution `2 C / (B + √(B² - 4 A C))` stays finite and tends to `C / B`,
and the other solution `(B + √(B² - 4 A C)) / (2 A)` is unbounded. Along a change of the density, of
the magnetic field or of the direction of propagation all three coefficients change. The limits are
therefore stated for coefficients that depend on a parameter.

## ii. Key results

- `Plasma.ColdPermittivity.cutoff_iff` : The condition for a cutoff.
- `Plasma.tendsto_finiteRoot` : The solution that stays finite at a resonance.
- `Plasma.tendsto_resonantRoot` : The solution that is unbounded at a resonance.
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

variable {ι : Type*} {l : Filter ι} {a b c : ι → ℝ}

/-- For `a → 0` the number `b + √(b² - 4 a c)` tends to `2 B`, where `B > 0` is the limit of `b`. -/
private lemma tendsto_denominator (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : 0 < B) :
    Tendsto (fun i => b i + √(b i ^ 2 - 4 * a i * c i)) l (𝓝 (2 * B)) := by
  have h := hb.add (((hb.pow 2).sub ((ha.const_mul 4).mul hc)).sqrt)
  simpa only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq hB.le, ← two_mul] using h

/-- Let the coefficients change such that `A → 0`, `B → B₀ > 0` and `C → C₀`. The finite root then
tends to `C₀ / B₀`. -/
lemma tendsto_finiteRoot (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : 0 < B) :
    Tendsto (fun i => finiteRoot (a i) (b i) (c i)) l (𝓝 (C / B)) := by
  have h := (hc.const_mul 2).div (tendsto_denominator ha hb hc hB) (mul_pos two_pos hB).ne'
  rwa [mul_div_mul_left _ _ two_ne_zero] at h

/-- Let the coefficients change such that `A → 0` with `A ≠ 0`, `B → B₀ > 0` and `C → C₀`. The
resonant root is then unbounded. -/
lemma tendsto_resonantRoot (ha : Tendsto a l (𝓝[≠] 0)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hB : 0 < B) :
    Tendsto (fun i => |resonantRoot (a i) (b i) (c i)|) l atTop := by
  have h1 := (tendsto_denominator (ha.mono_right nhdsWithin_le_nhds) hb hc hB).abs
  have h2 : Tendsto (fun A : ℝ => |(2 * A)⁻¹|) (𝓝[≠] 0) atTop := by
    have h : Tendsto (fun A : ℝ => 2⁻¹ * ‖A⁻¹‖) (𝓝[≠] 0) atTop :=
      (tendsto_norm_inv_nhdsNE_zero_atTop).const_mul_atTop (by norm_num)
    refine h.congr fun A => ?_
    rw [mul_inv, abs_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine (h1.pos_mul_atTop (abs_pos.mpr (mul_pos two_pos hB).ne') (h2.comp ha)).congr fun i => ?_
  rw [Function.comp_apply, resonantRoot, div_eq_mul_inv, abs_mul]

/-- At a resonance of a cold plasma, where `A → 0` while `B` has a positive limit, one solution for
the square of the refractive index is unbounded. The permittivity `K` and the angle `θ` between the
wave vector and the magnetic field may both change. -/
lemma ColdPermittivity.tendsto_resonantRoot {K : ι → ColdPermittivity} {θ : ι → ℝ}
    (ha : Tendsto (fun i => (K i).coeffA (θ i)) l (𝓝[≠] 0))
    (hb : Tendsto (fun i => (K i).coeffB (θ i)) l (𝓝 B))
    (hc : Tendsto (fun i => (K i).coeffC) l (𝓝 C)) (hB : 0 < B) :
    Tendsto (fun i => |resonantRoot ((K i).coeffA (θ i)) ((K i).coeffB (θ i)) (K i).coeffC|)
      l atTop :=
  Plasma.tendsto_resonantRoot ha hb hc hB

end Plasma
