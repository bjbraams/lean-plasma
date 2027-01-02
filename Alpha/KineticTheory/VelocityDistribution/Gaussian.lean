/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Gaussian
/-!

# Continuity and boundedness of Gaussian velocity distributions

A Gaussian velocity distribution is continuous and bounded.

## i. Overview

The Gaussian velocity distribution of `PhyslibAlpha.KineticTheory.VelocityDistribution.Gaussian`
includes the Maxwellian and the bi-Maxwellian. This module adds that it is a continuous and bounded
function of the velocity.

## ii. Key results

All names are in the namespace `KineticTheory.VelocityDistribution`.

- `continuous_gaussianDistribution` : The distribution is continuous.
- `exists_norm_gaussianDistribution_le` : The distribution is bounded.

## iii. Table of contents

- A. Continuity and boundedness

## iv. References

* None.
-/

@[expose] public section

namespace KineticTheory.VelocityDistribution

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-!

## A. Continuity and boundedness

-/

/-- A Gaussian distribution is continuous. -/
lemma continuous_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0) :
    Continuous (gaussianDistribution n u w) := by
  have h : gaussianDistribution n u w = fun v => n * ∏ i, ((√(2 * Real.pi * w i))⁻¹ *
      Real.exp (-(v i - u i) ^ 2 / (2 * w i))) := by
    funext v
    simp only [gaussianDistribution, gaussianPDFReal_def]
  rw [h]
  fun_prop

/-- The norm of a Gaussian distribution is the Gaussian distribution of density `|n|`. -/
lemma norm_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖gaussianDistribution n u w v‖ = gaussianDistribution |n| u w v := by
  rw [gaussianDistribution, gaussianDistribution, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]

/-- A Gaussian distribution is bounded. -/
lemma exists_norm_gaussianDistribution_le (n : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → ℝ≥0) : ∃ C, ∀ v, ‖gaussianDistribution n u w v‖ ≤ C := by
  refine ⟨|n| * ∏ i, (√(2 * Real.pi * w i))⁻¹, fun v => ?_⟩
  rw [norm_gaussianDistribution, gaussianDistribution]
  gcongr with i
  · exact fun i _ => gaussianPDFReal_nonneg _ _ _
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_div]
  exact neg_nonpos.mpr (by positivity)

end KineticTheory.VelocityDistribution
