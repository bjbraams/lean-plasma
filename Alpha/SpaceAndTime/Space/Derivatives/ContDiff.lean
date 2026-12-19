/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# The differentiability of the curl and the divergence

The curl and the divergence of a vector field have one derivative less than the field.

## i. Overview

If a vector field on space is `n + 1` times continuously differentiable, then its curl and its
divergence are `n` times continuously differentiable.

## ii. Key results

- `Space.contDiff_curl` : The curl.
- `Space.contDiff_div` : The divergence.

## iii. Table of contents

- A. The curl and the divergence

## iv. References

The results are standard calculus.
-/

@[expose] public section

namespace Space

/-!

## A. The curl and the divergence

-/

/-- The curl of a vector field has one derivative less. -/
lemma contDiff_curl {n : ℕ} {f : Space → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (∇ ⨯ f) := by
  have h1 (i j : Fin 3) : ContDiff ℝ n (∂[i] fun x => f x j) :=
    ((contDiff_euclidean.mp hf j).fderiv_right (by norm_cast)).clm_apply contDiff_const
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h1 1 2).sub (h1 2 1)
  · exact (h1 2 0).sub (h1 0 2)
  · exact (h1 0 1).sub (h1 1 0)

/-- The divergence of a vector field has one derivative less. -/
lemma contDiff_div {n : ℕ} {f : Space → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (∇ ⬝ f) := by
  have h1 (i : Fin 3) : ContDiff ℝ n (∂[i] fun x => f x i) :=
    ((contDiff_euclidean.mp hf i).fderiv_right (by norm_cast)).clm_apply contDiff_const
  exact ContDiff.sum (f := fun i x => ∂[i] (fun x => f x i) x) fun i _ => h1 i

end Space
