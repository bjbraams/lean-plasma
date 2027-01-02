/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# The smoothness of the divergence

The divergence of a vector field has one derivative less than the field.

## i. Overview

The divergence `∇ ⬝ f` of a vector field `f` on space is a sum of first partial derivatives of its
components. If `f` is `n + 1` times continuously differentiable, the divergence is therefore `n`
times continuously differentiable. The order `n` may be infinite, and the dimension is arbitrary.
The corresponding result for the curl is `Space.curl_contDiff` of PhyslibAlpha.

## ii. Key results

- `Space.contDiff_div` : The divergence of a field of class `n + 1` is of class `n`.

## iii. Table of contents

- A. The divergence

## iv. References

* None.
-/

@[expose] public section

namespace Space

variable {n : WithTop ℕ∞}

/-!

## A. The divergence

-/

/-- If a vector field `f` on `d`-dimensional space is `n + 1` times continuously differentiable,
then its divergence `∇ ⬝ f` is `n` times continuously differentiable. -/
lemma contDiff_div {d : ℕ} {f : Space d → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (∇ ⬝ f) := by
  have h (i : Fin d) : ContDiff ℝ n (∂[i] fun x => f x i) :=
    ((contDiff_euclidean.mp hf i).fderiv_right le_rfl).clm_apply contDiff_const
  exact ContDiff.sum (f := fun i x => ∂[i] (fun x => f x i) x) fun i _ => h i

end Space
