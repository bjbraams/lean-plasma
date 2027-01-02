/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.TimeAndSpace.FixedTime
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# The derivative of a field along a path

The rate of change of a field of time and position along a path.

## i. Overview

The rate of change of a field at the position of a moving point is the partial derivative in time
plus the velocity of the point times the gradient. For a field that does not depend on time this is
`Time.deriv_comp_path`.

## ii. Key results

- `TimeAndSpace.deriv_field_path` : The rate of change of a field along a path.

## iii. Table of contents

- A. The derivative along a path

## iv. References

* None.
-/

@[expose] public section

namespace TimeAndSpace

/-!

## A. The derivative along a path

-/

open Time Space in
/-- The rate of change of a time-dependent scalar field along a differentiable path. -/
lemma deriv_field_path {x : Time → Space} (hx : Differentiable ℝ x) {f : Time → Space → ℝ}
    (hf : Differentiable ℝ ↿f) (t : Time) : ∂ₜ (fun t => f t (x t)) t =
      ∂ₜ (fun t' => f t' (x t)) t + ∑ j, ∂ₜᵥ x t j * ∂[j] (f t) (x t) := by
  have hcomp : HasFDerivAt (fun t => ↿f (t, x t))
      ((fderiv ℝ ↿f (t, x t)).comp ((ContinuousLinearMap.id ℝ Time).prod (fderiv ℝ x t))) t :=
    (hf (t, x t)).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hx t).hasFDerivAt)
  have hsplit : ((1 : Time), fderiv ℝ x t 1) = (1, 0) + (0, fderiv ℝ x t 1) := by simp
  have hsum : fderiv ℝ (f t) (x t) (fderiv ℝ x t 1) =
      ∑ j, ∂ₜᵥ x t j * ∂[j] (f t) (x t) := by
    rw [Space.fderiv_eq_sum_deriv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivVec_space hx, deriv_space hx, smul_eq_mul, Time.deriv_eq]
  have hval : ∂ₜ (fun t => f t (x t)) t = fderiv ℝ ↿f (t, x t) (1, fderiv ℝ x t 1) := by
    rw [Time.deriv_eq]
    exact congrArg (fun L => L 1) hcomp.fderiv
  rw [hval, hsplit, map_add, ← fderiv_time_eq_fderiv_curry f t 1 (x t) hf,
    ← fderiv_space_eq_fderiv_curry f t (x t) _ hf, hsum, Time.deriv_eq]

end TimeAndSpace
