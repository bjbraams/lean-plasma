/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.Axisymmetric
public import Physlib.SpaceAndTime.Time.Derivatives
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# The moment about an axis along a path

The rate of change of the moment of a vector about the `z` axis at a moving point.

## i. Overview

The moment about the `z` axis of the vector `P` at the position `x` is `x P_y - y P_x`. Along a path
both the position and the vector depend on time, and the product rule gives the rate of change.

## ii. Key results

- `Time.deriv_axialMoment` : The rate of change of the moment.

## iii. Table of contents

- A. The product rule

## iv. References

* None.
-/

@[expose] public section

namespace Time

open Space

/-!

## A. The product rule

-/

/-- The time derivative of the axial moment `x P_y - y P_x` of a momentum along a path, by the
product rule. -/
lemma deriv_axialMoment {x : Time → Space} (hx : Differentiable ℝ x)
    {P : Time → EuclideanSpace ℝ (Fin 3)} (hP : ∀ i, Differentiable ℝ fun t => P t i) (t : Time) :
    ∂ₜ (fun t => axialMoment (x t) (P t)) t =
      x t 0 * ∂ₜ (fun t => P t 1) t + ∂ₜᵥ x t 0 * P t 1 -
        (x t 1 * ∂ₜ (fun t => P t 0) t + ∂ₜᵥ x t 1 * P t 0) := by
  have hxi (i : Fin 3) : DifferentiableAt ℝ (fun t => x t i) t := by fun_prop
  have h := (((hxi 0).hasFDerivAt.mul (hP 1 t).hasFDerivAt).fun_sub
    ((hxi 1).hasFDerivAt.mul (hP 0 t).hasFDerivAt)).fderiv
  simp only [axialMoment]
  rw [Time.deriv_eq]
  refine (congrArg (fun L => L 1) h).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq,
    derivVec_space hx]
  ring

end Time
