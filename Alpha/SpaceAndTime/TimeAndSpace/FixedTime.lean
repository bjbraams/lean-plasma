/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import Physlib.SpaceAndTime.Time.InnerProductSpace
public import Aesop
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import Alpha.SpaceAndTime.Time.Derivatives
/-!

# Fields at a fixed time, at a fixed position and along a path

Derivatives of a field of time and position at a fixed time, at a fixed position and along a path.

## i. Overview

A field `f : Time → Space → M` is differentiable as a function of time and position if its
uncurried form `↿f` on `Time × Space` is. This module records that such a field is then
differentiable in the position at each fixed time and in the time at each fixed position. The
same holds for continuous differentiability of any order.

The rate of change of the field at the position of a moving point is the partial derivative in time
plus the velocity of the point times the gradient.

## ii. Key results

- `TimeAndSpace.differentiable_fixedTime` : A differentiable field is differentiable in the position
  at a fixed time.
- `TimeAndSpace.differentiable_fixedPosition` : A differentiable field is differentiable in the time
  at a fixed position.
- `TimeAndSpace.contDiff_fixedTime` : A field that is `n` times continuously differentiable is so in
  the position at a fixed time.
- `TimeAndSpace.deriv_field_path` : The rate of change of a field along a path.

## iii. Table of contents

- A. Fixed time and fixed position
- B. The derivative along a path

## iv. References

* None.
-/

@[expose] public section

namespace TimeAndSpace

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → Space → M}

/-!

## A. Fixed time and fixed position

-/

/-- A differentiable function of time and position is differentiable in position at a fixed time. -/
lemma differentiable_fixedTime (hf : Differentiable ℝ ↿f) (t : Time) : Differentiable ℝ (f t) :=
  hf.comp ((differentiable_const t).prodMk differentiable_id)

/-- A differentiable function of time and position is differentiable in time at a fixed position. -/
lemma differentiable_fixedPosition (hf : Differentiable ℝ ↿f) (x : Space) :
    Differentiable ℝ fun t => f t x :=
  hf.comp (differentiable_id.prodMk (differentiable_const x))

/-- A function of time and position that is `n` times continuously differentiable is so in position
at a fixed time. -/
lemma contDiff_fixedTime {n : WithTop ℕ∞} (hf : ContDiff ℝ n ↿f) (t : Time) :
    ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-!

## B. The derivative along a path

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
