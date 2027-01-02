/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Basic
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# Fields that travel with a constant velocity

The derivatives of a field that moves without change of form.

## i. Overview

A field `f` on space that is carried with the constant velocity `c` has the value `f (x - t c)` at
the time `t` and the position `x`. Its derivative with respect to the position is the travelling
derivative of `f`, and its rate of change is `-(c ⬝ ∇)` of the field.

## ii. Key results

- `TimeAndSpace.travellingField` : The field carried with a constant velocity.
- `TimeAndSpace.deriv_travellingField` : The derivative with respect to the position.
- `TimeAndSpace.time_deriv_travellingField` : The rate of change.

## iii. Table of contents

- A. Travelling fields

## iv. References

* None.
-/

@[expose] public section

namespace TimeAndSpace

open Time Space

/-!

## A. Travelling fields

-/

/-- The field `f` carried with the constant velocity `c`. -/
noncomputable def travellingField {M : Type} (c : EuclideanSpace ℝ (Fin 3)) (f : Space → M)
    (t : Time) (x : Space) : M := f (-(t.val • c) +ᵥ x)

/-- The space derivative of a travelling field is the travelling derivative. -/
lemma deriv_travellingField {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (c : EuclideanSpace ℝ (Fin 3)) {f : Space → M} (hf : Differentiable ℝ f) (t : Time)
    (x : Space) (j : Fin 3) :
    ∂[j] (travellingField c f t) x = travellingField c (∂[j] f) t x := by
  have h1 := (hf (-(t.val • c) +ᵥ x)).hasFDerivAt.comp x
    (differentiable_vadd (-(t.val • c)) x).hasFDerivAt
  rw [Space.deriv_eq]
  refine (congrArg (fun L => L (basis j)) h1.fderiv).trans ?_
  rw [fderiv_vadd, ContinuousLinearMap.comp_id]
  rfl

/-- The translation of the position by `-t c` is differentiable in time and position. -/
private lemma differentiable_translation (c : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ fun q : Time × Space => -(q.1.val • c) +ᵥ q.2 := by
  have h : (fun q : Time × Space => -(q.1.val • c) +ᵥ q.2) = fun q =>
      q.2 - q.1.val • ∑ j, c j • basis j := by
    funext q
    ext i
    simp [basis_apply, sub_eq_neg_add]
  rw [h]
  fun_prop

/-- A travelling field is a differentiable function of time and space. -/
lemma differentiable_travellingField {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (c : EuclideanSpace ℝ (Fin 3)) {f : Space → M} (hf : Differentiable ℝ f) :
    Differentiable ℝ ↿(travellingField c f) := hf.comp (differentiable_translation c)

/-- The rate of change of a travelling scalar field is `-(c ⬝ ∇)` of the field. -/
lemma time_deriv_travellingField (c : EuclideanSpace ℝ (Fin 3)) {f : Space → ℝ}
    (hf : Differentiable ℝ f) (t : Time) (x : Space) :
    ∂ₜ (fun t => travellingField c f t x) t = -∑ j, c j * ∂[j] (travellingField c f t) x := by
  have hw : Differentiable ℝ fun t : Time => -(t.val • c) := by fun_prop
  have hX : Differentiable ℝ fun t : Time => -(t.val • c) +ᵥ x :=
    differentiable_fixedPosition (f := fun t x => -(t.val • c) +ᵥ x)
      (differentiable_translation c) x
  have h1 := TimeAndSpace.deriv_field_path hX (f := fun _ => f) (hf.comp differentiable_snd) t
  have h2 : ∂ₜᵥ (fun t : Time => -(t.val • c) +ᵥ x) t = -c := by
    rw [derivVec_vadd hw (differentiable_const x)]
    have h3 : ∂ₜ (fun t : Time => -(t.val • c)) t = -c := by
      refine deriv_comp_val (γ := fun r : ℝ => -(r • c)) ?_
      simpa using ((hasDerivAt_id t.val).smul_const c).fun_neg
    have h4 : ∂ₜᵥ (fun _ : Time => x) t = 0 := by simp [derivVec_eq]
    rw [h3, h4, add_zero]
  have h5 : ∂ₜ (fun _ : Time => f (-(t.val • c) +ᵥ x)) t = 0 := by simp [Time.deriv_eq]
  simp only [deriv_travellingField c hf]
  refine h1.trans ?_
  simp only [h2, h5, zero_add, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rfl

end TimeAndSpace
