/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-!

# Linear response with a positive and a skew part

The inverse of `A + M` for positive definite `A` and skew `M`.

## i. Overview

Let `A` be a symmetric positive definite linear map and `M` a skew linear map on a real inner
product space of finite dimension. The sum `A + M` is invertible. Its inverse `L` has a positive
quadratic form, and the inverse of `A - M` is the transpose of `L`.

## ii. Key results

- `skewResponse` : The inverse of `A + M`.
- `bijective_add_of_skew` : The sum is invertible.
- `inner_skewResponse_pos` : The response is positive.
- `inner_skewResponse_comm` : The transpose of the response is that with the opposite skew part.

## iii. Table of contents

- A. The response

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace

/-!

## A. The response

-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A M : E →ₗ[ℝ] E}

/-- The quadratic form of a skew linear map vanishes. -/
lemma inner_self_eq_zero_of_skew (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ) (x : E) :
    ⟪x, M x⟫_ℝ = 0 := by
  have h := hM x x
  rw [real_inner_comm] at h
  linarith

/-- The sum of a positive definite and a skew linear map is invertible. -/
lemma bijective_add_of_skew [FiniteDimensional ℝ E] (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ) : Function.Bijective (A + M) := by
  have hinj : Function.Injective (A + M) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra h0
    have h1 : ⟪x, (A + M) x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    rw [LinearMap.add_apply, inner_add_right, inner_self_eq_zero_of_skew hM, add_zero] at h1
    exact (hA x h0).ne' h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The inverse of `A + M`. It is the linear response to a force when `A` is the dissipative and `M`
the skew part of the equation. -/
noncomputable def skewResponse (A M : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := Ring.inverse (A + M)

section

variable [FiniteDimensional ℝ E] (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
  (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ)

include hA hM

/-- The response solves the linear equation. -/
lemma add_skewResponse_apply (b : E) : (A + M) (skewResponse A M b) = b := by
  have hu : IsUnit (A + M) := (Module.End.isUnit_iff _).mpr (bijective_add_of_skew hA hM)
  exact congrArg (fun L : E →ₗ[ℝ] E => L b) (Ring.mul_inverse_cancel _ hu)

/-- The response is the only solution of the linear equation. -/
lemma eq_skewResponse_iff (b x : E) : x = skewResponse A M b ↔ (A + M) x = b := by
  refine ⟨fun h => h ▸ add_skewResponse_apply hA hM b, fun h => ?_⟩
  exact (bijective_add_of_skew hA hM).1 (h.trans (add_skewResponse_apply hA hM b).symm)

/-- The quadratic form of the response is that of the positive part of the equation. -/
lemma inner_skewResponse_self (b : E) :
    ⟪b, skewResponse A M b⟫_ℝ = ⟪skewResponse A M b, A (skewResponse A M b)⟫_ℝ := by
  nth_rw 1 [← add_skewResponse_apply hA hM b]
  rw [real_inner_comm, LinearMap.add_apply, inner_add_right, inner_self_eq_zero_of_skew hM,
    add_zero]

/-- The quadratic form of the response is positive. -/
lemma inner_skewResponse_pos {b : E} (hb : b ≠ 0) : 0 < ⟪b, skewResponse A M b⟫_ℝ := by
  rw [inner_skewResponse_self hA hM]
  refine hA _ fun h => hb ?_
  rw [← add_skewResponse_apply hA hM b, h, map_zero]

/-- The response with the opposite skew part is the transpose of the response. -/
lemma inner_skewResponse_comm (hAs : A.IsSymmetric) (a b : E) :
    ⟪a, skewResponse A M b⟫_ℝ = ⟪b, skewResponse A (-M) a⟫_ℝ := by
  have hM' (x y : E) : ⟪(-M) x, y⟫_ℝ = -⟪x, (-M) y⟫_ℝ := by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hM x y]
  have ha := add_skewResponse_apply hA hM' a
  have hb := add_skewResponse_apply hA hM b
  set x := skewResponse A M b
  set y := skewResponse A (-M) a
  rw [← ha, ← hb, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_left,
    LinearMap.neg_apply, inner_neg_left, hM y x, neg_neg, hAs y x, hM x y,
    real_inner_comm (A x) y, real_inner_comm (M x) y, hM x y]

end
