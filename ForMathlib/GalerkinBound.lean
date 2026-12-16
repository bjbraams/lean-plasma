/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
/-!

# Variational solution of symmetric positive linear equations

The minimum of a quadratic functional on a subspace bounds the exact value.

## i. Overview

Let `A` be a symmetric linear map on a real inner product space and `b` a vector. The quadratic
functional `⟪x, A x⟫ / 2 - ⟪b, x⟫` is minimal at a solution of `A x = b` if `A` is positive. On a
subspace `U` the minimum is attained at the Galerkin solution `x ∈ U`, which satisfies the equation
`⟪u, A x⟫ = ⟪u, b⟫` for all `u ∈ U`. The value `⟪b, x⟫` at the Galerkin solution increases with
the subspace. It is therefore a lower bound for the exact value `⟪b, A⁻¹ b⟫`.

## ii. Key results

- `IsGalerkinSolution` : The solution in a subspace.
- `IsGalerkinSolution.quadratic_sub_eq` : The excess of the functional over its minimum.
- `IsGalerkinSolution.inner_le` : The monotone lower bounds.
- `existsUnique_isGalerkinSolution` : Existence and uniqueness in a subspace of finite dimension.

## iii. Table of contents

- A. The variational solution

## iv. References

* None.
-/

public section

open scoped InnerProductSpace

/-!

## A. The variational solution

-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →ₗ[ℝ] E} {b x y z : E}
  {U V : Submodule ℝ E}

/-- The vector `x` of the subspace `U` satisfies `A x = b` when tested with the vectors of `U`. -/
structure IsGalerkinSolution (A : E →ₗ[ℝ] E) (b : E) (U : Submodule ℝ E) (x : E) : Prop where
  /-- The solution belongs to the subspace. -/
  mem : x ∈ U
  /-- The equation holds when tested with the vectors of the subspace. -/
  inner_eq : ∀ u ∈ U, ⟪u, A x⟫_ℝ = ⟪u, b⟫_ℝ

/-- A solution of the equation is the Galerkin solution in the whole space. -/
lemma isGalerkinSolution_top (h : A x = b) : IsGalerkinSolution A b ⊤ x :=
  ⟨Submodule.mem_top, fun u _ => by rw [h]⟩

namespace IsGalerkinSolution

/-- The quadratic functional at a vector of the subspace exceeds its value at the Galerkin solution
by half the quadratic form of the difference. -/
lemma quadratic_sub_eq (hA : A.IsSymmetric) (hx : IsGalerkinSolution A b U x) (hy : y ∈ U) :
    (⟪y, A y⟫_ℝ / 2 - ⟪b, y⟫_ℝ) - (⟪x, A x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) = ⟪y - x, A (y - x)⟫_ℝ / 2 := by
  have h1 := hx.inner_eq y hy
  have h2 := hx.inner_eq x hx.mem
  have h3 : ⟪x, A y⟫_ℝ = ⟪y, A x⟫_ℝ := by rw [← hA x y, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h3, h1, h2, real_inner_comm y b,
    real_inner_comm x b]
  ring

/-- The Galerkin solution minimizes the quadratic functional on the subspace. -/
lemma quadratic_le (hA : A.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hx : IsGalerkinSolution A b U x) (hy : y ∈ U) :
    ⟪x, A x⟫_ℝ / 2 - ⟪b, x⟫_ℝ ≤ ⟪y, A y⟫_ℝ / 2 - ⟪b, y⟫_ℝ := by
  have h := hx.quadratic_sub_eq hA hy
  have := hpos (y - x)
  linarith

/-- The minimum of the quadratic functional is `-⟪b, x⟫ / 2`. -/
lemma quadratic_eq (hx : IsGalerkinSolution A b U x) :
    ⟪x, A x⟫_ℝ / 2 - ⟪b, x⟫_ℝ = -(⟪b, x⟫_ℝ / 2) := by
  rw [hx.inner_eq x hx.mem, real_inner_comm x b]
  ring

/-- The value `⟪b, x⟫` at the Galerkin solution increases with the subspace. -/
lemma inner_le (hA : A.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (hUV : U ≤ V)
    (hx : IsGalerkinSolution A b U x) (hy : IsGalerkinSolution A b V y) :
    ⟪b, x⟫_ℝ ≤ ⟪b, y⟫_ℝ := by
  have h := hy.quadratic_le hA hpos (hUV hx.mem)
  rw [hx.quadratic_eq, hy.quadratic_eq] at h
  linarith

/-- The value `⟪b, x⟫` at a Galerkin solution is a lower bound for the value at an exact
solution. -/
lemma inner_le_of_eq (hA : A.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hx : IsGalerkinSolution A b U x) (hy : A y = b) : ⟪b, x⟫_ℝ ≤ ⟪b, y⟫_ℝ :=
  hx.inner_le hA hpos le_top (isGalerkinSolution_top hy)

end IsGalerkinSolution

/-- For a positive definite map there is exactly one Galerkin solution in a subspace of finite
dimension. -/
lemma existsUnique_isGalerkinSolution (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ) (b : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] : ∃! x, IsGalerkinSolution A b U x := by
  let T : U →ₗ[ℝ] U := (U.orthogonalProjectionOnto : E →ₗ[ℝ] U) ∘ₗ A ∘ₗ U.subtype
  have hT (u x : U) : ⟪u, T x⟫_ℝ = ⟪(u : E), A x⟫_ℝ := by
    simp [T]
  have hzero {x : E} (h : ⟪x, A x⟫_ℝ = 0) : x = 0 := by
    by_contra hx
    exact (hpos x hx).ne' h
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := hT x x
    rw [hx, inner_zero_right] at h
    exact Subtype.ext (hzero h.symm)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj (U.orthogonalProjectionOnto b)
  refine ⟨x, ⟨x.2, fun u hu => ?_⟩, fun y hy => ?_⟩
  · rw [← hT ⟨u, hu⟩ x, hx]
    simp
  · have hx' (u : E) (hu : u ∈ U) : ⟪u, A x⟫_ℝ = ⟪u, b⟫_ℝ := by
      rw [← hT ⟨u, hu⟩ x, hx]
      simp
    have hmem := U.sub_mem hy.mem x.2
    refine sub_eq_zero.mp (hzero ?_)
    rw [map_sub, inner_sub_right, hy.inner_eq _ hmem, hx' _ hmem, sub_self]
