/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.SkewResponse
/-!

# Reciprocity of transport coefficients in a magnetic field

The Onsager symmetry of transport coefficients on reversal of the magnetic field.

## i. Overview

Transport coefficients follow from the solution of a linear equation `(A + M) x = b`. The map `A`
describes collisions and streaming, and its quadratic form is positive. The magnetic field enters
through a skew map `M`, which changes sign with the field. A vector `b i` represents the
thermodynamic force `i`, and the coefficient `L_ij = ⟪b i, (A + M)⁻¹ (b j)⟫` gives the flux `i` that
is due to the force `j`.

If `A` is symmetric, then reversal of the field transposes the matrix of the coefficients. The
general case uses the reversal `R` of the velocities. It is an orthogonal involution. Collisions are
symmetric and commute with `R`. Streaming is skew and changes sign under `R`. The gyration of the
particles is skew and commutes with `R`. The product `R A` of the reversal and the sum of collisions
and streaming is therefore symmetric. If the forces have a definite parity, `R (b i) = ε_i b i`,
then `L_ij(B) = ε_i ε_j L_ji(-B)`. This is the relation of Onsager and Casimir.

A space of finite dimension is assumed. It represents a truncated expansion in velocity.

## ii. Key results

- `Plasma.transportCoefficient` : The matrix of transport coefficients.
- `Plasma.transportCoefficient_self_pos` : The diagonal coefficients are positive.
- `Plasma.transportCoefficient_comm` : Reversal of the field for a symmetric collision operator.
- `Plasma.transportCoefficient_casimir` : The relation for forces of definite parity.

## iii. Table of contents

- A. The coefficients
- B. Reversal of the magnetic field

## iv. References

* L. Onsager, Reciprocal relations in irreversible processes. [ref: onsager_1931]
* H. B. G. Casimir, On Onsager's principle of microscopic reversibility. [ref: casimir_1945]
* S. R. de Groot and P. Mazur, Non-Equilibrium Thermodynamics. [ref: degroot_mazur_1962]
-/

@[expose] public section

namespace Plasma

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A M R : E →ₗ[ℝ] E}
  {b : ι → E}

/-!

## A. The coefficients

-/

/-- The coefficient that gives the flux `i` due to the force `j`. The collisions and the streaming
are described by `A` and the gyration in the magnetic field by `M`. -/
noncomputable def transportCoefficient (A M : E →ₗ[ℝ] E) (b : ι → E) (i j : ι) : ℝ :=
  ⟪b i, skewResponse A M (b j)⟫_ℝ

variable [FiniteDimensional ℝ E]

/-- The diagonal transport coefficients are positive, at any strength of the magnetic field. -/
lemma transportCoefficient_self_pos (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ) {i : ι} (hi : b i ≠ 0) :
    0 < transportCoefficient A M b i i :=
  inner_skewResponse_pos hA hM hi

/-!

## B. Reversal of the magnetic field

-/

/-- For a symmetric operator `A`, reversal of the magnetic field transposes the matrix of the
transport coefficients. -/
lemma transportCoefficient_comm (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ) (hAs : A.IsSymmetric) (i j : ι) :
    transportCoefficient A M b i j = transportCoefficient A (-M) b j i :=
  inner_skewResponse_comm hA hM hAs _ _

/-- The relation of Onsager and Casimir. The reversal of the velocities `R` is a symmetric
involution, its product with `A` is symmetric, and it commutes with the gyration `M`. For forces
with parities `ε i` the coefficients satisfy `L_ij(B) = ε_i ε_j L_ji(-B)`. -/
theorem transportCoefficient_casimir (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ) (hR : R.IsSymmetric) (hRR : ∀ x, R (R x) = x)
    (hRA : (R ∘ₗ A).IsSymmetric) (hRM : ∀ x, R (M x) = M (R x)) {ε : ι → ℝ}
    (hb : ∀ i, R (b i) = ε i • b i) (i j : ι) :
    transportCoefficient A M b i j = ε i * ε j * transportCoefficient A (-M) b j i := by
  have hM' (x y : E) : ⟪(-M) x, y⟫_ℝ = -⟪x, (-M) y⟫_ℝ := by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hM x y]
  have hx := add_skewResponse_apply hA hM (b j)
  have hy := add_skewResponse_apply hA hM' (b i)
  set x := skewResponse A M (b j) with hxdef
  set y := skewResponse A (-M) (b i) with hydef
  have h1 : ⟪R (b i), x⟫_ℝ = ⟪R y, b j⟫_ℝ := by
    have h2 := hRA y x
    simp only [LinearMap.comp_apply] at h2
    rw [← hx, ← hy, LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add,
      map_neg, inner_add_left,
      inner_add_right, inner_neg_left, hRM, hM, neg_neg, h2, hR y (A x)]
  have hi2 : ε i * ε i * ⟪b i, x⟫_ℝ = ⟪b i, x⟫_ℝ := by
    have h3 := hRR (b i)
    rw [hb, map_smul, hb, smul_smul] at h3
    rw [← real_inner_smul_left, h3]
  have hj : ⟪R y, b j⟫_ℝ = ε j * ⟪b j, y⟫_ℝ := by
    rw [hR y (b j), hb, real_inner_smul_right, real_inner_comm]
  rw [hb, real_inner_smul_left, hj] at h1
  rw [transportCoefficient, transportCoefficient, ← hxdef, ← hydef, ← hi2, mul_assoc, h1]
  ring

end Plasma
