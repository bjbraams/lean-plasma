/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Physlib.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# Identities for the cross product of vector fields

## i. Overview

Plasma physics uses the algebra of the cross product on `EuclideanSpace ℝ (Fin 3)` throughout. The
magnetic force is a cross product with the magnetic field, and the flux of electromagnetic energy
is the cross product of the electric and magnetic fields. This module supplies the components and
the algebraic identities of the cross product `⨯ₑ₃` of Physlib, and the divergence of a cross
product of two vector fields. It also gives the curl of a cross product, which appears in the
induction equation, and the product rules for a scalar field times a vector field.

## ii. Key results

- `Space.cross_cross_eq` : The expansion of a double cross product.
- `Space.inner_cross_cross` : The inner product of two cross products.
- `Space.div_cross` : The identity `∇ ⬝ (f ⨯ g) = g ⬝ (∇ ⨯ f) - f ⬝ (∇ ⨯ g)`.
- `Space.curl_cross_apply` : The components of the curl of a cross product.
- `Space.div_fun_smul`, `Space.curl_fun_smul` : The divergence and the curl of a scalar field times
  a vector field.

## iii. Table of contents

- A. Components of the cross product
- B. Algebraic identities
- C. The divergence of a cross product
- D. The curl of a cross product
- E. Products of scalar and vector fields

## iv. References

* None.
-/

@[expose] public section

namespace Space

open Matrix InnerProductSpace

variable (u v w : EuclideanSpace ℝ (Fin 3)) (a : ℝ)

/-!

## A. Components of the cross product

-/

/-- The first component of the cross product. -/
lemma cross_apply_zero : (v ⨯ₑ₃ w) 0 = v 1 * w 2 - v 2 * w 1 := by
  simp [crossProduct]

/-- The second component of the cross product. -/
lemma cross_apply_one : (v ⨯ₑ₃ w) 1 = v 2 * w 0 - v 0 * w 2 := by
  simp [crossProduct]

/-- The third component of the cross product. -/
lemma cross_apply_two : (v ⨯ₑ₃ w) 2 = v 0 * w 1 - v 1 * w 0 := by
  simp [crossProduct]

/-- The inner product in three dimensions in terms of components. -/
lemma inner_eq_three : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Vectors in three dimensions are equal if their three components are equal. -/
lemma ext_three {v w : EuclideanSpace ℝ (Fin 3)} (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-!

## B. Algebraic identities

-/

/-- The cross product is additive in its first argument. -/
lemma cross_add_left : (u + v) ⨯ₑ₃ w = u ⨯ₑ₃ w + v ⨯ₑ₃ w := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply] <;> ring

/-- The cross product of a difference in the first argument. -/
lemma cross_sub_left : (u - v) ⨯ₑ₃ w = u ⨯ₑ₃ w - v ⨯ₑ₃ w := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply] <;> ring

/-- A scalar factor of the first argument moves out of the cross product. -/
lemma cross_smul_left : (a • v) ⨯ₑ₃ w = a • (v ⨯ₑ₃ w) := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply, smul_eq_mul] <;>
  ring

/-- A scalar factor of the second argument moves out of the cross product. -/
lemma cross_smul_right : v ⨯ₑ₃ (a • w) = a • (v ⨯ₑ₃ w) := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply, smul_eq_mul] <;>
  ring

/-- The cross product changes sign when its arguments are interchanged. -/
lemma cross_anticomm : v ⨯ₑ₃ w = -(w ⨯ₑ₃ v) := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply] <;> ring

/-- The cross product of a vector with itself vanishes. -/
lemma cross_self_eq_zero : v ⨯ₑ₃ v = 0 := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.zero_apply] <;> ring

/-- The expansion of a double cross product. -/
lemma cross_cross_eq : (u ⨯ₑ₃ v) ⨯ₑ₃ w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, inner_eq_three] <;> ring

/-- The inner product of two cross products. -/
lemma inner_cross_cross (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪u ⨯ₑ₃ v, w ⨯ₑ₃ x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The cross product is perpendicular to its first argument. -/
lemma inner_cross_left_self : ⟪v ⨯ₑ₃ w, v⟫_ℝ = 0 := by
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The cross product is perpendicular to its second argument. -/
lemma inner_cross_right_self : ⟪v ⨯ₑ₃ w, w⟫_ℝ = 0 := by
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-!

## C. The divergence of a cross product

-/

/-- The divergence of the cross product of two differentiable vector fields. -/
lemma div_cross {f g : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) :
    (∇ ⬝ fun y => f y ⨯ₑ₃ g y) x = ⟪g x, (∇ ⨯ f) x⟫_ℝ - ⟪f x, (∇ ⨯ g) x⟫_ℝ := by
  have hfi (i : Fin 3) : DifferentiableAt ℝ (fun y => f y i) x := by fun_prop
  have hgi (i : Fin 3) : DifferentiableAt ℝ (fun y => g y i) x := by fun_prop
  have key (i j k : Fin 3) : ∂[i] (fun y => f y j * g y k - f y k * g y j) x =
      f x j * ∂[i] (fun y => g y k) x + g x k * ∂[i] (fun y => f y j) x -
      (f x k * ∂[i] (fun y => g y j) x + g x j * ∂[i] (fun y => f y k) x) := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_sub ((hfi j).fun_mul (hgi k)) ((hfi k).fun_mul (hgi j)),
      fderiv_fun_mul (hfi j) (hgi k), fderiv_fun_mul (hfi k) (hgi j)]
    simp
  simp only [div, curl, Fin.sum_univ_three, inner_eq_three, cross_apply_zero, cross_apply_one,
    cross_apply_two, key]
  simp
  ring

/-!

## D. The curl of a cross product

-/

/-- The curl of the cross product of two differentiable vector fields, by components:
`∇ ⨯ (f ⨯ g) = f (∇ ⬝ g) - g (∇ ⬝ f) + (g ⬝ ∇) f - (f ⬝ ∇) g`. -/
lemma curl_cross_apply {f g : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) (i : Fin 3) :
    (∇ ⨯ fun y => f y ⨯ₑ₃ g y) x i =
      f x i * (∇ ⬝ g) x - g x i * (∇ ⬝ f) x + ∑ j, g x j * ∂[j] (fun y => f y i) x -
        ∑ j, f x j * ∂[j] (fun y => g y i) x := by
  have hfi (i : Fin 3) : DifferentiableAt ℝ (fun y => f y i) x := by fun_prop
  have hgi (i : Fin 3) : DifferentiableAt ℝ (fun y => g y i) x := by fun_prop
  have key (i j k : Fin 3) : ∂[i] (fun y => f y j * g y k - f y k * g y j) x =
      f x j * ∂[i] (fun y => g y k) x + g x k * ∂[i] (fun y => f y j) x -
      (f x k * ∂[i] (fun y => g y j) x + g x j * ∂[i] (fun y => f y k) x) := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_sub ((hfi j).fun_mul (hgi k)) ((hfi k).fun_mul (hgi j)),
      fderiv_fun_mul (hfi j) (hgi k), fderiv_fun_mul (hfi k) (hgi j)]
    simp
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, div, curl, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two, key, Fin.isValue, Fin.reduceAdd] <;>
  ring

/-!

## E. Products of scalar and vector fields

-/

variable {a : Space → ℝ} {f : Space → EuclideanSpace ℝ (Fin 3)}

private lemma deriv_mul_apply (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space)
    (i j : Fin 3) : ∂[i] (fun y => a y * f y j) x =
      a x * ∂[i] (fun y => f y j) x + f x j * ∂[i] a x := by
  have hfj : DifferentiableAt ℝ (fun y => f y j) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul (ha x) hfj]
  simp

/-- The divergence of the product of a scalar field and a vector field. -/
lemma div_fun_smul (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space) :
    (∇ ⬝ fun y => a y • f y) x = a x * (∇ ⬝ f) x + ⟪∇ a x, f x⟫_ℝ := by
  simp only [div, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, deriv_mul_apply ha hf,
    inner_eq_three, grad_apply]
  ring

/-- The curl of the product of a scalar field and a vector field. -/
lemma curl_fun_smul (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space) :
    (∇ ⨯ fun y => a y • f y) x = a x • (∇ ⨯ f) x + ∇ a x ⨯ₑ₃ f x := by
  apply ext_three <;>
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two, grad_apply, curl, deriv_mul_apply ha hf, Fin.isValue, Fin.reduceAdd] <;> ring

end Space
