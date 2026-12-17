/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# Identities for the cross product of vector fields

Components, algebraic identities and product rules for the cross product.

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
- `Space.norm_cross_le` : The norm of a cross product is at most the product of the norms.
- `Space.cross_cross_of_norm_eq_one` : Taking the cross product with a unit vector twice reverses
  the perpendicular part.
- `Space.hasDerivAt_cross` : The product rule for functions of a real variable.
- `Space.time_deriv_cross_const` : The time derivative of a cross product with a constant vector.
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

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 4](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=5),
  which is page 5 of the PDF, equations (2), (4) and (7) to (10), for the vector identities.
  [ref: beresnyak_2023]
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

The identities follow from those of Mathlib for the cross product `⨯₃` on `Fin 3 → ℝ`.

-/

/-- The cross product is additive in its first argument. -/
lemma cross_add_left : (u + v) ⨯ₑ₃ w = u ⨯ₑ₃ w + v ⨯ₑ₃ w := by
  simp [map_add, LinearMap.add_apply]

/-- The cross product of a difference in the first argument. -/
lemma cross_sub_left : (u - v) ⨯ₑ₃ w = u ⨯ₑ₃ w - v ⨯ₑ₃ w := by
  simp [map_sub, LinearMap.sub_apply]

/-- The cross product is additive in its second argument. -/
lemma cross_add_right : u ⨯ₑ₃ (v + w) = u ⨯ₑ₃ v + u ⨯ₑ₃ w := by
  simp [map_add]

/-- The cross product of a difference in the second argument. -/
lemma cross_sub_right : u ⨯ₑ₃ (v - w) = u ⨯ₑ₃ v - u ⨯ₑ₃ w := by
  simp [map_sub]

/-- A scalar factor of the first argument moves out of the cross product. -/
lemma cross_smul_left : (a • v) ⨯ₑ₃ w = a • (v ⨯ₑ₃ w) := by
  simp [map_smul, LinearMap.smul_apply]

/-- A scalar factor of the second argument moves out of the cross product. -/
lemma cross_smul_right : v ⨯ₑ₃ (a • w) = a • (v ⨯ₑ₃ w) := by
  simp [map_smul]

/-- The cross product changes sign when its arguments are interchanged. -/
lemma cross_anticomm : v ⨯ₑ₃ w = -(w ⨯ₑ₃ v) := by
  beta_reduce
  rw [← _root_.cross_anticomm (WithLp.equiv 2 _ v) (WithLp.equiv 2 _ w)]
  simp only [WithLp.equiv_symm_apply, WithLp.toLp_neg, neg_neg]

/-- The cross product of a vector with itself vanishes. -/
lemma cross_self_eq_zero : v ⨯ₑ₃ v = 0 := by
  simp

/-- The expansion of a double cross product. -/
lemma cross_cross_eq : (u ⨯ₑ₃ v) ⨯ₑ₃ w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  simp [cross_cross_eq_smul_sub_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The inner product of two cross products. -/
lemma inner_cross_cross (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪u ⨯ₑ₃ v, w ⨯ₑ₃ x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross_dot_cross, dotProduct_comm]

/-- The cross product is perpendicular to its first argument. -/
lemma inner_cross_left_self : ⟪v ⨯ₑ₃ w, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross]

/-- The cross product is perpendicular to its second argument. -/
lemma inner_cross_right_self : ⟪v ⨯ₑ₃ w, w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross_self]

/-- The norm of a cross product is at most the product of the norms. -/
lemma norm_cross_le (v w : EuclideanSpace ℝ (Fin 3)) : ‖v ⨯ₑ₃ w‖ ≤ ‖v‖ * ‖w‖ := by
  have h := inner_cross_cross v w v w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_self_nonneg ⟪v, w⟫_ℝ]

/-- The cross product with a unit vector `b` has the length of the part of `x` perpendicular to
`b`. -/
lemma norm_cross_of_norm_eq_one {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖x ⨯ₑ₃ b‖ = ‖x - ⟪x, b⟫_ℝ • b‖ := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_cross_cross]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
    real_inner_comm b x]
  ring

/-- Taking the cross product with a unit vector `b` twice reverses the part of `x` perpendicular to
`b`: `(x ⨯ₑ₃ b) ⨯ₑ₃ b = ⟪x, b⟫_ℝ • b - x`. -/
lemma cross_cross_of_norm_eq_one {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : (x ⨯ₑ₃ b) ⨯ₑ₃ b = ⟪x, b⟫_ℝ • b - x := by
  rw [cross_cross_eq, real_inner_self_eq_norm_sq, hb, one_pow, one_smul]

/-- The product rule for the cross product of two functions of a real variable. -/
lemma hasDerivAt_cross {u w : ℝ → EuclideanSpace ℝ (Fin 3)} {u' w' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => u t ⨯ₑ₃ w t) (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') t := by
  have hui (i : Fin 3) : HasDerivAt (fun t => u t i) (u' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu
  have hwi (i : Fin 3) : HasDerivAt (fun t => w t i) (w' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
  refine hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivWithinAt_univ.mp
    (hasFDerivWithinAt_euclidean.mpr fun i => hasFDerivWithinAt_univ.mpr ?_))
  refine HasDerivAt.hasFDerivAt (f := fun t => (u t ⨯ₑ₃ w t) i)
    (f' := (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') i) ?_ |>.congr_fderiv ?_
  · fin_cases i
    · simp only [Fin.zero_eta, cross_apply_zero, PiLp.add_apply]
      exact (((hui 1).fun_mul (hwi 2)).fun_sub ((hui 2).fun_mul (hwi 1))).congr_deriv (by ring)
    · simp only [Fin.mk_one, cross_apply_one, PiLp.add_apply]
      exact (((hui 2).fun_mul (hwi 0)).fun_sub ((hui 0).fun_mul (hwi 2))).congr_deriv (by ring)
    · simp only [Fin.reduceFinMk, cross_apply_two, PiLp.add_apply]
      exact (((hui 0).fun_mul (hwi 1)).fun_sub ((hui 1).fun_mul (hwi 0))).congr_deriv (by ring)
  · ext
    simp

/-- The cross product of two differentiable vector fields is differentiable. -/
lemma differentiable_fun_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : Differentiable ℝ fun x => f x ⨯ₑ₃ g x := by
  refine differentiable_euclidean.mpr fun i => ?_
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two] <;>
  fun_prop

open Time in
/-- The time derivative of the cross product with a constant vector `c` on the right. This is the
companion of `Space.time_deriv_cross_commute`. -/
lemma time_deriv_cross_const {f : Time → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (c : EuclideanSpace ℝ (Fin 3)) (t : Time) :
    ∂ₜ (fun t => f t ⨯ₑ₃ c) t = ∂ₜ f t ⨯ₑ₃ c := by
  have hneg : (fun t => f t ⨯ₑ₃ c) = -fun t => c ⨯ₑ₃ f t := by
    funext t
    exact cross_anticomm _ _
  rw [hneg, Time.deriv_neg, ← time_deriv_cross_commute hf]
  exact (cross_anticomm _ _).symm

/-!

## C. The divergence of a cross product

-/

/-- The partial derivatives of the component `f_j g_k - f_k g_j` of a cross product, by the product
rule. -/
private lemma deriv_mul_sub_mul {f g : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) (i j k : Fin 3) :
    ∂[i] (fun y => f y j * g y k - f y k * g y j) x =
      f x j * ∂[i] (fun y => g y k) x + g x k * ∂[i] (fun y => f y j) x -
      (f x k * ∂[i] (fun y => g y j) x + g x j * ∂[i] (fun y => f y k) x) := by
  have hfi (i : Fin 3) : DifferentiableAt ℝ (fun y => f y i) x := by fun_prop
  have hgi (i : Fin 3) : DifferentiableAt ℝ (fun y => g y i) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_fun_sub ((hfi j).fun_mul (hgi k)) ((hfi k).fun_mul (hgi j)),
    fderiv_fun_mul (hfi j) (hgi k), fderiv_fun_mul (hfi k) (hgi j)]
  simp

/-- The divergence of the cross product of two differentiable vector fields. -/
lemma div_cross (f g : Space → EuclideanSpace ℝ (Fin 3)) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) :
    (∇ ⬝ fun y => f y ⨯ₑ₃ g y) x = ⟪g x, (∇ ⨯ f) x⟫_ℝ - ⟪f x, (∇ ⨯ g) x⟫_ℝ := by
  have key := deriv_mul_sub_mul hf hg x
  simp only [div, curl, Fin.sum_univ_three, inner_eq_three, cross_apply_zero, cross_apply_one,
    cross_apply_two, key]
  simp only [Fin.isValue, zero_add, Fin.reduceAdd]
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
  have key := deriv_mul_sub_mul hf hg x
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, div, curl, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two, key, Fin.isValue, Fin.reduceAdd] <;>
  ring

/-- The component of `v ⨯ (∇ ⨯ A)` in direction `i`. -/
lemma cross_curl_apply (v : EuclideanSpace ℝ (Fin 3)) (f : Space → EuclideanSpace ℝ (Fin 3))
    (x : Space) (i : Fin 3) :
    (v ⨯ₑ₃ (∇ ⨯ f) x) i =
      ∑ j, v j * ∂[i] (fun x => f x j) x - ∑ j, v j * ∂[j] (fun x => f x i) x := by
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two, curl, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring

/-!

## E. Products of scalar and vector fields

-/

variable {a : Space → ℝ} {f : Space → EuclideanSpace ℝ (Fin 3)}

/-- The product rule for the partial derivatives of a scalar field times a component of a vector
field. -/
private lemma deriv_mul_apply (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space)
    (i j : Fin 3) : ∂[i] (fun y => a y * f y j) x =
      a x * ∂[i] (fun y => f y j) x + f x j * ∂[i] a x := by
  have hfj : DifferentiableAt ℝ (fun y => f y j) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul (ha x) hfj]
  simp

/-- The divergence at a point of the product of a scalar field and a vector field that are
differentiable at this point. -/
lemma div_fun_smul_of_differentiableAt {a : Space → ℝ} {f : Space → EuclideanSpace ℝ (Fin 3)}
    {x : Space} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    (∇ ⬝ fun y => a y • f y) x = ⟪∇ a x, f x⟫_ℝ + a x * (∇ ⬝ f) x := by
  have h (i : Fin 3) : ∂[i] (fun y => a y * f y i) x = ∂[i] a x * f x i + a x * ∂[i] (f · i) x := by
    have hi : DifferentiableAt ℝ (fun y => f y i) x := differentiableAt_euclidean.mp hf i
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul ha hi]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [div, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, h, inner_eq_three, grad_apply]
  ring

/-- The divergence of the product of a scalar field and a vector field. -/
lemma div_fun_smul (a : Space → ℝ) (f : Space → EuclideanSpace ℝ (Fin 3))
    (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space) :
    (∇ ⬝ fun y => a y • f y) x = ⟪∇ a x, f x⟫_ℝ + a x * (∇ ⬝ f) x :=
  div_fun_smul_of_differentiableAt (ha x) (hf x)

/-- The curl of the product of a scalar field and a vector field. -/
lemma curl_fun_smul (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space) :
    (∇ ⨯ fun y => a y • f y) x = a x • (∇ ⨯ f) x + ∇ a x ⨯ₑ₃ f x := by
  apply ext_three <;>
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two, grad_apply, curl, deriv_mul_apply ha hf, Fin.isValue, Fin.reduceAdd] <;> ring

end Space
