/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
public import Plasma.VectorCalculus.CrossProduct
import Mathlib.Analysis.Calculus.MeanValue
/-!

# Derivatives of vectors and paths that depend on time

Rules of calculus for the time derivatives of vectors and of paths in space.

## i. Overview

This module adds rules of calculus to the time derivative `∂ₜ` of Physlib. They concern functions
with vanishing derivative, the inner product and the cross product of time-dependent vectors, and
the velocity `∂ₜᵥ` of a path that is displaced by a time-dependent vector.

## ii. Key results

- `Time.eq_of_deriv_eq_zero` : A function of time with vanishing derivative is constant.
- `Time.deriv_inner` : The product rule for the inner product.
- `Time.deriv_cross_const` : The time derivative of a cross product with a constant vector.
- `Time.deriv_comp_path` : The rate of change of a function of position along a path.
- `Time.derivVec_vadd` : The velocity of a displaced path.

## iii. Table of contents

- A. Functions of time
- B. Products of vectors
- C. Paths in space

## iv. References

* None.
-/

@[expose] public section

namespace Time

open InnerProductSpace Matrix Space

/-!

## A. Functions of time

-/

/-- A function of time with vanishing derivative is constant. -/
lemma eq_of_deriv_eq_zero {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    (hf : Differentiable ℝ f) (h : ∀ t, ∂ₜ f t = 0) (t t' : Time) : f t = f t' := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hf (fun t => ?_) t t'
  ext y
  rw [y.eq_one_smul, map_smul, ← Time.deriv_eq, h]
  simp

/-- A function of time given by a function of its real coordinate has the derivative of that
function. -/
lemma deriv_comp_val {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {γ : ℝ → M} {t : Time}
    {v : M} (h : HasDerivAt γ v t.val) : ∂ₜ (fun t => γ t.val) t = v :=
  deriv_comp_toRealCLE_of_hasDerivAt γ t v h

/-- The derivative with respect to a real time coordinate of a differentiable function of time. -/
lemma hasDerivAt_mk {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    (hf : Differentiable ℝ f) (t : ℝ) : HasDerivAt (fun τ : ℝ => f ⟨τ⟩) (∂ₜ f ⟨t⟩) t :=
  hasDerivAt_comp_toRealCLE_symm f t (hf _)

/-!

## B. Products of vectors

-/

/-- The product rule for the inner product of two time-dependent vectors. -/
lemma deriv_inner {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M] {f g : Time → M}
    {t : Time} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∂ₜ (fun t => ⟪f t, g t⟫_ℝ) t = ⟪∂ₜ f t, g t⟫_ℝ + ⟪f t, ∂ₜ g t⟫_ℝ :=
  (fderiv_inner_apply ℝ hf hg 1).trans (add_comm _ _)

/-- The cross product of a differentiable function of time with a constant vector is
differentiable. -/
lemma differentiable_cross_const {f : Time → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (c : EuclideanSpace ℝ (Fin 3)) : Differentiable ℝ fun t => f t ⨯ₑ₃ c := by
  apply Time.differentiable_euclid
  intro i
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Space.cross_apply_zero,
    Space.cross_apply_one, Space.cross_apply_two] <;> fun_prop

/-- The time derivative of the cross product with a constant vector. -/
lemma deriv_cross_const {f : Time → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (c : EuclideanSpace ℝ (Fin 3)) (t : Time) :
    ∂ₜ (fun t => f t ⨯ₑ₃ c) t = ∂ₜ f t ⨯ₑ₃ c := by
  have hneg : (fun t => f t ⨯ₑ₃ c) = -fun t => c ⨯ₑ₃ f t := by
    funext t
    exact Space.cross_anticomm _ _
  rw [hneg, Time.deriv_neg, ← Space.time_deriv_cross_commute hf]
  exact (Space.cross_anticomm _ _).symm

/-!

## C. Paths in space

-/

/-- The rate of change of a function of position along a path. If `v` is the velocity, the function
`f` changes at the rate `⟪∇ f, v⟫`. -/
lemma deriv_comp_path {d : ℕ} {x : Time → Space d} {f : Space d → ℝ} {t : Time}
    (hf : DifferentiableAt ℝ f (x t)) (hx : Differentiable ℝ x) :
    ∂ₜ (fun t => f (x t)) t = ⟪(∇ f) (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [Time.deriv_eq, fderiv_fun_comp t hf (hx t), ContinuousLinearMap.comp_apply,
    ← Time.deriv_eq, Space.fderiv_eq_sum_deriv, Space.grad_inner_eq]
  simp only [smul_eq_mul, derivVec_space hx, deriv_space hx]

/-- The velocity of a trajectory displaced by a time-dependent vector. -/
lemma derivVec_vadd {w : Time → EuclideanSpace ℝ (Fin 3)} {x : Time → Space}
    (hw : Differentiable ℝ w) (hx : Differentiable ℝ x) (t : Time) :
    ∂ₜᵥ (fun t => w t +ᵥ x t) t = ∂ₜ w t + ∂ₜᵥ x t := by
  have hs : Differentiable ℝ fun s => x s -ᵥ x t := (Space.vsub_differentiable _).comp hx
  rw [derivVec_eq_fderiv_vsub _ (x t), derivVec_eq]
  simp only [vadd_vsub_assoc]
  rw [fderiv_fun_add (hw t) (hs t), _root_.add_apply, ← Time.deriv_eq]

end Time
