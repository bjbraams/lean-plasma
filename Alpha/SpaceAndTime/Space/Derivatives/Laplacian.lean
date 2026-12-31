/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
/-!

# The sign of the Laplacian at a maximum

The Laplacian of a function on space at a point where the function is largest or smallest.

## i. Overview

At a point where a function on space has its largest value the second derivative in each direction
is not positive, and so the Laplacian is not positive. At a point where the function has its
smallest value the Laplacian is not negative. This is the elementary form of the maximum principle.
It applies for example to the electric potential in Poisson's equation.

## ii. Key results

- `Space.laplacian_nonpos_of_forall_le` : The Laplacian is not positive at a maximum.
- `Space.laplacian_nonneg_of_forall_le` : The Laplacian is not negative at a minimum.

## iii. Table of contents

- A. The second derivative of a function of one variable
- B. The Laplacian at a maximum or a minimum

## iv. References

* None.
-/

@[expose] public section

namespace Space

/-!

## A. The second derivative of a function of one variable

-/

/-- The second derivative of a function of one variable is not positive at a maximum. -/
private lemma deriv_deriv_nonpos_of_isMax {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (hmax : ∀ t, g t ≤ g a) : _root_.deriv (_root_.deriv g) a ≤ 0 := by
  by_contra! h
  have hloc : IsLocalMax g a := Filter.Eventually.of_forall hmax
  have hmin := isLocalMin_of_deriv_deriv_pos h hloc.deriv_eq_zero hg.continuousAt
  have hconst : g =ᶠ[nhds a] fun _ => g a := by
    filter_upwards [hmin] with t ht
    exact le_antisymm (hmax t) ht
  have h2 : _root_.deriv (_root_.deriv g) a = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact h.ne' h2

/-!

## B. The Laplacian at a maximum or a minimum

-/

/-- A derivative in space as a derivative along a line. -/
private lemma deriv_line {f : Space → ℝ} (hf : Differentiable ℝ f) (x : Space) (i : Fin 3) (t : ℝ) :
    _root_.deriv (fun t : ℝ => f (x + t • basis i)) t = ∂[i] f (x + t • basis i) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i : Space) t := by
    simpa using ((hasDerivAt_id t).smul_const (basis i : Space)).const_add x
  rw [Space.deriv_eq]
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- The Laplacian of a function is not positive at a maximum of the function. -/
lemma laplacian_nonpos_of_forall_le {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space}
    (hmax : ∀ y, φ y ≤ φ x) : Δ φ x ≤ 0 := by
  simp only [laplacian, Space.div, Space.grad_apply]
  refine Finset.sum_nonpos fun i _ => ?_
  have hd := hφ.differentiable two_ne_zero
  have hdi : Differentiable ℝ (∂[i] φ) := by
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ φ x (basis i) :=
      (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have h := deriv_deriv_nonpos_of_isMax (g := fun t : ℝ => φ (x + t • basis i))
    (hφ.continuous.comp (by fun_prop)) (a := 0) (fun t => by
      rw [zero_smul, add_zero]
      exact hmax _)
  have h1 : _root_.deriv (fun t : ℝ => φ (x + t • basis i)) =
      fun t : ℝ => ∂[i] φ (x + t • basis i) :=
    funext fun t => deriv_line hd x i t
  rw [h1, deriv_line hdi, zero_smul, add_zero] at h
  exact h

/-- The Laplacian of a function is not negative at a minimum of the function. -/
lemma laplacian_nonneg_of_forall_le {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space}
    (hmin : ∀ y, φ x ≤ φ y) : 0 ≤ Δ φ x := by
  have h := laplacian_nonpos_of_forall_le (φ := fun x => -φ x) hφ.neg (x := x)
    fun y => neg_le_neg (hmin y)
  have hneg : Δ (fun x => -φ x) x = -Δ φ x := by
    have hd (f : Space → ℝ) (i : Fin 3) : ∂[i] (fun x => -f x) = fun x => -∂[i] f x := by
      funext y
      rw [Space.deriv_eq, fderiv_fun_neg, Space.deriv_eq]
      rfl
    simp only [laplacian, Space.div, Space.grad_apply, hd, Finset.sum_neg_distrib]
  rw [hneg] at h
  linarith

end Space
