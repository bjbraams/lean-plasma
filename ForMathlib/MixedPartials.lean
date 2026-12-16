/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-!

# Mixed partial derivatives of functions of two real variables

Partial derivatives of functions of two real variables commute.

## i. Overview

For a function `f : ℝ → ℝ → ℝ` with continuous second derivatives this file expresses the partial
derivatives by the Fréchet derivative of the uncurried function and proves that the mixed partial
derivatives do not depend on the order of differentiation.

## ii. Key results

- `hasDerivAt_fst_of_uncurry`, `hasDerivAt_snd_of_uncurry` : The partial derivatives.
- `deriv_deriv_comm_of_contDiff` : The symmetry of the mixed partial derivatives.
- `contDiff_deriv_fst`, `contDiff_deriv_snd` : The regularity of the partial derivatives.

## iii. Table of contents

- A. Partial derivatives and their symmetry

## iv. References

* None.
-/

public section

/-!

## A. Partial derivatives and their symmetry

-/

variable {f : ℝ → ℝ → ℝ}

/-- The partial derivative in the first variable. -/
lemma hasDerivAt_fst_of_uncurry (hf : Differentiable ℝ (Function.uncurry f)) (x y : ℝ) :
    HasDerivAt (fun x => f x y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x :=
  (hf (x, y)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, y)) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- The partial derivative in the second variable. -/
lemma hasDerivAt_snd_of_uncurry (hf : Differentiable ℝ (Function.uncurry f)) (x y : ℝ) :
    HasDerivAt (f x) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y :=
  (hf (x, y)).hasFDerivAt.comp_hasDerivAt (f := fun y => (x, y)) y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- The partial derivative in the first variable has one order of regularity less. -/
lemma contDiff_deriv_fst {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun x y => deriv (fun x => f x y) x) := by
  have h : (Function.uncurry fun x y => deriv (fun x => f x y) x) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (1, 0) :=
    funext fun p => (hasDerivAt_fst_of_uncurry (hf.differentiable (by simp)) p.1 p.2).deriv
  rw [h]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- The partial derivative in the second variable has one order of regularity less. -/
lemma contDiff_deriv_snd {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun x y => deriv (f x) y) := by
  have h : (Function.uncurry fun x y => deriv (f x) y) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (0, 1) :=
    funext fun p => (hasDerivAt_snd_of_uncurry (hf.differentiable (by simp)) p.1 p.2).deriv
  rw [h]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- The mixed partial derivatives of a function with continuous second derivatives are equal. -/
lemma deriv_deriv_comm_of_contDiff (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    deriv (fun x => deriv (f x) y) x = deriv (fun y => deriv (fun x => f x y) x) y := by
  have hd := hf.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ (Function.uncurry f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, y) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 : HasDerivAt (fun x => fderiv ℝ (Function.uncurry f) (x, y))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0)) x :=
    (hd2 (x, y)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, y)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have h2 : HasDerivAt (fun y => fderiv ℝ (Function.uncurry f) (x, y))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1)) y :=
    (hd2 (x, y)).hasFDerivAt.comp_hasDerivAt (f := fun y => (x, y)) y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simp only [fun x y => (hasDerivAt_fst_of_uncurry hd x y).deriv,
    fun x y => (hasDerivAt_snd_of_uncurry hd x y).deriv]
  have h3 := (h1.clm_apply (hasDerivAt_const x ((0, 1) : ℝ × ℝ))).deriv
  have h4 := (h2.clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))).deriv
  simp only [map_zero, add_zero] at h3 h4
  rw [h3, h4]
  exact hsymm _ _
