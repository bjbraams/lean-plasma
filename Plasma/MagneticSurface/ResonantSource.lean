/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# A source without a periodic response on a rational magnetic surface

A periodic solution needs a source without mean value along closed field lines.

## i. Overview

On a toroidal magnetic surface with poloidal angle `θ` and toroidal angle `ζ`, straight field lines
with rotational transform `ι` satisfy `dθ/dζ = ι`. Equilibrium and transport theory lead to the
magnetic differential equation `∂f/∂ζ + ι ∂f/∂θ = g` for a periodic function `f`. Integration
over the surface shows that the mean of `g` must vanish.

On a surface with rational `ι` the field lines are closed and this condition is not sufficient. The
integral of `g` along each closed field line must vanish as well. This module gives a
counterexample for `ι = 1`. The source `sin (θ - ζ)` has zero mean, but it is constant along field
lines, and no differentiable periodic solution exists.

## ii. Key results

- `Plasma.integral_integral_sin_sub_eq_zero` : The source has zero mean.
- `Plasma.not_exists_periodic_response` : There is no periodic solution.

## iii. Table of contents

- A. The mean of the source
- B. The absence of a periodic solution

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

open Real

/-!

## A. The mean of the source

-/

/-- The integral of the source `sin (θ - ζ)` over the magnetic surface vanishes. -/
lemma integral_integral_sin_sub_eq_zero :
    ∫ ζ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, sin (θ - ζ) = 0 := by
  have h (ζ : ℝ) : ∫ θ in (0 : ℝ)..2 * π, sin (θ - ζ) = 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun θ => sin θ), integral_sin, cos_two_pi_sub,
      zero_sub, cos_neg, sub_self]
  simp [h]

/-!

## B. The absence of a periodic solution

-/

/-- The magnetic differential equation `∂f/∂ζ + ∂f/∂θ = sin (θ - ζ)` at rotational transform one has
no differentiable solution that is periodic in both angles. Arguments of `f` are `(θ, ζ)`. -/
lemma not_exists_periodic_response :
    ¬ ∃ f : ℝ × ℝ → ℝ, Differentiable ℝ f ∧
      (∀ θ ζ, f (θ + 2 * π, ζ) = f (θ, ζ)) ∧ (∀ θ ζ, f (θ, ζ + 2 * π) = f (θ, ζ)) ∧
      ∀ θ ζ, fderiv ℝ f (θ, ζ) (0, 1) + fderiv ℝ f (θ, ζ) (1, 0) = sin (θ - ζ) := by
  rintro ⟨f, hf, hθ, hζ, heq⟩
  have hline (ζ : ℝ) : HasDerivAt (fun ζ => f (ζ + π / 2, ζ) - ζ) 0 ζ := by
    have hc : HasDerivAt (fun ζ : ℝ => (ζ + π / 2, ζ)) (1, 1) ζ :=
      ((hasDerivAt_id ζ).add_const _).prodMk (hasDerivAt_id ζ)
    refine (((hf _).hasFDerivAt.comp_hasDerivAt ζ hc).sub (hasDerivAt_id ζ)).congr_deriv ?_
    have hsplit : ((1 : ℝ), (1 : ℝ)) = (0, 1) + (1, 0) := by simp
    rw [hsplit, map_add, heq, add_sub_cancel_left, sin_pi_div_two, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun ζ => (hline ζ).differentiableAt)
    (fun ζ => (hline ζ).deriv) (0 + 2 * π) 0
  have hper : f (0 + 2 * π + π / 2, 0 + 2 * π) = f (0 + π / 2, 0) := by
    rw [hζ, add_right_comm, hθ]
  simp only [hper] at hconst
  linarith [pi_pos]

end Plasma
