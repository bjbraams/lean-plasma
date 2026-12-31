/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
/-!

# Decorrelation in a sheared flow

A sheared flow shortens the lifetime of density perturbations.

## i. Overview

A density perturbation is carried by the flow `σ x` in the `y` direction and spreads with the
diffusivity `D`,

`∂n/∂t + σ x ∂n/∂y = γ n + D (∂²n/∂x² + ∂²n/∂y²)`.

The term `γ n` stands for an instability with the linear growth rate `γ`.

A plane wave remains a plane wave. Its radial wave number changes in time as `k(t) = k₀ - σ l t`,
where `l` is the wave number in the `y` direction, and its amplitude changes at the rate `γ - D
(k(t)² + l²)`. For `γ = 0` and `k₀ = 0` the amplitude is `exp (-D l² (t + σ² t³ / 3))`. The cubic
term shows that the shear of the flow enhances the decay.

With shear and diffusion the amplitude grows only for a limited time. For `k₀ = 0` the growth has
ended when `σ² t² ≥ γ / (D l²)`. Turbulence is therefore expected to be
suppressed if the rate of shear is larger than the growth rate. That comparison is a closure, which
is not formalized here. It does not follow from the linear equation, which has transient growth for
all `γ > D l²`.

## ii. Key results

- `Plasma.IsShearedFlowPerturbation` : The equation for a perturbation in a sheared flow.
- `Plasma.shearedWave` : The plane wave in a sheared flow.
- `Plasma.isShearedFlowPerturbation_shearedWave` : It solves the equation.
- `Plasma.shearedDecay_zero` : The amplitude for `k₀ = 0`.
- `Plasma.deriv_shearedGrowth_neg_iff` : The time at which the growth ends.

## iii. Table of contents

- A. The plane wave
- B. The end of growth

## iv. References

* H. Biglari, P. H. Diamond and P. W. Terry, Influence of sheared poloidal rotation on edge
  turbulence. [ref: biglari_etal_1990]
-/

@[expose] public section

namespace Plasma

variable {D σ k₀ l γ : ℝ}

/-!

## A. The plane wave

-/

/-- The equation `∂n/∂t + σ x ∂n/∂y = γ n + D (∂²n/∂x² + ∂²n/∂y²)` for a perturbation `n` as a
function of `t`, `x` and `y` in the flow `σ x`, with the growth rate `γ` and the diffusivity `D`. -/
def IsShearedFlowPerturbation (γ D σ : ℝ) (n : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x y, deriv (fun t => n t x y) t + σ * x * deriv (fun y => n t x y) y =
    γ * n t x y + D * (deriv (deriv fun x => n t x y) x + deriv (deriv fun y => n t x y) y)

/-- The radial wave number `k₀ - σ l t` in the flow with the shear `σ`. -/
def shearedWavenumber (σ k₀ l t : ℝ) : ℝ := k₀ - σ * l * t

/-- The time integral of `k(t)² + l²`. -/
noncomputable def shearedDecay (σ k₀ l t : ℝ) : ℝ :=
  (k₀ ^ 2 + l ^ 2) * t - k₀ * σ * l * t ^ 2 + σ ^ 2 * l ^ 2 * t ^ 3 / 3

/-- The logarithm `γ t - D ∫ (k² + l²)` of the amplitude. -/
noncomputable def shearedGrowth (γ D σ k₀ l t : ℝ) : ℝ := γ * t - D * shearedDecay σ k₀ l t

/-- The plane wave `exp (γ t - D ∫ (k² + l²)) cos (k(t) x + l y)`. -/
noncomputable def shearedWave (γ D σ k₀ l t x y : ℝ) : ℝ :=
  Real.exp (shearedGrowth γ D σ k₀ l t) * Real.cos (shearedWavenumber σ k₀ l t * x + l * y)

/-- The rate of change of the time integral is `k(t)² + l²`. -/
lemma hasDerivAt_shearedDecay (σ k₀ l t : ℝ) :
    HasDerivAt (shearedDecay σ k₀ l) (shearedWavenumber σ k₀ l t ^ 2 + l ^ 2) t := by
  have h := (((hasDerivAt_id t).const_mul (k₀ ^ 2 + l ^ 2)).fun_sub
    ((hasDerivAt_pow 2 t).const_mul (k₀ * σ * l))).fun_add
      (((hasDerivAt_pow 3 t).const_mul (σ ^ 2 * l ^ 2)).div_const 3)
  refine h.congr_deriv ?_
  simp only [shearedWavenumber]
  push_cast
  ring

/-- For `k₀ = 0` the decay has the cubic enhancement `σ² t³ / 3`. -/
lemma shearedDecay_zero (σ l t : ℝ) : shearedDecay σ 0 l t = l ^ 2 * (t + σ ^ 2 * t ^ 3 / 3) := by
  rw [shearedDecay]
  ring

/-- The derivative of the wave with respect to `x`. -/
lemma hasDerivAt_shearedWave_x (γ D σ k₀ l t x y : ℝ) :
    HasDerivAt (fun x => shearedWave γ D σ k₀ l t x y)
      (-shearedWavenumber σ k₀ l t * (Real.exp (shearedGrowth γ D σ k₀ l t) *
        Real.sin (shearedWavenumber σ k₀ l t * x + l * y))) x := by
  have h := ((((hasDerivAt_id x).const_mul (shearedWavenumber σ k₀ l t)).add_const
    (l * y)).cos).const_mul (Real.exp (shearedGrowth γ D σ k₀ l t))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- The derivative of the wave with respect to `y`. -/
lemma hasDerivAt_shearedWave_y (γ D σ k₀ l t x y : ℝ) :
    HasDerivAt (fun y => shearedWave γ D σ k₀ l t x y)
      (-l * (Real.exp (shearedGrowth γ D σ k₀ l t) *
        Real.sin (shearedWavenumber σ k₀ l t * x + l * y))) y := by
  have h := ((((hasDerivAt_id y).const_mul l).const_add
    (shearedWavenumber σ k₀ l t * x)).cos).const_mul (Real.exp (shearedGrowth γ D σ k₀ l t))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- The second derivative of the wave with respect to `x`. -/
lemma deriv_deriv_shearedWave_x (γ D σ k₀ l t x y : ℝ) :
    deriv (deriv fun x => shearedWave γ D σ k₀ l t x y) x =
      -shearedWavenumber σ k₀ l t ^ 2 * shearedWave γ D σ k₀ l t x y := by
  rw [funext fun x => (hasDerivAt_shearedWave_x γ D σ k₀ l t x y).deriv]
  have h := (((((hasDerivAt_id x).const_mul (shearedWavenumber σ k₀ l t)).add_const
    (l * y)).sin).const_mul (Real.exp (shearedGrowth γ D σ k₀ l t))).const_mul
      (-shearedWavenumber σ k₀ l t)
  refine h.deriv.trans ?_
  simp only [id, shearedWave]
  ring

/-- The second derivative of the wave with respect to `y`. -/
lemma deriv_deriv_shearedWave_y (γ D σ k₀ l t x y : ℝ) :
    deriv (deriv fun y => shearedWave γ D σ k₀ l t x y) y =
      -l ^ 2 * shearedWave γ D σ k₀ l t x y := by
  rw [funext fun y => (hasDerivAt_shearedWave_y γ D σ k₀ l t x y).deriv]
  have h := (((((hasDerivAt_id y).const_mul l).const_add
    (shearedWavenumber σ k₀ l t * x)).sin).const_mul
      (Real.exp (shearedGrowth γ D σ k₀ l t))).const_mul (-l)
  refine h.deriv.trans ?_
  simp only [id, shearedWave]
  ring

/-- The rate of change of the logarithm of the amplitude is `γ - D (k(t)² + l²)`. -/
lemma hasDerivAt_shearedGrowth (γ D σ k₀ l t : ℝ) : HasDerivAt (shearedGrowth γ D σ k₀ l)
    (γ - D * (shearedWavenumber σ k₀ l t ^ 2 + l ^ 2)) t := by
  have h := ((hasDerivAt_id t).const_mul γ).fun_sub
    ((hasDerivAt_shearedDecay σ k₀ l t).const_mul D)
  exact h.congr_deriv (by ring)

/-- The plane wave solves the equation for a perturbation in the flow `σ x`. -/
lemma isShearedFlowPerturbation_shearedWave (γ D σ k₀ l : ℝ) :
    IsShearedFlowPerturbation γ D σ (shearedWave γ D σ k₀ l) := by
  intro t x y
  have h1 : HasDerivAt (fun t => shearedWavenumber σ k₀ l t * x + l * y) (-(σ * l) * x) t := by
    have h2 := ((((hasDerivAt_id t).const_mul (σ * l)).const_sub k₀).mul_const x).add_const (l * y)
    refine h2.congr_deriv ?_
    ring
  have h := (hasDerivAt_shearedGrowth γ D σ k₀ l t).exp.fun_mul h1.cos
  rw [deriv_deriv_shearedWave_x, deriv_deriv_shearedWave_y,
    (hasDerivAt_shearedWave_y γ D σ k₀ l t x y).deriv]
  refine (congrArg (· + _) h.deriv).trans ?_
  simp only [shearedWave]
  ring

/-!

## B. The end of growth

-/

/-- The amplitude decreases at the time `t` if and only if `γ < D (k(t)² + l²)`. -/
lemma deriv_shearedGrowth_neg_iff (γ D σ k₀ l t : ℝ) : deriv (shearedGrowth γ D σ k₀ l) t < 0 ↔
    γ < D * (shearedWavenumber σ k₀ l t ^ 2 + l ^ 2) := by
  rw [(hasDerivAt_shearedGrowth γ D σ k₀ l t).deriv, sub_neg]

/-- With shear and diffusion the growth of the wave with `k₀ = 0` has ended when
`σ² t² ≥ γ / (D l²)`. -/
lemma deriv_shearedGrowth_neg (hD : 0 < D) (hl : l ≠ 0) {t : ℝ}
    (ht : γ / (D * l ^ 2) ≤ σ ^ 2 * t ^ 2) : deriv (shearedGrowth γ D σ 0 l) t < 0 := by
  have hpos : 0 < D * l ^ 2 := by positivity
  rw [deriv_shearedGrowth_neg_iff]
  rw [div_le_iff₀ hpos] at ht
  rw [shearedWavenumber]
  linarith

end Plasma
