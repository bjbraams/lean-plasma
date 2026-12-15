/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
/-!

# Decorrelation in a sheared flow

## i. Overview

A density perturbation is carried by the flow `σ x` in the `y` direction and spreads with the
diffusivity `D`,

`∂n/∂t + σ x ∂n/∂y = D (∂²n/∂x² + ∂²n/∂y²)`.

A plane wave remains a plane wave. Its radial wave number changes in time as `k(t) = k₀ - σ l t`,
where `l` is the wave number in the `y` direction, and its amplitude decays at the rate
`D (k(t)² + l²)`. For `k₀ = 0` the amplitude is `exp (-D l² (t + σ² t³ / 3))`. The cubic term shows
that the shear of the flow enhances the decay.

If the perturbation also has the linear growth rate `γ`, its amplitude grows only for a limited
time. The growth has ended when `σ² t² ≥ γ / (D l²)`. Turbulence is therefore expected to be
suppressed if the rate of shear is larger than the growth rate. That comparison is a closure. It
does not follow from the linear equation, which has transient growth for all `γ > D l²`.

## ii. Key results

- `Plasma.shearedWave` : The plane wave in a sheared flow.
- `Plasma.shearedWave_equation` : It solves the equation.
- `Plasma.shearedDecay_zero` : The amplitude for `k₀ = 0`.
- `Plasma.deriv_shearedGrowth_neg_iff` : The time at which the growth ends.
- `Plasma.suppressedGrowthRate` : The growth rate in the closure.

## iii. Table of contents

- A. The plane wave
- B. The end of growth
- C. The closure for the suppression of turbulence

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

/-- The radial wave number `k₀ - σ l t` in the flow with the shear `σ`. -/
def shearedWavenumber (σ k₀ l t : ℝ) : ℝ := k₀ - σ * l * t

/-- The time integral of `k(t)² + l²`. -/
noncomputable def shearedDecay (σ k₀ l t : ℝ) : ℝ :=
  (k₀ ^ 2 + l ^ 2) * t - k₀ * σ * l * t ^ 2 + σ ^ 2 * l ^ 2 * t ^ 3 / 3

/-- The plane wave `exp (-D ∫ (k² + l²)) cos (k(t) x + l y)`. -/
noncomputable def shearedWave (D σ k₀ l t x y : ℝ) : ℝ :=
  Real.exp (-D * shearedDecay σ k₀ l t) * Real.cos (shearedWavenumber σ k₀ l t * x + l * y)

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
lemma hasDerivAt_shearedWave_x (D σ k₀ l t x y : ℝ) :
    HasDerivAt (fun x => shearedWave D σ k₀ l t x y)
      (-shearedWavenumber σ k₀ l t * (Real.exp (-D * shearedDecay σ k₀ l t) *
        Real.sin (shearedWavenumber σ k₀ l t * x + l * y))) x := by
  have h := ((((hasDerivAt_id x).const_mul (shearedWavenumber σ k₀ l t)).add_const
    (l * y)).cos).const_mul (Real.exp (-D * shearedDecay σ k₀ l t))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- The derivative of the wave with respect to `y`. -/
lemma hasDerivAt_shearedWave_y (D σ k₀ l t x y : ℝ) :
    HasDerivAt (fun y => shearedWave D σ k₀ l t x y)
      (-l * (Real.exp (-D * shearedDecay σ k₀ l t) *
        Real.sin (shearedWavenumber σ k₀ l t * x + l * y))) y := by
  have h := ((((hasDerivAt_id y).const_mul l).const_add
    (shearedWavenumber σ k₀ l t * x)).cos).const_mul (Real.exp (-D * shearedDecay σ k₀ l t))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- The second derivative of the wave with respect to `x`. -/
lemma deriv_deriv_shearedWave_x (D σ k₀ l t x y : ℝ) :
    deriv (deriv fun x => shearedWave D σ k₀ l t x y) x =
      -shearedWavenumber σ k₀ l t ^ 2 * shearedWave D σ k₀ l t x y := by
  rw [funext fun x => (hasDerivAt_shearedWave_x D σ k₀ l t x y).deriv]
  have h := (((((hasDerivAt_id x).const_mul (shearedWavenumber σ k₀ l t)).add_const
    (l * y)).sin).const_mul (Real.exp (-D * shearedDecay σ k₀ l t))).const_mul
      (-shearedWavenumber σ k₀ l t)
  refine h.deriv.trans ?_
  simp only [id, shearedWave]
  ring

/-- The second derivative of the wave with respect to `y`. -/
lemma deriv_deriv_shearedWave_y (D σ k₀ l t x y : ℝ) :
    deriv (deriv fun y => shearedWave D σ k₀ l t x y) y = -l ^ 2 * shearedWave D σ k₀ l t x y := by
  rw [funext fun y => (hasDerivAt_shearedWave_y D σ k₀ l t x y).deriv]
  have h := (((((hasDerivAt_id y).const_mul l).const_add
    (shearedWavenumber σ k₀ l t * x)).sin).const_mul
      (Real.exp (-D * shearedDecay σ k₀ l t))).const_mul (-l)
  refine h.deriv.trans ?_
  simp only [id, shearedWave]
  ring

/-- The plane wave solves the equation for a scalar in the flow `σ x` with the diffusivity `D`. -/
theorem shearedWave_equation (D σ k₀ l t x y : ℝ) :
    deriv (fun t => shearedWave D σ k₀ l t x y) t +
        σ * x * deriv (fun y => shearedWave D σ k₀ l t x y) y =
      D * (deriv (deriv fun x => shearedWave D σ k₀ l t x y) x +
        deriv (deriv fun y => shearedWave D σ k₀ l t x y) y) := by
  have h1 : HasDerivAt (fun t => shearedWavenumber σ k₀ l t * x + l * y) (-(σ * l) * x) t := by
    have h2 := ((((hasDerivAt_id t).const_mul (σ * l)).const_sub k₀).mul_const x).add_const (l * y)
    refine h2.congr_deriv ?_
    ring
  have h := ((hasDerivAt_shearedDecay σ k₀ l t).const_mul (-D)).exp.fun_mul h1.cos
  rw [deriv_deriv_shearedWave_x, deriv_deriv_shearedWave_y,
    (hasDerivAt_shearedWave_y D σ k₀ l t x y).deriv]
  refine (congrArg (· + _) h.deriv).trans ?_
  simp only [shearedWave]
  ring

/-!

## B. The end of growth

-/

/-- The logarithm of the amplitude for the growth rate `γ` and `k₀ = 0`. -/
noncomputable def shearedGrowth (γ D σ l t : ℝ) : ℝ := γ * t - D * shearedDecay σ 0 l t

/-- The amplitude decreases at the time `t` if and only if `γ < D l² (1 + σ² t²)`. -/
lemma deriv_shearedGrowth_neg_iff (γ D σ l t : ℝ) :
    deriv (shearedGrowth γ D σ l) t < 0 ↔ γ < D * l ^ 2 * (1 + σ ^ 2 * t ^ 2) := by
  have h := ((hasDerivAt_id t).const_mul γ).fun_sub
    ((hasDerivAt_shearedDecay σ 0 l t).const_mul D)
  have h1 : deriv (shearedGrowth γ D σ l) t = γ - D * l ^ 2 * (1 + σ ^ 2 * t ^ 2) := by
    refine h.deriv.trans ?_
    simp only [shearedWavenumber]
    ring
  rw [h1, sub_neg]

/-- With shear and diffusion the growth has ended when `σ² t² ≥ γ / (D l²)`. -/
lemma deriv_shearedGrowth_neg (hD : 0 < D) (hl : l ≠ 0) {t : ℝ}
    (ht : γ / (D * l ^ 2) ≤ σ ^ 2 * t ^ 2) : deriv (shearedGrowth γ D σ l) t < 0 := by
  have hpos : 0 < D * l ^ 2 := by positivity
  rw [deriv_shearedGrowth_neg_iff]
  rw [div_le_iff₀ hpos] at ht
  linarith

/-!

## C. The closure for the suppression of turbulence

-/

/-- The growth rate `γ - |σ|` in the closure in which the shearing rate is subtracted from the
linear growth rate. The closure assumes that the eddies decorrelate at the rate `|σ|`. -/
def suppressedGrowthRate (γ σ : ℝ) : ℝ := γ - |σ|

/-- In the closure the turbulence is suppressed if and only if the shearing rate is at least the
linear growth rate. -/
lemma suppressedGrowthRate_nonpos_iff (γ σ : ℝ) : suppressedGrowthRate γ σ ≤ 0 ↔ γ ≤ |σ| :=
  sub_nonpos

end Plasma
