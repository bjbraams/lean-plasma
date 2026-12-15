/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ForMathlib.MixedPartials
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# Quasilinear diffusion

## i. Overview

Waves of small amplitude with many phases change the distribution `f` of the resonant particles by
diffusion in velocity,

`∂f/∂t = ∂/∂v (𝒟 ∂f/∂v)`,

where the coefficient `𝒟 ≥ 0` depends on the wave spectrum. On an interval of velocities with zero
flux `𝒟 ∂f/∂v` at the ends every convex functional `∫ G(f) dv` decreases,

`d/dt ∫ G(f) dv = -∫ G''(f) 𝒟 (∂f/∂v)² dv ≤ 0`.

For `G(f) = f²` the diffusion reduces the variation of the distribution, which leads to a plateau.

## ii. Key results

- `Plasma.IsQuasilinearDiffusion` : The diffusion equation with zero flux at the ends.
- `Plasma.IsQuasilinearDiffusion.hasDerivAt_integral_comp` : The rate of change of `∫ G(f) dv`.
- `Plasma.IsQuasilinearDiffusion.antitone_integral_comp` : It decreases for convex `G`.

## iii. Table of contents

- A. The diffusion equation
- B. Convex functionals

## iv. References

* A. A. Vedenov, E. P. Velikhov and R. Z. Sagdeev, Quasilinear theory of plasma oscillations.
  [ref: vedenov_etal_1962]
* W. E. Drummond and D. Pines, Nonlinear stability of plasma oscillations.
  [ref: drummond_pines_1962]
-/

@[expose] public section

namespace Plasma

open MeasureTheory

/-!

## A. The diffusion equation

-/

/-- The distribution `f` of time and velocity obeys the diffusion equation with the coefficient `𝒟`
on the interval from `a` to `b`, with zero flux at the ends. -/
structure IsQuasilinearDiffusion (𝒟 f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The distribution has two continuous derivatives. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry f)
  /-- The coefficient has a continuous derivative. -/
  contDiff_coefficient : ContDiff ℝ 1 (Function.uncurry 𝒟)
  /-- The diffusion equation. -/
  equation : ∀ t v, deriv (fun t => f t v) t = deriv (fun v => 𝒟 t v * deriv (f t) v) v
  /-- The flux at the left end is zero. -/
  flux_left : ∀ t, 𝒟 t a * deriv (f t) a = 0
  /-- The flux at the right end is zero. -/
  flux_right : ∀ t, 𝒟 t b * deriv (f t) b = 0

/-!

## B. Convex functionals

-/

namespace IsQuasilinearDiffusion

variable {𝒟 f : ℝ → ℝ → ℝ} {a b : ℝ} {G : ℝ → ℝ}

/-- The rate of change of `∫ G(f) dv` is `-∫ G''(f) 𝒟 (∂f/∂v)² dv`. -/
theorem hasDerivAt_integral_comp (h : IsQuasilinearDiffusion 𝒟 f a b) (hG : ContDiff ℝ 2 G)
    (t : ℝ) : HasDerivAt (fun t => ∫ v in a..b, G (f t v))
      (-∫ v in a..b, deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2)) t := by
  have hf := h.contDiff
  have hfd := hf.differentiable two_ne_zero
  have hline {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) : Continuous (g t) :=
    hg.comp (by fun_prop : Continuous fun v : ℝ => (t, v))
  have hft := contDiff_deriv_fst (n := 1) (by rw [one_add_one_eq_two]; exact hf)
  have hfv := contDiff_deriv_snd (n := 1) (by rw [one_add_one_eq_two]; exact hf)
  have hG' : ContDiff ℝ 1 (deriv G) := ContDiff.deriv' (by rw [one_add_one_eq_two]; exact hG)
  -- Differentiation under the integral.
  have h1 : HasDerivAt (fun t => ∫ v in a..b, G (f t v))
      (∫ v in a..b, deriv G (f t v) * deriv (fun t => f t v) t) t := by
    have hF : ContDiff ℝ 1 (Function.uncurry fun t v => G (f t v)) :=
      (hG.of_le one_le_two).comp (hf.of_le one_le_two)
    have h2 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := a)
      (b := b) (f := fun t v => G (f t v)) (x₀ := t) Filter.univ_mem hF.contDiffOn).hasDerivAt
    refine h2.congr_deriv ?_
    have h3 (v : ℝ) : HasDerivAt (fun t => G (f t v))
        (deriv G (f t v) * deriv (fun t => f t v) t) t :=
      ((hG.differentiable two_ne_zero) _).hasDerivAt.comp t
        (hasDerivAt_fst_of_uncurry hfd t v).differentiableAt.hasDerivAt
    have h4 : Continuous fun v => fderiv ℝ (fun t => G (f t v)) t := by
      have h5 : (fun v => fderiv ℝ (fun t => G (f t v)) t) = fun v =>
          ContinuousLinearMap.toSpanSingleton ℝ (deriv G (f t v) * deriv (fun t => f t v) t) :=
        funext fun v => (h3 v).hasFDerivAt.fderiv
      rw [h5]
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
        ((hG'.continuous.comp (hline hf.continuous)).mul (hline hft.continuous))
    rw [ContinuousLinearMap.intervalIntegral_apply (h4.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun v _ => (h3 v).hasFDerivAt.fderiv ▸ by simp
  refine h1.congr_deriv ?_
  -- Integration by parts.
  have hflux : ContDiff ℝ 1 fun v => 𝒟 t v * deriv (f t) v :=
    (h.contDiff_coefficient.mul hfv).comp (by fun_prop : ContDiff ℝ 1 fun v : ℝ => (t, v))
  have hu (v : ℝ) : HasDerivAt (fun v => deriv G (f t v))
      (deriv (deriv G) (f t v) * deriv (f t) v) v :=
    ((hG'.differentiable one_ne_zero) _).hasDerivAt.comp v
      (hasDerivAt_snd_of_uncurry hfd t v).differentiableAt.hasDerivAt
  have h6 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun v _ => hu v) (fun v _ => ((hflux.differentiable one_ne_zero) v).hasDerivAt)
    ((((hG'.continuous_deriv le_rfl).comp (hline hf.continuous)).mul
      (hline hfv.continuous)).intervalIntegrable _ _)
    ((hflux.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [h.equation t]
  rw [h6, h.flux_left, h.flux_right, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  exact intervalIntegral.integral_congr fun v _ => by ring

/-- For a convex function `G` the integral `∫ G(f) dv` decreases. -/
theorem antitone_integral_comp (h : IsQuasilinearDiffusion 𝒟 f a b) (hab : a ≤ b)
    (h𝒟 : ∀ t v, 0 ≤ 𝒟 t v) (hG : ContDiff ℝ 2 G) (hconv : ConvexOn ℝ Set.univ G) :
    Antitone fun t => ∫ v in a..b, G (f t v) := by
  refine antitone_of_deriv_nonpos
    (fun t => (h.hasDerivAt_integral_comp hG t).differentiableAt) fun t => ?_
  rw [(h.hasDerivAt_integral_comp hG t).deriv, neg_nonpos]
  have hmono : Monotone (deriv G) := by
    have h1 := hconv.monotoneOn_deriv fun x _ => hG.differentiable two_ne_zero x
    exact monotoneOn_univ.mp h1
  exact intervalIntegral.integral_nonneg hab fun v _ =>
    mul_nonneg hmono.deriv_nonneg (mul_nonneg (h𝒟 t v) (sq_nonneg _))

end IsQuasilinearDiffusion

end Plasma
