/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.VelocityDistribution.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Basic
public import Physlib.SpaceAndTime.Time.Derivatives
import Alpha.Mathematics.ForMathlib.ParametricIntegral
/-!

# Distribution functions with bounded velocities

Moments of distribution functions that vanish above a speed limit.

## i. Overview

The distribution function is taken to be continuously differentiable, and to vanish at the time `t`
for all speeds above `R t`, where `R` is a continuous function. The speed limit depends on the time
because an electric field can accelerate the particles without bound. All moments with continuous
weights are then finite, and they can be differentiated under the integral.

A Maxwellian does not satisfy this hypothesis. The weaker hypothesis
`KineticTheory.HasDecayingVelocities` includes it, but then the weights may grow only as a power of
the speed.

## ii. Key results

- `KineticTheory.HasBoundedVelocities` : Distribution functions with a speed limit.
- `KineticTheory.HasBoundedVelocities.integrable_mul` : The existence of moments.
- `KineticTheory.HasBoundedVelocities.deriv_time_moment`,
  `KineticTheory.HasBoundedVelocities.deriv_space_moment` : The derivatives of moments.

## iii. Table of contents

- A. The speed limit
- B. Derivatives of moments

## iv. References

* None.
-/

@[expose] public section

namespace KineticTheory

open Time Space MeasureTheory Topology

/-!

## A. The speed limit

-/

/-- The distribution function `f(t, x, v)` is continuously differentiable and vanishes at all speeds
above the limit `R t`, which is a continuous function of the time. -/
structure HasBoundedVelocities (f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (R : Time → ℝ) :
    Prop where
  /-- The distribution function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 ↿f
  /-- The speed limit is a continuous function of time. -/
  continuous_limit : Continuous R
  /-- The distribution function vanishes at speeds above `R t`. -/
  eq_zero : ∀ t x v, R t < ‖v‖ → f t x v = 0

namespace HasBoundedVelocities

variable {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The distribution function is zero at velocities outside the ball that contains its support. -/
private lemma eq_zero_of_notMem (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ Metric.closedBall 0 (R t)) : f t x v = 0 :=
  h.eq_zero t x v (by simpa using hv)

/-- Near the time `t` the distribution function is zero at speeds above `R t + 1`. -/
lemma eventually_eq_zero (h : HasBoundedVelocities f R) (t : Time) :
    ∀ᶠ s in 𝓝 t, ∀ x, ∀ v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R t + 1),
      f s x v = 0 := by
  filter_upwards [h.continuous_limit.continuousAt.eventually_lt_const (lt_add_one (R t))]
    with s hs x v hv
  exact h.eq_zero s x v (hs.trans (by simpa using hv))

/-- The distribution function at fixed time and position is continuously differentiable. -/
lemma contDiff_velocity (h : HasBoundedVelocities f R) (t : Time) (x : Space) :
    ContDiff ℝ 1 (f t x) :=
  h.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The distribution function at fixed time and position has compact support. -/
lemma hasCompactSupport (h : HasBoundedVelocities f R) (t : Time) (x : Space) :
    HasCompactSupport (f t x) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (R t)) fun _ hv => h.eq_zero_of_notMem t x hv

/-- All moments with continuous weights exist. -/
lemma integrable_mul (h : HasBoundedVelocities f R) (hg : Continuous g) (t : Time) (x : Space) :
    Integrable fun v => g v * f t x v :=
  (hg.mul (h.contDiff_velocity t x).continuous).integrable_of_hasCompactSupport
    (h.hasCompactSupport t x).mul_left

/-!

## B. Derivatives of moments

-/

/-- The product of a weight and the distribution function at a fixed position is continuously
differentiable in time and velocity. -/
private lemma contDiff_mul_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (x : Space) :
    ContDiff ℝ 1 fun p : Time × EuclideanSpace ℝ (Fin 3) => g p.2 * f p.1 x p.2 :=
  (hg.comp contDiff_snd).mul
    (h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

/-- The product of a weight and the distribution function at a fixed time is continuously
differentiable in position and velocity. -/
private lemma contDiff_mul_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time) :
    ContDiff ℝ 1 fun p : Space × EuclideanSpace ℝ (Fin 3) => g p.2 * f t p.1 p.2 :=
  (hg.comp contDiff_snd).mul
    (h.contDiff.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))

/-- The weighted time derivative of the distribution function is the derivative of the product with
the weight. -/
private lemma mul_deriv_time (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    g v * ∂ₜ (fun t => f t x v) t = fderiv ℝ (fun t => g v * f t x v) t 1 := by
  have hd : DifferentiableAt ℝ (fun t => f t x v) t :=
    ((h.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := (x, v))))).differentiable
      one_ne_zero) t
  rw [fderiv_const_mul hd, Time.deriv_eq]
  rfl

/-- The weighted derivative of the distribution function in the position is the derivative of the
product with the weight. -/
private lemma mul_deriv_space (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    g v * ∂[j] (fun x => f t x v) x = fderiv ℝ (fun x => g v * f t x v) x (basis j) := by
  have hd : DifferentiableAt ℝ (fun x => f t x v) x :=
    ((h.contDiff.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero) x
  rw [fderiv_const_mul hd, Space.deriv_eq]
  rfl

/-- The moments of the time derivative of the distribution function exist. -/
lemma integrable_mul_deriv_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) : Integrable fun v => g v * ∂ₜ (fun t => f t x v) t := by
  simp only [h.mul_deriv_time]
  exact integrable_fderiv_parameter_apply (h.contDiff_mul_time hg x)
    (isCompact_closedBall 0 (R t + 1))
    ((h.eventually_eq_zero t).mono fun s hs v hv => by simp [hs x v hv]) 1

/-- The moments of the space derivatives of the distribution function exist. -/
lemma integrable_mul_deriv_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) (j : Fin 3) : Integrable fun v => g v * ∂[j] (fun x => f t x v) x := by
  simp only [h.mul_deriv_space]
  exact integrable_fderiv_parameter_apply (h.contDiff_mul_space hg t) (isCompact_closedBall 0 (R t))
    (.of_forall fun x v hv => by simp [h.eq_zero_of_notMem t x hv]) (basis j)

/-- The time derivative of a moment is the moment of the time derivative. -/
lemma deriv_time_moment (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) : ∂ₜ (fun t => ∫ v, g v * f t x v) t = ∫ v, g v * ∂ₜ (fun t => f t x v) t := by
  simp only [h.mul_deriv_time]
  rw [Time.deriv_eq]
  exact fderiv_integral_apply_of_contDiff_of_isCompact (h.contDiff_mul_time hg x)
    (isCompact_closedBall 0 (R t + 1))
    ((h.eventually_eq_zero t).mono fun s hs v hv => by simp [hs x v hv]) 1

/-- The space derivative of a moment is the moment of the space derivative. -/
lemma deriv_space_moment (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) (j : Fin 3) :
    ∂[j] (fun x => ∫ v, g v * f t x v) x = ∫ v, g v * ∂[j] (fun x => f t x v) x := by
  simp only [h.mul_deriv_space]
  rw [Space.deriv_eq]
  exact fderiv_integral_apply_of_contDiff_of_isCompact (h.contDiff_mul_space hg t)
    (isCompact_closedBall 0 (R t))
    (.of_forall fun x v hv => by simp [h.eq_zero_of_notMem t x hv]) (basis j)

/-- A moment is a differentiable function of time. -/
lemma differentiable_moment_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (x : Space) : Differentiable ℝ fun t => ∫ v, g v * f t x v := fun t =>
  (hasFDerivAt_integral_of_contDiff_of_isCompact (h.contDiff_mul_time hg x)
    (isCompact_closedBall 0 (R t + 1))
    ((h.eventually_eq_zero t).mono fun s hs v hv => by simp [hs x v hv])).differentiableAt

/-- A moment is a differentiable function of position. -/
lemma differentiable_moment_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (t : Time) : Differentiable ℝ fun x => ∫ v, g v * f t x v := fun x =>
  (hasFDerivAt_integral_of_contDiff_of_isCompact (h.contDiff_mul_space hg t)
    (isCompact_closedBall 0 (R t))
    (.of_forall fun x v hv => by simp [h.eq_zero_of_notMem t x hv])).differentiableAt

end HasBoundedVelocities

end KineticTheory
