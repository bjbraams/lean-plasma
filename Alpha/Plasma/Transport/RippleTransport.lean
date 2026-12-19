/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!

# Transport by particles that are trapped in a ripple

Diffusion by the drift of particles in local wells of the field strength.

## i. Overview

In a field that is not omnigenous the particles trapped in a local well of the field strength have a
mean radial drift. The wells are labelled by an angle `α` on the surface, and the drift is
proportional to `sin α` in the simplest case. The depth of a particle in its well is measured by a
variable `x`, with `x = 0` at the bottom and `x = 1` at the boundary to the passing particles. After
the average over the bounce motion the perturbation `g (α, x)` of the distribution function obeys

`Ω ∂g/∂α + S sin α = (ν / T) ∂/∂x (D ∂g/∂x)`.

Here `T(x)` is the weight of the bounce time, `S(x)` is the product of the mean radial drift, the
relative density gradient and the Maxwellian, `Ω(x)` is the rate of precession in `α`, and `ν D / T`
is the diffusion coefficient of pitch-angle scattering. There is no flux at the bottom of the well,
and `g` vanishes at `x = 1`, because the passing particles are distributed over the surface. The
solution has the form `g = a(x) cos α + b(x) sin α`. The radial flux is the average of
`- S sin α g`.

Without precession the particles drift until collisions scatter them, and the flux is

`Γ₀ = (1 / (2 ν)) ∫ (∫₀ˣ T S)² / D dx`.

It increases as `1 / ν` for small collision frequency. The precession averages the drift over `α`
and limits the radial excursion. The flux then satisfies `Γ ≤ Γ₀` and, if `Ω ≥ Ω₀ > 0`,

`Γ ≤ (1 / (4 Ω₀)) ∫ T S² dx`

for each collision frequency. The `1 / ν` regime thus ends when `ν` is of the order of the rate of
precession. For `ν` much larger than `Ω` the flux is equal to `Γ₀` up to terms of the order
`(Ω / ν)²`.

The results are derived from the equation and hold for each solution. The existence of a solution
with precession is not shown here.

## ii. Key results

- `Plasma.RippleWell` : The coefficients of the averaged equation.
- `Plasma.RippleWell.IsPerturbation` : The averaged kinetic equation.
- `Plasma.RippleWell.two_mul_flux` : The flux as the dissipation by collisions.
- `Plasma.RippleWell.flux_of_no_precession` : The `1 / ν` regime.
- `Plasma.RippleWell.flux_le_of_precession` : The bound due to the precession.
- `Plasma.RippleWell.flux_le`, `Plasma.RippleWell.le_flux` : The range of the `1 / ν` regime.

## iii. Table of contents

- A. The averaged kinetic equation
- B. Integration by parts
- C. The flux and the dissipation
- D. The `1 / ν` regime
- E. The effect of precession

## iv. References

* A. A. Galeev and R. Z. Sagdeev, Transport phenomena in a collisionless plasma in a toroidal
  magnetic system. [ref: galeev_sagdeev_1968]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The averaged kinetic equation

-/

/-- The coefficients of the averaged kinetic equation for particles in a local well of the field
strength. The variable `x` runs from `0` at the bottom of the well to `1` at the boundary to the
passing particles. The weight of the bounce time may have an integrable singularity at the
boundary. -/
structure RippleWell where
  /-- The weight of the bounce time. -/
  bounceWeight : ℝ → ℝ
  /-- The amplitude of the source, the product of the mean radial drift, the relative density
  gradient and the Maxwellian. -/
  source : ℝ → ℝ
  /-- The coefficient of the diffusion in `x` by pitch-angle scattering, without the collision
  frequency. -/
  diffusion : ℝ → ℝ
  /-- The weight is not negative. -/
  bounceWeight_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ bounceWeight x
  /-- The weight is continuous inside the well. -/
  continuousOn_bounceWeight : ContinuousOn bounceWeight (Ioo 0 1)
  /-- The weight is integrable. -/
  integrable_bounceWeight : IntervalIntegrable bounceWeight volume 0 1
  /-- The source is continuous. -/
  continuousOn_source : ContinuousOn source (Icc 0 1)
  /-- The diffusion coefficient is positive inside the well. -/
  diffusion_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < diffusion x
  /-- The diffusion coefficient is continuous inside the well. -/
  continuousOn_diffusion : ContinuousOn diffusion (Ioo 0 1)

namespace RippleWell

variable (w : RippleWell)

/-- The perturbation `g = a(x) cos α + b(x) sin α` of the distribution function at the collision
frequency `ν` and with the rate of precession `Ω(x)`. The functions `p = D a'` and `r = D b'` are
the fluxes in `x`. -/
structure IsPerturbation (ν : ℝ) (Ω a p b r : ℝ → ℝ) : Prop where
  /-- The amplitude of `cos α` is continuous. -/
  continuousOn_cos : ContinuousOn a (Icc 0 1)
  /-- The amplitude of `sin α` is continuous. -/
  continuousOn_sin : ContinuousOn b (Icc 0 1)
  /-- The flux in `x` of the part with `cos α` is continuous. -/
  continuousOn_cosFlux : ContinuousOn p (Icc 0 1)
  /-- The flux in `x` of the part with `sin α` is continuous. -/
  continuousOn_sinFlux : ContinuousOn r (Icc 0 1)
  /-- The definition of the flux `p = D a'`. -/
  deriv_cos : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt a (p x / w.diffusion x) x
  /-- The definition of the flux `r = D b'`. -/
  deriv_sin : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt b (r x / w.diffusion x) x
  /-- The part of the kinetic equation with `cos α`. -/
  kinetic_cos : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt p (w.bounceWeight x * (Ω x * b x) / ν) x
  /-- The part of the kinetic equation with `sin α`. -/
  kinetic_sin : ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivAt r (w.bounceWeight x * (w.source x - Ω x * a x) / ν) x
  /-- There is no flux at the bottom of the well. -/
  cosFlux_zero : p 0 = 0
  /-- There is no flux at the bottom of the well. -/
  sinFlux_zero : r 0 = 0
  /-- The perturbation vanishes at the boundary to the passing particles. -/
  cos_one : a 1 = 0
  /-- The perturbation vanishes at the boundary to the passing particles. -/
  sin_one : b 1 = 0

/-- The radial flux, the average over `α` and the integral over `x` with the weight of the bounce
time of `- S sin α g`. The average of `sin² α` is `1 / 2`. -/
noncomputable def flux (b : ℝ → ℝ) : ℝ :=
  -(1 / 2 * ∫ x in (0 : ℝ)..1, w.bounceWeight x * (w.source x * b x))

/-!

## B. Integration by parts

-/

variable {w}

/-- The product of the weight and a continuous function is integrable. -/
private lemma integrable_weight {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun x => w.bounceWeight x * f x) volume 0 1 :=
  w.integrable_bounceWeight.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])

/-- The product of the weight and two continuous functions is integrable. -/
private lemma integrable_weight₂ {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun x => w.bounceWeight x * (f x * g x)) volume 0 1 :=
  integrable_weight (hf.mul hg)

/-- The product of the weight and three continuous functions is integrable. -/
private lemma integrable_weight₃ {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1)) :
    IntervalIntegrable (fun x => w.bounceWeight x * (f x * g x * h x)) volume 0 1 :=
  integrable_weight ((hf.mul hg).mul hh)

/-- The product of the weight and the square of a continuous function is integrable. -/
private lemma integrable_weight_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun x => w.bounceWeight x * f x ^ 2) volume 0 1 :=
  integrable_weight (hf.pow 2)

/-- The dissipation is integrable. -/
private lemma integrable_sq {P F f : ℝ → ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hF : ContinuousOn F (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hPd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (w.bounceWeight x * F x) x)
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (P x / w.diffusion x) x) :
    IntervalIntegrable (fun x => P x * P x / w.diffusion x) volume 0 1 := by
  have hi : IntervalIntegrable (fun x => w.bounceWeight x * (F x * f x)) volume 0 1 :=
    integrable_weight (hF.mul hf)
  have hc : ContinuousOn (fun x => w.bounceWeight x * (F x * f x)) (Ioo 0 1) :=
    w.continuousOn_bounceWeight.mul ((hF.mul hf).mono Ioo_subset_Icc_self)
  have h := intervalIntegral.integrableOn_deriv_of_nonneg (a := (0 : ℝ)) (b := 1)
    (g := fun x => P x * f x - ∫ t in (0 : ℝ)..x, w.bounceWeight t * (F t * f t))
    (g' := fun x => P x * P x / w.diffusion x) ?_ (fun x hx => ?_) fun x hx => ?_
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h
  · refine (hP.mul hf).sub ?_
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    rwa [uIcc_of_le zero_le_one] at h1
  · have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, w.bounceWeight t * (F t * f t))
        (w.bounceWeight x * (F x * f x)) x := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hi.mono_set ?_) (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le
    refine (((hPd x hx).fun_mul (hfd x hx)).fun_sub h1).congr_deriv ?_
    ring
  · exact div_nonneg (mul_self_nonneg _) (w.diffusion_pos x hx).le

/-- The product of two fluxes is integrable with the weight `1 / D`. -/
private lemma integrable_mul {P Q : ℝ → ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1))
    (hPi : IntervalIntegrable (fun x => P x * P x / w.diffusion x) volume 0 1)
    (hQi : IntervalIntegrable (fun x => Q x * Q x / w.diffusion x) volume 0 1) :
    IntervalIntegrable (fun x => P x * Q x / w.diffusion x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hPi hQi ⊢
  refine (hPi.add hQi).mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
  · exact ((hP.mul hQ).mono Ioo_subset_Icc_self).div w.continuousOn_diffusion
      fun x hx => (w.diffusion_pos x hx).ne'
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun x hx => ?_)
    have hD := w.diffusion_pos x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, Pi.add_apply, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (P x + Q x), sq_nonneg (P x - Q x), sq_nonneg (P x),
      sq_nonneg (Q x)]

/-- Integration by parts. The boundary terms are zero. -/
private lemma integral_parts {P F f Q : ℝ → ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hF : ContinuousOn F (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hPd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (w.bounceWeight x * F x) x)
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Q x / w.diffusion x) x) (hP0 : P 0 = 0)
    (hf1 : f 1 = 0)
    (hPQ : IntervalIntegrable (fun x => P x * Q x / w.diffusion x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, w.bounceWeight x * (F x * f x) =
      -∫ x in (0 : ℝ)..1, P x * Q x / w.diffusion x := by
  have hi : IntervalIntegrable (fun x => w.bounceWeight x * (F x * f x)) volume 0 1 :=
    integrable_weight (hF.mul hf)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => P x * f x)
    (f' := fun x => w.bounceWeight x * (F x * f x) + P x * Q x / w.diffusion x) zero_le_one
    (hP.mul hf) (fun x hx => ((hPd x hx).fun_mul (hfd x hx)).congr_deriv (by ring)) (hi.add hPQ)
  rw [intervalIntegral.integral_add hi hPQ, hP0, hf1, mul_zero, zero_mul, sub_zero] at h
  linarith

/-- A function that vanishes at `x = 1` is bounded by its dissipation. -/
private lemma sq_le_dissipation {f Q : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Q x / w.diffusion x) x) (hf1 : f 1 = 0)
    (hQ : ContinuousOn Q (Icc 0 1))
    (hQi : IntervalIntegrable (fun x => Q x * Q x / w.diffusion x) volume 0 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hD : IntervalIntegrable (fun t => 1 / w.diffusion t) volume x 1) :
    f x ^ 2 ≤ (∫ t in x..1, 1 / w.diffusion t) *
      ∫ t in (0 : ℝ)..1, Q t * Q t / w.diffusion t := by
  have hsub : uIcc x 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx.1.le le_rfl
  have hQx := hQi.mono_set hsub
  have hxI : Ioo x 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo hx.1.le le_rfl
  have hQ1 : IntervalIntegrable (fun t => Q t / w.diffusion t) volume x 1 := by
    have h1 := hD.mul_continuousOn (hQ.mono (by rwa [uIcc_of_le zero_le_one] at hsub))
    exact h1.congr (fun t _ => by ring)
  have hval : ∫ t in x..1, Q t / w.diffusion t = -f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le
      (hf.mono (Icc_subset_Icc hx.1.le le_rfl)) (fun t ht => hfd t (hxI ht)) hQ1, hf1, zero_sub]
  have hquad (s : ℝ) : 0 ≤ (∫ t in x..1, Q t * Q t / w.diffusion t) * (s * s) + (-2 * f x) * s +
      ∫ t in x..1, 1 / w.diffusion t := by
    have h1 : ∫ t in x..1, (s * Q t + 1) ^ 2 / w.diffusion t =
        (∫ t in x..1, Q t * Q t / w.diffusion t) * (s * s) + (-2 * f x) * s +
          ∫ t in x..1, 1 / w.diffusion t := by
      have h2 (t : ℝ) : (s * Q t + 1) ^ 2 / w.diffusion t = s * s * (Q t * Q t / w.diffusion t) +
          2 * s * (Q t / w.diffusion t) + 1 / w.diffusion t := by ring
      simp only [h2]
      rw [intervalIntegral.integral_add ((hQx.const_mul _).add (hQ1.const_mul _)) hD,
        intervalIntegral.integral_add (hQx.const_mul _) (hQ1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hval]
      ring
    rw [← h1, intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
      div_nonneg (sq_nonneg _) (w.diffusion_pos t (hxI ht)).le
  have h1 := discrim_le_zero hquad
  rw [discrim] at h1
  have h2 : ∫ t in x..1, Q t * Q t / w.diffusion t ≤
      ∫ t in (0 : ℝ)..1, Q t * Q t / w.diffusion t := by
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hQi.mono_set (c := 0) (d := x) (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hx.2.le)) hQx
    have h4 : 0 ≤ ∫ t in (0 : ℝ)..x, Q t * Q t / w.diffusion t := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
        div_nonneg (mul_self_nonneg _) (w.diffusion_pos t ⟨ht.1, ht.2.trans hx.2⟩).le
    linarith
  have h5 : 0 ≤ ∫ t in x..1, 1 / w.diffusion t := by
    rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
      div_nonneg zero_le_one (w.diffusion_pos t (hxI ht)).le
  calc f x ^ 2 ≤ (∫ t in x..1, 1 / w.diffusion t) *
        ∫ t in x..1, Q t * Q t / w.diffusion t := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5

/-- A bound of the integral of the square of a function by its dissipation. -/
private lemma integral_sq_le {f Q : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Q x / w.diffusion x) x) (hf1 : f 1 = 0)
    (hQ : ContinuousOn Q (Icc 0 1))
    (hQi : IntervalIntegrable (fun x => Q x * Q x / w.diffusion x) volume 0 1) {τ : ℝ}
    (hD : ∀ x ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun t => 1 / w.diffusion t) volume x 1)
    (hτi : IntervalIntegrable (fun x => w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t)
      volume 0 1)
    (hτ : ∫ x in (0 : ℝ)..1, w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t ≤ τ) :
    ∫ x in (0 : ℝ)..1, w.bounceWeight x * f x ^ 2 ≤
      τ * ∫ x in (0 : ℝ)..1, Q x * Q x / w.diffusion x := by
  set E := ∫ x in (0 : ℝ)..1, Q x * Q x / w.diffusion x with hE
  have hE0 : 0 ≤ E := by
    rw [hE, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
      div_nonneg (mul_self_nonneg _) (w.diffusion_pos t ht).le
  calc ∫ x in (0 : ℝ)..1, w.bounceWeight x * f x ^ 2
      ≤ ∫ x in (0 : ℝ)..1, (w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t) * E := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (integrable_weight (hf.pow 2)) (hτi.mul_const E) fun x hx => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sq_le_dissipation hf hfd hf1 hQ hQi hx (hD x hx))
          (w.bounceWeight_nonneg x hx)
    _ ≤ τ * E := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right hτ hE0

/-!

## C. The flux and the dissipation

-/

variable {ν : ℝ} {Ω a p b r a₀ p₀ b₀ r₀ : ℝ → ℝ}

/-- The dissipation of a flux in `x`. -/
private lemma dissipation_nonneg (P : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..1, P x * P x / w.diffusion x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    div_nonneg (mul_self_nonneg _) (w.diffusion_pos t ht).le

/-- The dissipation of the part with `cos α` is integrable. -/
lemma IsPerturbation.integrable_cosFlux (h : w.IsPerturbation ν Ω a p b r)
    (hΩ : ContinuousOn Ω (Icc 0 1)) :
    IntervalIntegrable (fun x => p x * p x / w.diffusion x) volume 0 1 :=
  integrable_sq (F := fun x => Ω x * b x / ν) h.continuousOn_cosFlux
    ((hΩ.mul h.continuousOn_sin).div_const ν) h.continuousOn_cos
    (fun x hx => (h.kinetic_cos x hx).congr_deriv (by ring)) h.deriv_cos

/-- The dissipation of the part with `sin α` is integrable. -/
lemma IsPerturbation.integrable_sinFlux (h : w.IsPerturbation ν Ω a p b r)
    (hΩ : ContinuousOn Ω (Icc 0 1)) :
    IntervalIntegrable (fun x => r x * r x / w.diffusion x) volume 0 1 :=
  integrable_sq (F := fun x => (w.source x - Ω x * a x) / ν) h.continuousOn_sinFlux
    ((w.continuousOn_source.sub (hΩ.mul h.continuousOn_cos)).div_const ν) h.continuousOn_sin
    (fun x hx => (h.kinetic_sin x hx).congr_deriv (by ring)) h.deriv_sin

/-- The exchange between the two parts by the precession. -/
private lemma integral_cos (h : w.IsPerturbation ν Ω a p b r) (hν : ν ≠ 0)
    (hΩ : ContinuousOn Ω (Icc 0 1)) {f Q : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Q x / w.diffusion x) x) (hf1 : f 1 = 0)
    (hQ : ContinuousOn Q (Icc 0 1))
    (hQi : IntervalIntegrable (fun x => Q x * Q x / w.diffusion x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * b x * f x) =
      -(ν * ∫ x in (0 : ℝ)..1, p x * Q x / w.diffusion x) := by
  have h1 := integral_parts (F := fun x => Ω x * b x / ν) h.continuousOn_cosFlux
    ((hΩ.mul h.continuousOn_sin).div_const ν) hf
    (fun x hx => (h.kinetic_cos x hx).congr_deriv (by ring)) hfd h.cosFlux_zero hf1
    (integrable_mul h.continuousOn_cosFlux hQ (h.integrable_cosFlux hΩ) hQi)
  rw [← mul_neg, ← h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  field_simp

/-- The work of the source. -/
private lemma integral_sin (h : w.IsPerturbation ν Ω a p b r) (hν : ν ≠ 0)
    (hΩ : ContinuousOn Ω (Icc 0 1)) {f Q : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Q x / w.diffusion x) x) (hf1 : f 1 = 0)
    (hQ : ContinuousOn Q (Icc 0 1))
    (hQi : IntervalIntegrable (fun x => Q x * Q x / w.diffusion x) volume 0 1) :
    (∫ x in (0 : ℝ)..1, w.bounceWeight x * (w.source x * f x)) -
        ∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * a x * f x) =
      -(ν * ∫ x in (0 : ℝ)..1, r x * Q x / w.diffusion x) := by
  have h1 := integral_parts (F := fun x => (w.source x - Ω x * a x) / ν) h.continuousOn_sinFlux
    ((w.continuousOn_source.sub (hΩ.mul h.continuousOn_cos)).div_const ν) hf
    (fun x hx => (h.kinetic_sin x hx).congr_deriv (by ring)) hfd h.sinFlux_zero hf1
    (integrable_mul h.continuousOn_sinFlux hQ (h.integrable_sinFlux hΩ) hQi)
  rw [← mul_neg, ← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (integrable_weight₂ w.continuousOn_source hf)
    (integrable_weight₃ hΩ h.continuousOn_cos hf)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  field_simp

/-- The radial flux is equal to the dissipation by collisions. The precession does not appear in
this relation. -/
lemma two_mul_flux (h : w.IsPerturbation ν Ω a p b r) (hν : ν ≠ 0)
    (hΩ : ContinuousOn Ω (Icc 0 1)) :
    2 * w.flux b = ν * ((∫ x in (0 : ℝ)..1, p x * p x / w.diffusion x) +
      ∫ x in (0 : ℝ)..1, r x * r x / w.diffusion x) := by
  have h1 := integral_cos h hν hΩ h.continuousOn_cos h.deriv_cos h.cos_one
    h.continuousOn_cosFlux (h.integrable_cosFlux hΩ)
  have h2 := integral_sin h hν hΩ h.continuousOn_sin h.deriv_sin h.sin_one
    h.continuousOn_sinFlux (h.integrable_sinFlux hΩ)
  have h3 : ∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * a x * b x) =
      ∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * b x * a x) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [flux]
  linarith

/-- The radial flux is directed down the gradient. -/
lemma flux_nonneg (h : w.IsPerturbation ν Ω a p b r) (hν : 0 < ν)
    (hΩ : ContinuousOn Ω (Icc 0 1)) : 0 ≤ w.flux b := by
  have h1 := two_mul_flux h hν.ne' hΩ
  have h2 := mul_nonneg hν.le (add_nonneg (dissipation_nonneg (w := w) p)
    (dissipation_nonneg (w := w) r))
  linarith

/-!

## D. The `1 / ν` regime

-/

/-- **The `1 / ν` regime.** Without precession the radial flux is
`(1 / (2 ν)) ∫ (∫₀ˣ T S)² / D dx`. -/
lemma flux_of_no_precession (h : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀) (hν : ν ≠ 0) :
    w.flux b₀ = 1 / (2 * ν) * ∫ x in (0 : ℝ)..1,
      (∫ t in (0 : ℝ)..x, w.bounceWeight t * w.source t) ^ 2 / w.diffusion x := by
  have h0 : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  have h1 := integral_sin h hν h0 h.continuousOn_sin h.deriv_sin h.sin_one
    h.continuousOn_sinFlux (h.integrable_sinFlux h0)
  have hi : IntervalIntegrable (fun t => w.bounceWeight t * w.source t) volume 0 1 :=
    integrable_weight w.continuousOn_source
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ν * r₀ x = ∫ t in (0 : ℝ)..x, w.bounceWeight t * w.source t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => ν * r₀ x) hx.1
      ((h.continuousOn_sinFlux.mono (Icc_subset_Icc le_rfl hx.2)).const_mul ν)
      (fun t (ht : t ∈ Ioo 0 x) =>
        ((h.kinetic_sin t ⟨ht.1, ht.2.trans_le hx.2⟩).const_mul ν).congr_deriv (by
          simp only [Pi.zero_apply, zero_mul, sub_zero]
          field_simp))
      (hi.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hx.2)), h.sinFlux_zero, mul_zero, sub_zero]
  have h2 : ∫ x in (0 : ℝ)..1, (∫ t in (0 : ℝ)..x, w.bounceWeight t * w.source t) ^ 2 /
      w.diffusion x = ν ^ 2 * ∫ x in (0 : ℝ)..1, r₀ x * r₀ x / w.diffusion x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [← hr x hx]
    ring
  simp only [Pi.zero_apply, zero_mul, mul_zero, intervalIntegral.integral_zero, sub_zero] at h1
  rw [h2, flux, h1]
  field_simp

/-!

## E. The effect of precession

-/

/-- The precession does not increase the flux. -/
lemma flux_le (h : w.IsPerturbation ν Ω a p b r) (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀)
    (hν : 0 < ν) (hΩ : ContinuousOn Ω (Icc 0 1)) : w.flux b ≤ w.flux b₀ := by
  have h0 : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  have hri := h.integrable_sinFlux hΩ
  have hr₀i := h₀.integrable_sinFlux h0
  have h1 := two_mul_flux h hν.ne' hΩ
  have h2 := integral_sin h₀ hν.ne' h0 h.continuousOn_sin h.deriv_sin h.sin_one
    h.continuousOn_sinFlux hri
  have h3 := integral_sin h₀ hν.ne' h0 h₀.continuousOn_sin h₀.deriv_sin h₀.sin_one
    h₀.continuousOn_sinFlux hr₀i
  simp only [Pi.zero_apply, zero_mul, mul_zero, intervalIntegral.integral_zero, sub_zero] at h2 h3
  have h4 : 0 ≤ ∫ x in (0 : ℝ)..1, (r₀ x - r x) * (r₀ x - r x) / w.diffusion x :=
    dissipation_nonneg _
  have hmix := integrable_mul h₀.continuousOn_sinFlux h.continuousOn_sinFlux hr₀i hri
  have h5 : ∫ x in (0 : ℝ)..1, (r₀ x - r x) * (r₀ x - r x) / w.diffusion x =
      (∫ x in (0 : ℝ)..1, r₀ x * r₀ x / w.diffusion x) -
        2 * (∫ x in (0 : ℝ)..1, r₀ x * r x / w.diffusion x) +
          ∫ x in (0 : ℝ)..1, r x * r x / w.diffusion x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hr₀i
      (hmix.const_mul 2), ← intervalIntegral.integral_add (hr₀i.sub (hmix.const_mul 2)) hri]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h6 := mul_nonneg hν.le (dissipation_nonneg (w := w) p)
  have h7 := mul_nonneg hν.le h4
  rw [h5] at h7
  simp only [flux] at h1 ⊢
  linarith

/-- **The limit set by the precession.** If the rate of precession is at least `Ω₀` then the flux is
at most `(1 / (4 Ω₀)) ∫ T S² dx`, for each collision frequency. -/
lemma flux_le_of_precession (h : w.IsPerturbation ν Ω a p b r) (hν : 0 < ν)
    (hΩ : ContinuousOn Ω (Icc 0 1)) {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀) (hle : ∀ x ∈ Ioo (0 : ℝ) 1, Ω₀ ≤ Ω x) :
    w.flux b ≤ 1 / (4 * Ω₀) * ∫ x in (0 : ℝ)..1, w.bounceWeight x * w.source x ^ 2 := by
  have ha := h.continuousOn_cos
  have hb := h.continuousOn_sin
  have hS := w.continuousOn_source
  have h1 := integral_cos h hν.ne' hΩ hb h.deriv_sin h.sin_one h.continuousOn_sinFlux
    (h.integrable_sinFlux hΩ)
  have h2 := integral_sin h hν.ne' hΩ ha h.deriv_cos h.cos_one h.continuousOn_cosFlux
    (h.integrable_cosFlux hΩ)
  have h3 : ∫ x in (0 : ℝ)..1, p x * r x / w.diffusion x =
      ∫ x in (0 : ℝ)..1, r x * p x / w.diffusion x :=
    intervalIntegral.integral_congr fun x _ => by ring
  have i1 := integrable_weight₃ (w := w) hΩ hb hb
  have i2 := integrable_weight₃ (w := w) hΩ ha ha
  have i3 := integrable_weight₂ (w := w) hS ha
  have i4 := integrable_weight₂ (w := w) hS hb
  have i5 := integrable_weight_sq (w := w) hS
  have h4 : ∫ x in (0 : ℝ)..1, -(w.bounceWeight x * (w.source x * b x)) ≤
      ∫ x in (0 : ℝ)..1, (w.bounceWeight x * (Ω x * b x * b x) +
        w.bounceWeight x * (Ω x * a x * a x) - w.bounceWeight x * (w.source x * a x) +
          1 / (2 * Ω₀) * (w.bounceWeight x * w.source x ^ 2)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i4.neg
      (((i1.add i2).sub i3).add (i5.const_mul _)) fun x hx => ?_
    have hT := w.bounceWeight_nonneg x hx
    have h5 : 0 ≤ Ω₀ * (a x ^ 2 + b x ^ 2) - w.source x * a x + w.source x * b x +
        1 / (2 * Ω₀) * w.source x ^ 2 := by
      have h6 : Ω₀ * (a x ^ 2 + b x ^ 2) - w.source x * a x + w.source x * b x +
          1 / (2 * Ω₀) * w.source x ^ 2 = Ω₀ * ((a x - w.source x / (2 * Ω₀)) ^ 2 +
            (b x + w.source x / (2 * Ω₀)) ^ 2) := by
        field_simp
        ring
      rw [h6]
      positivity
    have h7 : Ω₀ * (a x ^ 2 + b x ^ 2) ≤ Ω x * (a x ^ 2 + b x ^ 2) :=
      mul_le_mul_of_nonneg_right (hle x hx) (by positivity)
    have h8 := mul_nonneg hT (by linarith : 0 ≤ Ω x * (a x ^ 2 + b x ^ 2) - w.source x * a x +
      w.source x * b x + 1 / (2 * Ω₀) * w.source x ^ 2)
    linarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add ((i1.add i2).sub i3)
    (i5.const_mul _), intervalIntegral.integral_sub (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at h4
  rw [flux, show 1 / (4 * Ω₀) = 1 / 2 * (1 / (2 * Ω₀)) by ring, mul_assoc]
  rw [h3] at h1
  linarith

/-- The flux is smaller than the value of the `1 / ν` regime if
`ν ∫ T S² < 2 Ω₀ ∫ (∫₀ˣ T S)² / D`. The regime ends when the collision frequency is of the order of
the rate of precession. -/
lemma flux_lt_of_precession (h : w.IsPerturbation ν Ω a p b r)
    (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀) (hν : 0 < ν) (hΩ : ContinuousOn Ω (Icc 0 1)) {Ω₀ : ℝ}
    (hΩ₀ : 0 < Ω₀) (hle : ∀ x ∈ Ioo (0 : ℝ) 1, Ω₀ ≤ Ω x)
    (hsmall : ν * ∫ x in (0 : ℝ)..1, w.bounceWeight x * w.source x ^ 2 <
      2 * Ω₀ * ∫ x in (0 : ℝ)..1,
        (∫ t in (0 : ℝ)..x, w.bounceWeight t * w.source t) ^ 2 / w.diffusion x) :
    w.flux b < w.flux b₀ := by
  refine (flux_le_of_precession h hν hΩ hΩ₀ hle).trans_lt ?_
  rw [flux_of_no_precession h₀ hν.ne', one_div_mul_eq_div, one_div_mul_eq_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Young's inequality for the product of two amplitudes `f` and `g` with a rate of precession of
at most `Ω₁`. If the weighted integrals of `f²` and `g²` are at most `τ E` and `τ F`, and the
precession couples `f` to `g` with the dissipation `ν E`, then `E ≤ (Ω₁ τ / ν)² F`. -/
private lemma dissipation_le_of_coupling {f g : ℝ → ℝ} {Ω₁ τ E F : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hle : ∀ x ∈ Ioo (0 : ℝ) 1, |Ω x| ≤ Ω₁)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hE : ∫ x in (0 : ℝ)..1, w.bounceWeight x * f x ^ 2 ≤ τ * E)
    (hF : ∫ x in (0 : ℝ)..1, w.bounceWeight x * g x ^ 2 ≤ τ * F)
    (hEF : ν * E = |∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * g x * f x)|) :
    E ≤ (Ω₁ * τ / ν) ^ 2 * F := by
  have i1 := integrable_weight_sq (w := w) hf
  have i2 := integrable_weight_sq (w := w) hg
  have h1 : |∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * g x * f x)| ≤
      ∫ x in (0 : ℝ)..1, (ν / (2 * τ) * (w.bounceWeight x * f x ^ 2) +
        Ω₁ ^ 2 * τ / (2 * ν) * (w.bounceWeight x * g x ^ 2)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (integrable_weight ((hΩ.mul hg).mul hf)).abs ((i1.const_mul _).add (i2.const_mul _))
      fun x hx => ?_
    have hT := w.bounceWeight_nonneg x hx
    rw [abs_mul, abs_of_nonneg hT, abs_mul, abs_mul]
    have h2 : |Ω x| * |g x| * |f x| ≤ Ω₁ * |g x| * |f x| := by
      have := hle x hx
      gcongr
    have h3 : Ω₁ * |g x| * |f x| ≤ ν / (2 * τ) * f x ^ 2 + Ω₁ ^ 2 * τ / (2 * ν) * g x ^ 2 := by
      have h4 : ν / (2 * τ) * f x ^ 2 + Ω₁ ^ 2 * τ / (2 * ν) * g x ^ 2 - Ω₁ * |g x| * |f x| =
          (ν * |f x| - Ω₁ * τ * |g x|) ^ 2 / (2 * τ * ν) := by
        rw [← sq_abs (f x), ← sq_abs (g x)]
        field_simp
        ring
      have h5 : 0 ≤ (ν * |f x| - Ω₁ * τ * |g x|) ^ 2 / (2 * τ * ν) := by positivity
      linarith
    have h6 := mul_le_mul_of_nonneg_left (h2.trans h3) hT
    linarith
  rw [← hEF, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ ν / (2 * τ))
  have h3 := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ Ω₁ ^ 2 * τ / (2 * ν))
  have h4 : ν / (2 * τ) * (τ * E) = ν / 2 * E := by field_simp
  have h5 : ν / 2 * E ≤ Ω₁ ^ 2 * τ / (2 * ν) * (τ * F) := by linarith
  have h6 : Ω₁ ^ 2 * τ / (2 * ν) * (τ * F) = ν / 2 * ((Ω₁ * τ / ν) ^ 2 * F) := by field_simp
  rw [h6] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- The dissipation of the difference of two sine amplitudes. -/
private lemma dissipation_sub (h : w.IsPerturbation ν Ω a p b r)
    (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀) (hΩ : ContinuousOn Ω (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x =
      (∫ x in (0 : ℝ)..1, r₀ x * r₀ x / w.diffusion x) -
        2 * (∫ x in (0 : ℝ)..1, r₀ x * r x / w.diffusion x) +
          ∫ x in (0 : ℝ)..1, r x * r x / w.diffusion x := by
  have hri := h.integrable_sinFlux hΩ
  have hr₀i := h₀.integrable_sinFlux continuousOn_const
  have hmix := integrable_mul h₀.continuousOn_sinFlux h.continuousOn_sinFlux hr₀i hri
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hr₀i
    (hmix.const_mul 2), ← intervalIntegral.integral_add (hr₀i.sub (hmix.const_mul 2)) hri]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The precession reduces the flux by half the dissipation of the cosine amplitude and of the
change of the sine amplitude. -/
private lemma two_mul_flux_no_precession (h : w.IsPerturbation ν Ω a p b r)
    (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀) (hν : ν ≠ 0) (hΩ : ContinuousOn Ω (Icc 0 1)) :
    2 * w.flux b₀ = 2 * w.flux b + ν * ((∫ x in (0 : ℝ)..1, p x * p x / w.diffusion x) +
      ∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x) := by
  have h0 : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  have f1 := two_mul_flux h hν hΩ
  have f2 := integral_sin h₀ hν h0 h.continuousOn_sin h.deriv_sin h.sin_one h.continuousOn_sinFlux
    (h.integrable_sinFlux hΩ)
  have f3 := integral_sin h₀ hν h0 h₀.continuousOn_sin h₀.deriv_sin h₀.sin_one
    h₀.continuousOn_sinFlux (h₀.integrable_sinFlux h0)
  simp only [Pi.zero_apply, zero_mul, mul_zero, intervalIntegral.integral_zero, sub_zero] at f2 f3
  rw [dissipation_sub h h₀ hΩ]
  simp only [flux] at f1 ⊢
  linarith

/-- The dissipation of the change of the sine amplitude by the precession is at most
`(Ω₁ τ / ν)²` times the dissipation of the cosine amplitude. -/
private lemma dissipation_sub_le (h : w.IsPerturbation ν Ω a p b r)
    (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀) (hν : 0 < ν) (hΩ : ContinuousOn Ω (Icc 0 1))
    {Ω₁ τ : ℝ} (hle : ∀ x ∈ Ioo (0 : ℝ) 1, |Ω x| ≤ Ω₁)
    (hD : ∀ x ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun t => 1 / w.diffusion t) volume x 1)
    (hτi : IntervalIntegrable (fun x => w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t)
      volume 0 1) (hτ0 : 0 < τ)
    (hτ : ∫ x in (0 : ℝ)..1, w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t ≤ τ) :
    ∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x ≤
      (Ω₁ * τ / ν) ^ 2 * ∫ x in (0 : ℝ)..1, p x * p x / w.diffusion x := by
  have ha := h.continuousOn_cos
  -- the difference of the two perturbations
  have hdc : ContinuousOn (fun x => b x - b₀ x) (Icc 0 1) :=
    h.continuousOn_sin.sub h₀.continuousOn_sin
  have hdd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => b x - b₀ x) ((r x - r₀ x) / w.diffusion x) x :=
    ((h.deriv_sin x hx).fun_sub (h₀.deriv_sin x hx)).congr_deriv (by ring)
  have hd1 : b 1 - b₀ 1 = 0 := by rw [h.sin_one, h₀.sin_one, sub_zero]
  have hqc : ContinuousOn (fun x => r x - r₀ x) (Icc 0 1) :=
    h.continuousOn_sinFlux.sub h₀.continuousOn_sinFlux
  have hqd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun x => r x - r₀ x)
      (w.bounceWeight x * (-(Ω x * a x) / ν)) x :=
    ((h.kinetic_sin x hx).fun_sub (h₀.kinetic_sin x hx)).congr_deriv (by
      simp only [Pi.zero_apply]
      ring)
  have hFc : ContinuousOn (fun x => -(Ω x * a x) / ν) (Icc 0 1) := (hΩ.mul ha).neg.div_const ν
  have hqi := integrable_sq (w := w) hqc hFc hdc hqd hdd
  -- the bounds by the dissipation
  have ba := integral_sq_le ha h.deriv_cos h.cos_one h.continuousOn_cosFlux
    (h.integrable_cosFlux hΩ) hD hτi hτ
  have bd := integral_sq_le hdc hdd hd1 hqc hqi hD hτi hτ
  -- the coupling of the two amplitudes by the precession
  have e2 := integral_parts hqc hFc hdc hqd hdd (by rw [h.sinFlux_zero, h₀.sinFlux_zero, sub_zero])
    hd1 hqi
  refine dissipation_le_of_coupling hν hτ0 hΩ hle hdc ha bd ba ?_
  have e3 : ∫ x in (0 : ℝ)..1, w.bounceWeight x * (Ω x * a x * (b x - b₀ x)) =
      ν * ∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x := by
    rw [← neg_neg (∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x), ← e2,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    field_simp
  rw [e3, abs_of_nonneg (mul_nonneg hν.le (dissipation_nonneg (w := w) _))]

/-- **The range of the `1 / ν` regime.** Let `τ` be a bound for the integral of the weight of the
bounce time and `∫ₓ¹ dt / D`, so that `τ / ν` is a bound for the time of the loss from the well by
scattering, and let `Ω₁` be a bound for the rate of precession. With `ε = Ω₁ τ / ν` the flux of the
`1 / ν` regime exceeds the flux by at most the factor `1 + ε² + ε⁴`. -/
lemma le_flux (h : w.IsPerturbation ν Ω a p b r) (h₀ : w.IsPerturbation ν 0 a₀ p₀ b₀ r₀)
    (hν : 0 < ν) (hΩ : ContinuousOn Ω (Icc 0 1)) {Ω₁ τ : ℝ}
    (hle : ∀ x ∈ Ioo (0 : ℝ) 1, |Ω x| ≤ Ω₁)
    (hD : ∀ x ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun t => 1 / w.diffusion t) volume x 1)
    (hτi : IntervalIntegrable (fun x => w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t)
      volume 0 1) (hτ0 : 0 < τ)
    (hτ : ∫ x in (0 : ℝ)..1, w.bounceWeight x * ∫ t in x..1, 1 / w.diffusion t ≤ τ) :
    w.flux b₀ ≤ (1 + (Ω₁ * τ / ν) ^ 2 + (Ω₁ * τ / ν) ^ 4) * w.flux b := by
  have ha := h.continuousOn_cos
  have hb := h.continuousOn_sin
  have hpi := h.integrable_cosFlux hΩ
  have hri := h.integrable_sinFlux hΩ
  -- the dissipation of the cosine amplitude and of the change of the sine amplitude
  have c2 := dissipation_sub_le h h₀ hν hΩ hle hD hτi hτ0 hτ
  have f1 := two_mul_flux h hν.ne' hΩ
  have f5 := two_mul_flux_no_precession h h₀ hν.ne' hΩ
  set Epp := ∫ x in (0 : ℝ)..1, p x * p x / w.diffusion x with hEpp
  set Err := ∫ x in (0 : ℝ)..1, r x * r x / w.diffusion x with hErr
  set Edd := ∫ x in (0 : ℝ)..1, (r x - r₀ x) * (r x - r₀ x) / w.diffusion x with hEdd
  have hEpp0 : 0 ≤ Epp := dissipation_nonneg _
  have c1 : Epp ≤ (Ω₁ * τ / ν) ^ 2 * Err :=
    dissipation_le_of_coupling hν hτ0 hΩ hle ha hb
      (integral_sq_le ha h.deriv_cos h.cos_one h.continuousOn_cosFlux hpi hD hτi hτ)
      (integral_sq_le hb h.deriv_sin h.sin_one h.continuousOn_sinFlux hri hD hτi hτ) (by
        rw [integral_cos h hν.ne' hΩ ha h.deriv_cos h.cos_one h.continuousOn_cosFlux hpi, abs_neg,
          abs_of_nonneg (mul_nonneg hν.le hEpp0)])
  have f6 : Epp + Edd ≤ ((Ω₁ * τ / ν) ^ 2 + (Ω₁ * τ / ν) ^ 4) * (Epp + Err) := by
    have g1 : (Ω₁ * τ / ν) ^ 2 * Epp ≤ (Ω₁ * τ / ν) ^ 2 * ((Ω₁ * τ / ν) ^ 2 * Err) :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have g2 : 0 ≤ ((Ω₁ * τ / ν) ^ 2 + (Ω₁ * τ / ν) ^ 4) * Epp := by positivity
    linarith
  have f7 := mul_le_mul_of_nonneg_left f6 hν.le
  have f8 : ν * (((Ω₁ * τ / ν) ^ 2 + (Ω₁ * τ / ν) ^ 4) * (Epp + Err)) =
      ((Ω₁ * τ / ν) ^ 2 + (Ω₁ * τ / ν) ^ 4) * (2 * w.flux b) := by
    rw [f1]
    ring
  linarith

end RippleWell

end Plasma
