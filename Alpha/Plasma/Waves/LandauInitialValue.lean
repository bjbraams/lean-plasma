/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.LandauDielectric
import Alpha.Mathematics.ForMathlib.VolterraDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The initial-value problem of a plasma wave

The electric field of a perturbation satisfies a Volterra equation.

## i. Overview

A perturbation `f(t, v) exp (i k x)` of a uniform collisionless plasma with the distribution
function `f₀(v)` and its electric field `E(t) exp (i k x)` satisfy the linearized Vlasov equation
and Gauss's law,

`∂f/∂t + i k v f + (q / m) E f₀' = 0`, `i k ε₀ E = q ∫ f dv`.

Integration along the orbits of free particles gives an equation for the field alone,

`E(t) = S(t) + ∫_0^t K(t - s) E(s) ds`.

Here `S` is the field of free particles with the initial perturbation. It decays by phase mixing.
For a Maxwellian distribution the kernel is `K(τ) = -ω_p² τ exp (-(k v_T τ / 2)²)`, and the integral
of `|K|` is `1 / (k λ_D)²`. If `k λ_D > 1` and `S` decays exponentially, then the field decays
exponentially.

This is Landau damping of short waves. The method gives neither the actual rate of decay nor the
oscillation, and it does not apply to long waves, for which the integral of `|K|` is larger than
one. The decay of all waves follows from the zeros of the dielectric function in
`Alpha.Plasma.Waves.LandauAsymptotics`.

The integral equation has a unique solution for every integrable initial perturbation. With the
orbits of free particles the field determines the distribution function, so that the initial-value
problem has a unique solution as well.

## ii. Key results

- `Plasma.IsLinearMode` : The linearized Vlasov equation and Gauss's law for one wavenumber.
- `Plasma.IsLinearMode.distribution_eq` : The distribution function in terms of the field.
- `Plasma.IsLinearMode.field_eq` : The integral equation for the field.
- `Plasma.exists_isLinearMode` : Existence of the solution of the initial-value problem.
- `Plasma.IsLinearMode.unique` : Uniqueness of the solution.
- `ClassicalMechanics.ChargedParticle.fieldKernel_maxwellianDensity` : The kernel of a Maxwellian
  plasma.
- `Plasma.IsLinearMode.exists_norm_field_le` : Exponential decay of the field for `k λ_D > 1`.

## iii. Table of contents

- A. The linearized equations
- B. The integral equation for the field
- C. Existence and uniqueness
- D. The Maxwellian plasma

## iv. References

* L. Landau, On the vibrations of the electronic plasma. [ref: landau_1946]
* D. R. Nicholson, Introduction to Plasma Theory, on Landau damping. [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open KineticTheory

open Complex Electromagnetism Filter MeasureTheory Set Topology

/-!

## A. The linearized equations

-/

/-- The amplitudes `f` of the distribution function and `E` of the electric field of a perturbation
with wavenumber `k` satisfy the linearized Vlasov equation and Gauss's law for times `t ≥ 0`. The
equilibrium has the distribution function `f₀`. -/
structure IsLinearMode (𝓕 : FreeSpace) (s : ChargedParticle) (f₀ : ℝ → ℝ) (k : ℝ) (f : ℝ → ℝ → ℂ)
    (E : ℝ → ℂ) : Prop where
  /-- The field is continuous in time. -/
  continuousOn_field : ContinuousOn E (Ici 0)
  /-- The initial distribution function is integrable. -/
  integrable_initial : Integrable (f 0)
  /-- The linearized Vlasov equation. -/
  vlasov : ∀ v t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => f t v)
    (-(I * k * v * f t v) - s.charge / s.mass * E t * (deriv f₀ v : ℝ)) (Ici 0) t
  /-- Gauss's law. -/
  gauss : ∀ t : ℝ, 0 ≤ t → I * k * 𝓕.ε₀ * E t = s.charge * ∫ v, f t v

/-- The field at time `t` of free particles with the initial distribution function `h`. -/
noncomputable def freeField (𝓕 : FreeSpace) (s : ChargedParticle) (k : ℝ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  s.charge / (I * k * 𝓕.ε₀) * ∫ v : ℝ, exp (-(I * k * v * t)) * h v

/-- The field at a time `τ` after a unit impulse of the electric field. This is the kernel of the
integral equation for the field. -/
noncomputable def fieldKernel (𝓕 : FreeSpace) (s : ChargedParticle) (f₀ : ℝ → ℝ) (k τ : ℝ) : ℂ :=
  -(s.charge ^ 2 / (I * k * 𝓕.ε₀ * s.mass)) *
    ∫ v : ℝ, exp (-(I * k * v * τ)) * (deriv f₀ v : ℝ)

/-!

## B. The integral equation for the field

-/

/-- The phase `exp (-i k v t)` has the absolute value one. -/
private lemma norm_phase (k v t : ℝ) : ‖exp (-(I * k * v * t))‖ = 1 := by
  have h : -(I * k * v * t : ℂ) = ((-(k * v * t) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, norm_exp_ofReal_mul_I]

namespace IsLinearMode

variable {𝓕 : FreeSpace} {s : ChargedParticle} {f₀ : ℝ → ℝ} {k : ℝ} {f : ℝ → ℝ → ℂ} {E : ℝ → ℂ}

/-- The distribution function in terms of the field. The perturbation moves with free particles, and
the field adds contributions from all earlier times. -/
lemma distribution_eq (h : IsLinearMode 𝓕 s f₀ k f E) (v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    f t v = exp (-(I * k * v * t)) * f 0 v -
      ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)) := by
  have hexp (r : ℝ) : HasDerivAt (fun r : ℝ => exp (-(I * k * v * (t - r : ℝ))))
      (exp (-(I * k * v * (t - r : ℝ))) * (I * k * v)) r := by
    have h1 : HasDerivAt (fun r : ℝ => -(I * k * v * (t - r : ℝ) : ℂ)) (I * k * v) r := by
      have h2 := (((hasDerivAt_id r).const_sub t).ofReal_comp.const_mul (I * k * v : ℂ)).fun_neg
      simpa using h2
    exact h1.cexp
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivWithinAt (fun r : ℝ => exp (-(I * k * v * (t - r : ℝ))) * f r v)
        (-(s.charge / s.mass * E r * (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ))))
        (Ici 0) r := by
    refine ((hexp r).hasDerivWithinAt.fun_mul (h.vlasov v r hr)).congr_deriv ?_
    ring
  have hE : ContinuousOn E (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact h.continuousOn_field.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun r : ℝ => -(s.charge / s.mass * E r *
      (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : Continuous fun r : ℝ =>
        exp (-(I * k * v * (t - r : ℝ))) * ((deriv f₀ v : ℝ) : ℂ) := by
      fun_prop
    exact ((continuousOn_const.mul hE).mul h1.continuousOn).neg
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun r hr => (hd r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => ((hd r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)).hasDerivWithinAt) hint
  simp only [sub_self, ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul, sub_zero] at key
  rw [intervalIntegral.integral_neg] at key
  linear_combination -key

/-- The field of a distribution function that is given in terms of the field by integration along
the orbits. -/
private lemma field_of_orbits (hk : k ≠ 0) (hf₀ : Integrable (deriv f₀)) {h : ℝ → ℂ}
    (hh : Integrable h) (hEc : ContinuousOn E (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    s.charge / (I * k * 𝓕.ε₀) * ∫ v : ℝ, (exp (-(I * k * v * t)) * h v -
      ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ))) =
      freeField 𝓕 s k h t + ∫ r in (0 : ℝ)..t, fieldKernel 𝓕 s f₀ k (t - r) * E r := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hI := I_ne_zero
  have hi1 : Integrable fun v : ℝ => exp (-(I * k * v * t)) * h v :=
    hh.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v => (norm_phase k v t).le)
  have hE : ContinuousOn E (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact hEc.mono Icc_subset_Ici_self
  -- The integrand as a function of the time and the velocity.
  have hprod : Integrable (Function.uncurry fun (r v : ℝ) => s.charge / s.mass * E r *
      (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
    have h1 : Integrable (fun r => s.charge / s.mass * E r) (volume.restrict (Ioc 0 t)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hE.intervalIntegrable).const_mul _
    have hcont : Continuous fun z : ℝ × ℝ => exp (-(I * k * z.2 * (t - z.1 : ℝ))) := by fun_prop
    have h2 : Integrable (fun v => ((deriv f₀ v : ℝ) : ℂ)) := hf₀.ofReal
    refine ((h1.mul_prod h2).bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_phase k z.2 (t - z.1)).le)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
  have hswap : ∫ v : ℝ, ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)) =
      ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        ∫ v : ℝ, exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ) := by
    simp only [intervalIntegral.integral_of_le ht]
    rw [← integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    rw [integral_const_mul]
  have hi2 : Integrable fun v : ℝ => ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
      (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)) := by
    simp only [intervalIntegral.integral_of_le ht]
    exact hprod.integral_prod_right
  have hker : ∫ r in (0 : ℝ)..t, fieldKernel 𝓕 s f₀ k (t - r) * E r =
      -(s.charge / (I * k * 𝓕.ε₀)) * ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        ∫ v : ℝ, exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [fieldKernel]
    generalize ∫ v : ℝ, exp (-(I * k * v * (t - r : ℝ))) * ((deriv f₀ v : ℝ) : ℂ) = J
    field_simp
  rw [integral_sub hi1 hi2, hswap, hker, freeField]
  ring

/-- The integral equation for the electric field. The derivative of the equilibrium distribution
function is assumed to be integrable. -/
lemma field_eq (h : IsLinearMode 𝓕 s f₀ k f E) (hk : k ≠ 0) (hf₀ : Integrable (deriv f₀)) {t : ℝ}
    (ht : 0 ≤ t) :
    E t = freeField 𝓕 s k (f 0) t + ∫ r in (0 : ℝ)..t, fieldKernel 𝓕 s f₀ k (t - r) * E r := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hI := I_ne_zero
  rw [← field_of_orbits hk hf₀ h.integrable_initial h.continuousOn_field ht,
    ← integral_congr_ae (Eventually.of_forall fun v => h.distribution_eq v ht),
    div_mul_eq_mul_div, ← h.gauss t ht]
  field_simp

end IsLinearMode

/-!

## C. Existence and uniqueness

-/

section Existence

variable {𝓕 : FreeSpace} {s : ChargedParticle} {f₀ : ℝ → ℝ} {k : ℝ}

/-- The density of free particles is a continuous and bounded function of the time. -/
private lemma continuous_free_density (k : ℝ) {h : ℝ → ℂ} (hh : Integrable h) :
    (Continuous fun t : ℝ => ∫ v : ℝ, exp (-(I * k * v * t)) * h v) ∧
      ∀ t : ℝ, ‖∫ v : ℝ, exp (-(I * k * v * t)) * h v‖ ≤ ∫ v, ‖h v‖ := by
  have hb (t v : ℝ) : ‖exp (-(I * k * v * t)) * h v‖ ≤ ‖h v‖ := by
    rw [norm_mul, norm_phase, one_mul]
  refine ⟨continuous_of_dominated (bound := fun v => ‖h v‖) (fun t => ?_)
    (fun t => Eventually.of_forall (hb t)) hh.norm (Eventually.of_forall fun v => by fun_prop),
    fun t => norm_integral_le_of_norm_le hh.norm (Eventually.of_forall (hb t))⟩
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hh.aestronglyMeasurable

/-- The field of free particles is a continuous function of the time. -/
lemma continuous_freeField {h : ℝ → ℂ} (hh : Integrable h) : Continuous (freeField 𝓕 s k h) :=
  (continuous_free_density k hh).1.const_mul _

/-- The kernel of the integral equation for the field is a continuous function of the time. -/
lemma continuous_fieldKernel (hf₀ : Integrable (deriv f₀)) : Continuous (fieldKernel 𝓕 s f₀ k) :=
  (continuous_free_density k hf₀.ofReal).1.const_mul _

/-- The initial-value problem for a plasma wave has a solution for every integrable initial
perturbation `h` of the distribution function. -/
lemma exists_isLinearMode (𝓕 : FreeSpace) (s : ChargedParticle) (hk : k ≠ 0)
    (hf₀ : Integrable (deriv f₀)) {h : ℝ → ℂ} (hh : Integrable h) :
    ∃ (f : ℝ → ℝ → ℂ) (E : ℝ → ℂ), IsLinearMode 𝓕 s f₀ k f E ∧ f 0 = h := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hI := I_ne_zero
  obtain ⟨E, hEc, hE⟩ := exists_volterra_solution_of_bounded
    (S := freeField 𝓕 s k h) (K := fieldKernel 𝓕 s f₀ k)
    (A := ‖(s.charge / (I * k * 𝓕.ε₀) : ℂ)‖ * ∫ v, ‖h v‖)
    (B := ‖(-(s.charge ^ 2 / (I * k * 𝓕.ε₀ * s.mass)) : ℂ)‖ * ∫ v, ‖((deriv f₀ v : ℝ) : ℂ)‖)
    (continuous_freeField hh).continuousOn (continuous_fieldKernel hf₀).continuousOn
    (fun t _ => by
      rw [freeField, norm_mul]
      exact mul_le_mul_of_nonneg_left ((continuous_free_density k hh).2 t) (norm_nonneg _))
    (fun t _ => by
      rw [fieldKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left ((continuous_free_density k hf₀.ofReal).2 t)
        (norm_nonneg _))
  set f : ℝ → ℝ → ℂ := fun t v => exp (-(I * k * v * t)) * (h v - s.charge / s.mass *
    (deriv f₀ v : ℝ) * ∫ r in (0 : ℝ)..t, E r * exp (I * k * v * r)) with hf
  have hinit : f 0 = h := by
    funext v
    simp [hf]
  have horb (t v : ℝ) : f t v = exp (-(I * k * v * t)) * h v -
      ∫ r in (0 : ℝ)..t, s.charge / s.mass * E r *
        (exp (-(I * k * v * (t - r : ℝ))) * (deriv f₀ v : ℝ)) := by
    simp only [hf]
    rw [mul_sub, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    have h1 : exp (-(I * k * v * (t - r : ℝ))) = exp (-(I * k * v * t)) * exp (I * k * v * r) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    ring
  refine ⟨f, E, ⟨hEc.continuousOn, hinit ▸ hh, fun v t _ => ?_, fun t ht => ?_⟩, hinit⟩
  · have hc : Continuous fun r : ℝ => E r * exp (I * k * v * r) := by fun_prop
    have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have h2 : HasDerivAt (fun t : ℝ => -(I * k * v * t : ℂ)) (-(I * k * v)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * k * v : ℂ)).fun_neg
    refine (h2.cexp.fun_mul ((h1.const_mul
      (s.charge / s.mass * (deriv f₀ v : ℝ) : ℂ)).const_sub (h v))).hasDerivWithinAt.congr_deriv ?_
    have h3 : exp (-(I * k * v * t)) * exp (I * k * v * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    simp only [hf]
    linear_combination -(s.charge / s.mass * (deriv f₀ v : ℝ) * E t : ℂ) * h3
  · simp only [horb]
    have h1 := IsLinearMode.field_of_orbits (𝓕 := 𝓕) (s := s) hk hf₀ hh hEc.continuousOn ht
    rw [← hE t ht] at h1
    rw [← h1, div_mul_eq_mul_div, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hI hk') hε)]

/-- The solution of the initial-value problem for a plasma wave is unique. -/
lemma IsLinearMode.unique {f g : ℝ → ℝ → ℂ} {E E' : ℝ → ℂ} (h : IsLinearMode 𝓕 s f₀ k f E)
    (h' : IsLinearMode 𝓕 s f₀ k g E') (hk : k ≠ 0) (hf₀ : Integrable (deriv f₀))
    (h0 : f 0 = g 0) {t : ℝ} (ht : 0 ≤ t) : E t = E' t ∧ f t = g t := by
  have hEE : EqOn E E' (Ici 0) := eqOn_of_volterra h.continuousOn_field h'.continuousOn_field
    (continuous_fieldKernel (𝓕 := 𝓕) (s := s) (k := k) hf₀).continuousOn
    (B := ‖(-(s.charge ^ 2 / (I * k * 𝓕.ε₀ * s.mass)) : ℂ)‖ * ∫ v, ‖((deriv f₀ v : ℝ) : ℂ)‖)
    (fun t _ => by
      rw [fieldKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left ((continuous_free_density k hf₀.ofReal).2 t)
        (norm_nonneg _))
    (fun t ht => h.field_eq hk hf₀ ht) fun t ht => by rw [h0]; exact h'.field_eq hk hf₀ ht
  refine ⟨hEE ht, funext fun v => ?_⟩
  rw [h.distribution_eq v ht, h'.distribution_eq v ht, h0]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht] at hr
  rw [hEE (show r ∈ Ici 0 from hr.1)]

end Existence

/-!

## D. The Maxwellian plasma

-/

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {s : ChargedParticle} {T : Temperature} {n k : ℝ}

/-- The Maxwellian distribution and its derivative are integrable. -/
lemma integrable_maxwellianDensity (hT : 0 < (T : ℝ)) (n : ℝ) :
    Integrable (s.maxwellianDensity kB T n) ∧
      Integrable (deriv (s.maxwellianDensity kB T n)) := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hb : 0 < (thermalSpeed s.mass kB T ^ 2)⁻¹ := by positivity
  constructor
  · refine ((integrable_exp_neg_mul_sq hb).const_mul
      (n / (√Real.pi * thermalSpeed s.mass kB T))).congr (Eventually.of_forall fun v => ?_)
    simp only [ChargedParticle.maxwellianDensity]
    congr 2
    field_simp
  · refine ((integrable_mul_exp_neg_mul_sq hb).const_mul
      (-2 / thermalSpeed s.mass kB T ^ 2 * (n / (√Real.pi * thermalSpeed s.mass kB T)))).congr
          (Eventually.of_forall fun v => ?_)
    simp only
    rw [(ChargedParticle.hasDerivAt_maxwellianDensity kB s T n v).deriv,
      ChargedParticle.maxwellianDensity]
    have h1 : -(thermalSpeed s.mass kB T ^ 2)⁻¹ * v ^ 2 = -(v / thermalSpeed s.mass kB T) ^ 2 := by
      field_simp
    rw [h1]
    ring

/-- Integration by parts in the Fourier integral of the derivative of a Maxwellian distribution. -/
private lemma integral_exp_mul_deriv_maxwellianDensity (hT : 0 < (T : ℝ)) (n k τ : ℝ) :
    ∫ v : ℝ, exp (-(I * k * v * τ)) * ((deriv (s.maxwellianDensity kB T n) v : ℝ) : ℂ) =
      I * k * τ * ∫ v : ℝ, exp (-(I * k * v * τ)) * (s.maxwellianDensity kB T n v : ℂ) := by
  obtain ⟨hi0, hi1⟩ := integrable_maxwellianDensity (kB := kB) (s := s) hT n
  set f₀ := s.maxwellianDensity kB T n
  have hphase : Continuous fun v : ℝ => exp (-(I * k * v * τ)) := by fun_prop
  have hnorm (v : ℝ) : ‖exp (-(I * k * v * τ))‖ ≤ 1 := by
    have h : -(I * k * v * τ : ℂ) = ((-(k * v * τ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, norm_exp_ofReal_mul_I]
  have hj0 : Integrable fun v : ℝ => exp (-(I * k * v * τ)) * (f₀ v : ℂ) :=
    Integrable.bdd_mul (c := 1) hi0.ofReal hphase.aestronglyMeasurable
      (Eventually.of_forall hnorm)
  have hj1 : Integrable fun v : ℝ => exp (-(I * k * v * τ)) * ((deriv f₀ v : ℝ) : ℂ) :=
    Integrable.bdd_mul (c := 1) hi1.ofReal hphase.aestronglyMeasurable
      (Eventually.of_forall hnorm)
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => exp (-(I * k * v * τ)) * (f₀ v : ℂ))
      (exp (-(I * k * v * τ)) * ((deriv f₀ v : ℝ) : ℂ) -
        I * k * τ * (exp (-(I * k * v * τ)) * (f₀ v : ℂ))) v := by
    have h1 : HasDerivAt (fun v : ℝ => -(I * k * v * τ : ℂ)) (-(I * k * τ)) v := by
      simpa using (((hasDerivAt_id v).ofReal_comp.const_mul (I * k : ℂ)).mul_const
        (τ : ℂ)).fun_neg
    have h2 := (ChargedParticle.hasDerivAt_maxwellianDensity kB s T n v).differentiableAt.hasDerivAt
    refine (h1.cexp.fun_mul h2.ofReal_comp).congr_deriv ?_
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hj1.sub (hj0.const_mul _)) hj0
  rw [integral_sub hj1 (hj0.const_mul _), integral_const_mul] at h
  exact sub_eq_zero.mp h

/-- The Fourier integral of a Maxwellian distribution. -/
private lemma integral_exp_mul_maxwellianDensity (hT : 0 < (T : ℝ)) (n k τ : ℝ) :
    ∫ v : ℝ, exp (-(I * k * v * τ)) * (s.maxwellianDensity kB T n v : ℂ) =
      ((n * Real.exp (-(k * thermalSpeed s.mass kB T * τ / 2) ^ 2) : ℝ) : ℂ) := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  set a := thermalSpeed s.mass kB T with ha'
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hb : 0 < (((a ^ 2)⁻¹ : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have h := fourierIntegral_gaussian hb ((-(k * τ) : ℝ) : ℂ)
  have h1 (v : ℝ) : exp (-(I * k * v * τ)) * (s.maxwellianDensity kB T n v : ℂ) =
      (n / (√Real.pi * a) : ℂ) * (exp (I * ((-(k * τ) : ℝ) : ℂ) * v) *
        exp (-(((a ^ 2)⁻¹ : ℝ) : ℂ) * v ^ 2)) := by
    rw [ChargedParticle.maxwellianDensity, ← ha']
    push_cast
    have e1 : -(I * k * v * τ : ℂ) = I * -(k * τ) * v := by ring
    have e2 : -((v : ℂ) / a) ^ 2 = -((a : ℂ) ^ 2)⁻¹ * (v : ℂ) ^ 2 := by field_simp
    rw [e1, e2]
    ring
  simp only [h1]
  rw [integral_const_mul, h]
  have h2 : ((Real.pi : ℂ) / (((a ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√Real.pi * a : ℝ) : ℂ) := by
    have h3 : (Real.pi : ℂ) / (((a ^ 2)⁻¹ : ℝ) : ℂ) = ((Real.pi * a ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h4 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, h4, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le]
  have h5 : -(((-(k * τ) : ℝ) : ℂ)) ^ 2 / (4 * (((a ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((-(k * a * τ / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [h2, h5]
  push_cast
  field_simp

/-- The kernel of the integral equation for the field in a Maxwellian plasma. -/
lemma _root_.ClassicalMechanics.ChargedParticle.fieldKernel_maxwellianDensity (hT : 0 < (T : ℝ))
    (hn : 0 ≤ n) (hk : k ≠ 0) (τ : ℝ) :
    fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k τ =
      ((-(s.plasmaFrequency 𝓕 n ^ 2 * τ *
        Real.exp (-(k * thermalSpeed s.mass kB T * τ / 2) ^ 2)) : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hm : (s.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.mass_ne_zero
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hp := s.plasmaFrequency_sq 𝓕 hn
  rw [fieldKernel, integral_exp_mul_deriv_maxwellianDensity hT,
    integral_exp_mul_maxwellianDensity hT, hp]
  push_cast
  have hI := I_ne_zero
  field_simp

/-- The integral of the absolute value of the kernel with an exponential weight tends to
`1 / (k λ_D)²` if the rate tends to zero. If `k λ_D > 1` it is less than one for some rate. -/
private lemma exists_weight {Ω b : ℝ} (hΩ : 0 ≤ Ω) (hb : 0 < b) (hΩb : Ω / (2 * b) < 1) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ₀ ∧
      IntegrableOn (fun τ : ℝ => Ω * τ * Real.exp (-b * τ ^ 2) * Real.exp (γ * τ)) (Ioi 0) ∧
      ∫ τ : ℝ in Ioi 0, Ω * τ * Real.exp (-b * τ ^ 2) * Real.exp (γ * τ) < 1 := by
  set g : ℝ → ℝ → ℝ := fun γ τ => Ω * τ * Real.exp (-b * τ ^ 2) * Real.exp (γ * τ) with hg
  set bound : ℝ → ℝ := fun τ =>
    Ω * Real.exp (1 / b) * (τ * Real.exp (-(b / 2) * τ ^ 2)) with hbound
  have hle {γ τ : ℝ} (hγ1 : γ ≤ 1) (hτ : 0 < τ) : ‖g γ τ‖ ≤ bound τ := by
    have h1 : Real.exp (-b * τ ^ 2) * Real.exp (γ * τ) ≤
        Real.exp (1 / b) * Real.exp (-(b / 2) * τ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h2 : γ * τ ≤ τ := mul_le_of_le_one_left hτ.le hγ1
      have h3 : τ ≤ 1 / b + b / 2 * τ ^ 2 := by
        have h4 : 1 / b + b / 2 * τ ^ 2 - τ = ((b * τ - 1) ^ 2 + 1) / (2 * b) := by
          field_simp
          ring
        have h5 : 0 ≤ ((b * τ - 1) ^ 2 + 1) / (2 * b) := by positivity
        linarith
      linarith
    rw [hg, Real.norm_of_nonneg (by positivity)]
    calc Ω * τ * Real.exp (-b * τ ^ 2) * Real.exp (γ * τ) =
          Ω * τ * (Real.exp (-b * τ ^ 2) * Real.exp (γ * τ)) := by ring
      _ ≤ Ω * τ * (Real.exp (1 / b) * Real.exp (-(b / 2) * τ ^ 2)) := by gcongr
      _ = bound τ := by rw [hbound]; ring
  have hbi : IntegrableOn bound (Ioi 0) :=
    ((integrable_mul_exp_neg_mul_sq (half_pos hb)).const_mul _).integrableOn
  have hmeas (γ : ℝ) : AEStronglyMeasurable (g γ) (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hlim : Tendsto (fun γ => ∫ τ in Ioi 0, g γ τ) (𝓝[>] 0) (𝓝 (∫ τ in Ioi 0, g 0 τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hmeas) ?_
      hbi (Eventually.of_forall fun τ => ?_)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with γ hγ
      exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun τ hτ => hle hγ.2.le hτ)
    · have h1 : Continuous fun γ => g γ τ := by fun_prop
      exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hval : ∫ τ in Ioi 0, g 0 τ = Ω / (2 * b) := by
    have h1 := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
    have h2 : ∫ τ : ℝ in Ioi 0, τ * Real.exp (-b * τ ^ 2) = (2 * b)⁻¹ := by
      have h3 : ((∫ τ : ℝ in Ioi 0, τ * Real.exp (-b * τ ^ 2) : ℝ) : ℂ) =
          (((2 * b)⁻¹ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        push_cast
        exact h1
      exact_mod_cast h3
    simp only [hg, zero_mul, Real.exp_zero, mul_one, mul_assoc]
    rw [integral_const_mul, h2, div_eq_mul_inv]
  rw [hval] at hlim
  obtain ⟨γ, hγ, hγ'⟩ := ((hlim.eventually_lt_const hΩb).and
    (Ioo_mem_nhdsGT (lt_min hγ₀ one_pos))).exists
  refine ⟨γ, hγ'.1, hγ'.2.le.trans (min_le_left _ _), ?_, hγ⟩
  exact hbi.mono' (hmeas γ) ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun τ hτ => hle (hγ'.2.le.trans (min_le_right _ _)) hτ))

/-- Landau damping of short waves. In a Maxwellian plasma with `k λ_D > 1` let the field of free
particles with the initial perturbation decay at the rate `γ₀ > 0`. Then the electric field decays
exponentially. The rate `γ` and the constant `C` depend only on the plasma, `k` and `γ₀`. -/
lemma IsLinearMode.exists_norm_field_le (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ))
    (hk : 0 < k) (hkl : 1 < k * s.debyeLength 𝓕 kB T n) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ (f : ℝ → ℝ → ℂ) (E : ℝ → ℂ) (A : ℝ),
      IsLinearMode 𝓕 s (s.maxwellianDensity kB T n) k f E →
      (∀ t, 0 ≤ t → ‖freeField 𝓕 s k (f 0) t‖ ≤ A * Real.exp (-(γ₀ * t))) →
      ∀ t, 0 ≤ t → ‖E t‖ ≤ C * A * Real.exp (-(γ * t)) := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hp := s.plasmaFrequency_pos 𝓕 hq hn
  set a := thermalSpeed s.mass kB T with ha'
  set Ω := s.plasmaFrequency 𝓕 n ^ 2 with hΩ
  set l := s.debyeLength 𝓕 kB T n with hl
  have hal : a ^ 2 = 2 * l ^ 2 * Ω := by
    have h1 : a = √2 * (l * s.plasmaFrequency 𝓕 n) := by
      rw [hl, s.debyeLength_mul_plasmaFrequency 𝓕 kB T hq hn, ha',
        thermalSpeed_eq_sqrt_two_mul, rmsVelocityComponent]
    rw [h1, mul_pow, Real.sq_sqrt (by norm_num), hΩ]
    ring
  have hΩ0 : 0 < Ω := by positivity
  have hb : 0 < (k * a / 2) ^ 2 := by positivity
  have hsmall : Ω / (2 * (k * a / 2) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 2 * (k * a / 2) ^ 2 = (k * l) ^ 2 * Ω := by
      rw [div_pow, mul_pow, hal]
      ring
    rw [h1]
    have h2 : 1 < (k * l) ^ 2 := one_lt_pow₀ hkl (by norm_num)
    nlinarith
  obtain ⟨γ, hγ, hγγ₀, hint, hθ⟩ := exists_weight hΩ0.le hb hsmall hγ₀
  set θ := ∫ τ : ℝ in Ioi 0, Ω * τ * Real.exp (-(k * a / 2) ^ 2 * τ ^ 2) * Real.exp (γ * τ)
    with hθ'
  refine ⟨γ, (1 - θ)⁻¹, hγ, inv_pos.mpr (by linarith), fun f E A h hS t ht => ?_⟩
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hS 0 le_rfl)
    simpa using h1
  have hKn : EqOn (fun τ => Ω * τ * Real.exp (-(k * a / 2) ^ 2 * τ ^ 2) * Real.exp (γ * τ))
      (fun τ => ‖fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k τ‖ * Real.exp (γ * τ))
      (Ioi 0) := fun τ hτ => by
    have hτ' : 0 < τ := hτ
    simp only
    rw [ChargedParticle.fieldKernel_maxwellianDensity hT hn.le hk.ne', norm_real, norm_neg,
      Real.norm_of_nonneg (by positivity), ← ha', ← hΩ]
    congr 3
    ring
  have key := norm_le_of_volterra (θ := θ) (γ := γ) (A := A) h.continuousOn_field
    (fun t ht => (hS t ht).trans (by gcongr)) (hint.congr_fun hKn measurableSet_Ioi)
    (setIntegral_congr_fun measurableSet_Ioi hKn).ge hθ
    (fun t ht => h.field_eq hk.ne' (integrable_maxwellianDensity hT n).2 ht) ht
  rwa [div_eq_inv_mul] at key

end Plasma
