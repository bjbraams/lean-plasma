/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.Maxwellian.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The distribution of the relative velocity

The relative velocity of two independent Gaussian velocity distributions is Gaussian.

## i. Overview

Two gases have Gaussian velocity distributions and their velocities are independent. The relative
velocity `v - v'` then has a Gaussian distribution. Its mean is the difference of the mean
velocities, and its variance for each component is the sum of the variances. For Maxwellians this
variance is `k_B T_a / m₁ + k_B T_b / m₂`, also if the temperatures differ.

For equal temperatures and equal mean velocities the relative velocity has the Maxwellian
distribution for the temperature `T` and the reduced mass `m₁ m₂ / (m₁ + m₂)`.

## ii. Key results

- `KineticTheory.integral_relative_gaussianDistribution` : The distribution of the
  relative velocity.
- `KineticTheory.integral_relative_maxwellian` : Maxwellians with two temperatures.
- `KineticTheory.integral_relative_maxwellian_reducedMass` : For equal temperatures the relative
  velocity has the Maxwellian distribution for the reduced mass.

## iii. Table of contents

- A. One velocity component
- B. Gaussian distributions
- C. Maxwellian distributions

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition, section
  5.3, equation (5.3, 1) on page 89, for the distribution of the relative speed in collisions of
  molecules at one temperature. [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory ProbabilityTheory InnerProductSpace VelocityDistribution
open scoped NNReal

/-!

## A. One velocity component

-/

/-- The probability density of the difference of two independent normal variables. -/
lemma integral_gaussianPDFReal_add_mul {w₁ w₂ : ℝ≥0} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) (u₁ u₂ z : ℝ) :
    ∫ y, gaussianPDFReal u₁ w₁ (z + y) * gaussianPDFReal u₂ w₂ y =
      gaussianPDFReal (u₁ - u₂) (w₁ + w₂) z := by
  have h1 : 0 < (w₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h₁)
  have h2 : 0 < (w₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h₂)
  set b := ((w₁ : ℝ) + w₂) / (2 * w₁ * w₂) with hb
  set c := (w₂ * (u₁ - z) + w₁ * u₂) / ((w₁ : ℝ) + w₂) with hc
  have hexp (y : ℝ) : gaussianPDFReal u₁ w₁ (z + y) * gaussianPDFReal u₂ w₂ y =
      (√(2 * Real.pi * w₁))⁻¹ * (√(2 * Real.pi * w₂))⁻¹ *
        Real.exp (-(z - (u₁ - u₂)) ^ 2 / (2 * (w₁ + w₂))) * Real.exp (-b * (y - c) ^ 2) := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    rw [hb, hc]
    field_simp
    ring
  simp only [hexp]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-b * y ^ 2)) c,
    integral_gaussian, gaussianPDFReal_def]
  simp only [NNReal.coe_add]
  rw [mul_right_comm]
  congr 1
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  rw [hb]
  field_simp

/-!

## B. Gaussian distributions

-/

variable {n₁ n₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} {w₁ w₂ : Fin 3 → ℝ≥0}

/-- A Gaussian distribution is continuous. -/
lemma continuous_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0) :
    Continuous (gaussianDistribution n u w) := by
  have h : gaussianDistribution n u w = fun v => n * ∏ i, ((√(2 * Real.pi * w i))⁻¹ *
      Real.exp (-(v i - u i) ^ 2 / (2 * w i))) := by
    funext v
    simp only [gaussianDistribution, gaussianPDFReal_def]
  rw [h]
  fun_prop

/-- The norm of a Gaussian distribution is the Gaussian distribution of density `|n|`. -/
lemma norm_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖gaussianDistribution n u w v‖ = gaussianDistribution |n| u w v := by
  rw [gaussianDistribution, gaussianDistribution, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]

/-- A Gaussian distribution is bounded. -/
lemma exists_norm_gaussianDistribution_le (n : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → ℝ≥0) : ∃ C, ∀ v, ‖gaussianDistribution n u w v‖ ≤ C := by
  refine ⟨|n| * ∏ i, (√(2 * Real.pi * w i))⁻¹, fun v => ?_⟩
  rw [norm_gaussianDistribution, gaussianDistribution]
  gcongr with i
  · exact fun i _ => gaussianPDFReal_nonneg _ _ _
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_div]
  exact neg_nonpos.mpr (by positivity)

/-- The integral of a product of shifted distributions over the velocity of the second particle. -/
lemma integral_gaussianDistribution_add_mul (h₁ : ∀ i, w₁ i ≠ 0) (h₂ : ∀ i, w₂ i ≠ 0)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, gaussianDistribution n₁ u₁ w₁ (z + v) * gaussianDistribution n₂ u₂ w₂ v =
      n₁ * n₂ * gaussianDistribution 1 (u₁ - u₂) (fun i => w₁ i + w₂ i) z := by
  have h1 (v : EuclideanSpace ℝ (Fin 3)) :
      gaussianDistribution n₁ u₁ w₁ (z + v) * gaussianDistribution n₂ u₂ w₂ v =
        n₁ * n₂ * ∏ i, gaussianPDFReal (u₁ i) (w₁ i) (z i + v i) *
          gaussianPDFReal (u₂ i) (w₂ i) (v i) := by
    simp only [gaussianDistribution, PiLp.add_apply, Finset.prod_mul_distrib]
    ring
  simp only [h1]
  rw [integral_const_mul, gaussianDistribution, one_mul]
  congr 1
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun x : Fin 3 → ℝ => ∏ i, gaussianPDFReal (u₁ i) (w₁ i) (z i + x i) *
      gaussianPDFReal (u₂ i) (w₂ i) (x i)),
    integral_fintype_prod_volume_eq_prod (fun i x => gaussianPDFReal (u₁ i) (w₁ i) (z i + x) *
      gaussianPDFReal (u₂ i) (w₂ i) x)]
  exact Finset.prod_congr rfl fun i _ => integral_gaussianPDFReal_add_mul (h₁ i) (h₂ i) _ _ _

/-- For independent particles with Gaussian distributions the relative velocity has a Gaussian
distribution. The variances of the components are added. -/
lemma integral_relative_gaussianDistribution (h₁ : ∀ i, w₁ i ≠ 0) (h₂ : ∀ i, w₂ i ≠ 0)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun v =>
      g v * gaussianDistribution 1 (u₁ - u₂) (fun i => w₁ i + w₂ i) v) :
    ∫ v', ∫ v, g (v - v') * gaussianDistribution n₁ u₁ w₁ v * gaussianDistribution n₂ u₂ w₂ v' =
      n₁ * n₂ * ∫ v, g v * gaussianDistribution 1 (u₁ - u₂) (fun i => w₁ i + w₂ i) v := by
  set f₁ := gaussianDistribution n₁ u₁ w₁ with hf₁
  set f₂ := gaussianDistribution n₂ u₂ w₂ with hf₂
  have hc₁ : Continuous f₁ := continuous_gaussianDistribution n₁ u₁ w₁
  have hc₂ : Continuous f₂ := continuous_gaussianDistribution n₂ u₂ w₂
  -- The relative velocity as the integration variable.
  have hshift (v' : EuclideanSpace ℝ (Fin 3)) : ∫ v, g (v - v') * f₁ v * f₂ v' =
      ∫ z, g z * (f₁ (z + v') * f₂ v') := by
    rw [← integral_sub_right_eq_self (fun z => g z * (f₁ (z + v') * f₂ v')) v']
    simp only [sub_add_cancel, mul_assoc]
  simp only [hshift]
  have hnorm (z : EuclideanSpace ℝ (Fin 3)) : ∫ v, ‖g z * (f₁ (z + v) * f₂ v)‖ =
      |n₁| * |n₂| * ‖g z * gaussianDistribution 1 (u₁ - u₂) (fun i => w₁ i + w₂ i) z‖ := by
    simp only [norm_mul, hf₁, hf₂, norm_gaussianDistribution, abs_one]
    rw [integral_const_mul, integral_gaussianDistribution_add_mul h₁ h₂]
    ring
  have hprod : Integrable (Function.uncurry fun v' z => g z * (f₁ (z + v') * f₂ v'))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun v' z => g z * (f₁ (z + v') * f₂ v'))
        (volume.prod volume) := by
      refine (hg.comp_snd).mul (Continuous.aestronglyMeasurable ?_)
      exact (hc₁.comp (continuous_snd.add continuous_fst)).mul (hc₂.comp continuous_fst)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := exists_norm_gaussianDistribution_le n₁ u₁ w₁
      have h1 := (integrable_gaussianDistribution (n := n₂) (u := u₂) h₂).bdd_mul
        (c := C) (f := fun v' => f₁ (z + v'))
        (hc₁.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => hC _)
      exact h1.const_mul (g z)
    · simp only [Function.uncurry]
      simp only [hnorm]
      exact hint.norm.const_mul _
  rw [integral_integral_swap hprod, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_const_mul, hf₁, hf₂, integral_gaussianDistribution_add_mul h₁ h₂]
  ring

/-!

## C. Maxwellian distributions

-/

variable {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (kB : BoltzmannConstant)

include hm₁ hm₂ in
/-- For two Maxwellian distributions of particles of the masses `m₁` and `m₂` with the temperatures
`T_a` and `T_b` the relative velocity has a Gaussian distribution with the variance
`k_B T_a / m₁ + k_B T_b / m₂` for each component. -/
lemma integral_relative_maxwellian {Ta Tb : Temperature} (hTa : 0 < (Ta : ℝ))
    (hTb : 0 < (Tb : ℝ)) {n₁ n₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun v => g v * gaussianDistribution 1 (u₁ - u₂)
      (fun _ => velocityVariance m₁ kB Ta + velocityVariance m₂ kB Tb) v) :
    ∫ v', ∫ v, g (v - v') * maxwellian m₁ kB Ta n₁ u₁ v * maxwellian m₂ kB Tb n₂ u₂ v' =
      n₁ * n₂ * ∫ v, g v * gaussianDistribution 1 (u₁ - u₂)
        (fun _ => velocityVariance m₁ kB Ta + velocityVariance m₂ kB Tb) v := by
  rw [maxwellian_eq_gaussianDistribution hm₁, maxwellian_eq_gaussianDistribution hm₂]
  exact integral_relative_gaussianDistribution (fun _ => velocityVariance_ne_zero hm₁ kB hTa)
    (fun _ => velocityVariance_ne_zero hm₂ kB hTb) hg hint

variable (m₁ m₂) in
/-- The reduced mass `m₁ m₂ / (m₁ + m₂)` of two particles. -/
noncomputable def reducedMass : ℝ := m₁ * m₂ / (m₁ + m₂)

include hm₁ hm₂ in
/-- The reduced mass of two particles of positive mass is positive. -/
lemma reducedMass_pos : 0 < reducedMass m₁ m₂ :=
  div_pos (mul_pos hm₁ hm₂) (add_pos hm₁ hm₂)

include hm₁ hm₂ in
/-- For equal temperatures the sum of the velocity variances is that for the reduced mass. -/
lemma velocityVariance_add (T : Temperature) :
    velocityVariance m₁ kB T + velocityVariance m₂ kB T =
      velocityVariance (reducedMass m₁ m₂) kB T := by
  have ha := hm₁.ne'
  have hb := hm₂.ne'
  have hab := (add_pos hm₁ hm₂).ne'
  rw [← NNReal.coe_inj, NNReal.coe_add, coe_velocityVariance hm₁, coe_velocityVariance hm₂,
    coe_velocityVariance (reducedMass_pos hm₁ hm₂), reducedMass]
  field_simp
  ring

include hm₁ hm₂ in
/-- For two Maxwellian distributions with the same temperature the relative velocity has the
Maxwellian distribution of particles with the reduced mass. Its mean is the difference of the mean
velocities. -/
lemma integral_relative_maxwellian_reducedMass {T : Temperature} (hT : 0 < (T : ℝ)) {n₁ n₂ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun v => g v * maxwellian (reducedMass m₁ m₂) kB T 1 (u₁ - u₂) v) :
    ∫ v', ∫ v, g (v - v') * maxwellian m₁ kB T n₁ u₁ v * maxwellian m₂ kB T n₂ u₂ v' =
      n₁ * n₂ * ∫ v, g v * maxwellian (reducedMass m₁ m₂) kB T 1 (u₁ - u₂) v := by
  rw [maxwellian_eq_gaussianDistribution (reducedMass_pos hm₁ hm₂)] at hint ⊢
  simp only [← velocityVariance_add hm₁ hm₂] at hint ⊢
  exact integral_relative_maxwellian hm₁ hm₂ kB hT hT hg hint

end KineticTheory
