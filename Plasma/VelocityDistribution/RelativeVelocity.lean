/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Fusion.Reactivity
public import Plasma.VelocityDistribution.Maxwellian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The distribution of the relative velocity

## i. Overview

Two species have Gaussian velocity distributions and their velocities are independent. The relative
velocity `v - v'` then has a Gaussian distribution. Its mean is the difference of the mean
velocities, and its variance for each component is the sum of the variances. For Maxwellians this
variance is `T_a / m_a + T_b / m_b`, also if the temperatures differ.

For equal temperatures and equal mean velocities the relative velocity has the Maxwellian
distribution for the temperature `T` and the reduced mass `m = m_a m_b / (m_a + m_b)`. The number of
reactions per unit of volume and time, an integral over both velocities, is therefore `n_a n_b`
times the reactivity, an integral over the relative velocity only.

## ii. Key results

- `Plasma.integral_relative_gaussianDistribution` : The distribution of the relative velocity.
- `Plasma.Species.integral_relative_maxwellian` : Maxwellians with two temperatures.
- `Plasma.Species.reactionRate_eq_reactivity` : The reaction rate for equal temperatures.

## iii. Table of contents

- A. One velocity component
- B. Gaussian distributions
- C. Maxwellian distributions

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal reactivities.
  [ref: bosch_hale_1992]
-/

@[expose] public section

namespace Plasma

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
theorem integral_relative_gaussianDistribution (h₁ : ∀ i, w₁ i ≠ 0) (h₂ : ∀ i, w₂ i ≠ 0)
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
    have h1 (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0)
        (v : EuclideanSpace ℝ (Fin 3)) :
        ‖gaussianDistribution n u w v‖ = gaussianDistribution |n| u w v := by
      rw [gaussianDistribution, gaussianDistribution, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
    simp only [norm_mul, hf₁, hf₂, h1, abs_one]
    rw [integral_const_mul, integral_gaussianDistribution_add_mul h₁ h₂]
    ring
  have hprod : Integrable (Function.uncurry fun v' z => g z * (f₁ (z + v') * f₂ v'))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun v' z => g z * (f₁ (z + v') * f₂ v'))
        (volume.prod volume) := by
      refine (hg.comp_snd).mul (Continuous.aestronglyMeasurable ?_)
      exact (hc₁.comp (continuous_snd.add continuous_fst)).mul (hc₂.comp continuous_fst)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hbound : ∃ C, ∀ v, ‖f₁ v‖ ≤ C := by
        refine ⟨|n₁| * ∏ i, (√(2 * Real.pi * w₁ i))⁻¹, fun v => ?_⟩
        rw [hf₁, gaussianDistribution, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
        gcongr with i
        · exact fun i _ => gaussianPDFReal_nonneg _ _ _
        rw [gaussianPDFReal_def]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity)
      obtain ⟨C, hC⟩ := hbound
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

namespace Species

variable (a b : Species) (kB : BoltzmannConstant)

/-- For two Maxwellian distributions with the temperatures `T_a` and `T_b` the relative velocity has
a Gaussian distribution with the variance `k_B T_a / m_a + k_B T_b / m_b` for each component. -/
theorem integral_relative_maxwellian {Ta Tb : Temperature} (hTa : 0 < (Ta : ℝ))
    (hTb : 0 < (Tb : ℝ)) {n₁ n₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun v => g v * gaussianDistribution 1 (u₁ - u₂)
      (fun _ => a.velocityVariance kB Ta + b.velocityVariance kB Tb) v) :
    ∫ v', ∫ v, g (v - v') * a.maxwellian kB Ta n₁ u₁ v * b.maxwellian kB Tb n₂ u₂ v' =
      n₁ * n₂ * ∫ v, g v * gaussianDistribution 1 (u₁ - u₂)
        (fun _ => a.velocityVariance kB Ta + b.velocityVariance kB Tb) v := by
  rw [maxwellian_eq_gaussianDistribution, maxwellian_eq_gaussianDistribution]
  exact integral_relative_gaussianDistribution (fun _ => a.velocityVariance_ne_zero kB hTa)
    (fun _ => b.velocityVariance_ne_zero kB hTb) hg hint

/-- The reduced mass `m_a m_b / (m_a + m_b)` of two species. -/
noncomputable def reducedMass : ℝ := a.mass * b.mass / (a.mass + b.mass)

/-- The reduced mass is positive. -/
lemma reducedMass_pos : 0 < a.reducedMass b :=
  div_pos (mul_pos a.mass_pos b.mass_pos) (add_pos a.mass_pos b.mass_pos)

/-- For equal temperatures the sum of the velocity variances is that for the reduced mass. -/
lemma velocityVariance_add (T : Temperature) :
    (a.velocityVariance kB T + b.velocityVariance kB T : ℝ) = kB * T / a.reducedMass b := by
  have ha := a.mass_pos.ne'
  have hb := b.mass_pos.ne'
  have hab := (add_pos a.mass_pos b.mass_pos).ne'
  rw [velocityVariance_coe, velocityVariance_coe, reducedMass]
  field_simp
  ring

/-- For equal temperatures and equal mean velocities the distribution of the relative velocity is
the Maxwellian with the reduced mass. -/
theorem gaussianDistribution_relative_eq {T : Temperature} (hT : 0 < (T : ℝ))
    (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianDistribution 1 0 (fun _ => a.velocityVariance kB T + b.velocityVariance kB T) v =
      relativeMaxwellian (a.reducedMass b) (kB * T) ‖v‖ := by
  have hm := a.reducedMass_pos b
  have hkT : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hw := a.velocityVariance_add b kB T
  set m := a.reducedMass b
  set θ := kB * (T : ℝ)
  have hπ := Real.pi_pos
  simp only [gaussianDistribution, gaussianPDFReal_def, NNReal.coe_add, hw, one_mul]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, relativeMaxwellian]
  congr 1
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← pow_mul, mul_comm 3 2, pow_mul, inv_pow,
      Real.sq_sqrt (by positivity)]
    norm_num
    congr 1
    field_simp
  · congr 1
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    field_simp

/-- For two species with the same temperature and the same mean velocity the integral of the product
of the cross section, the relative speed and the two distributions is `n_a n_b` times the
reactivity. -/
theorem reactionRate_eq_reactivity {T : Temperature} (hT : 0 < (T : ℝ)) (n₁ n₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {σ : ℝ → ℝ} (hσ : Measurable σ)
    (hint : Integrable fun v : EuclideanSpace ℝ (Fin 3) => σ (a.reducedMass b * ‖v‖ ^ 2 / 2) * ‖v‖ *
      relativeMaxwellian (a.reducedMass b) (kB * T) ‖v‖) :
    ∫ v', ∫ v, σ (a.reducedMass b * ‖v - v'‖ ^ 2 / 2) * ‖v - v'‖ *
        a.maxwellian kB T n₁ u v * b.maxwellian kB T n₂ u v' =
      n₁ * n₂ * reactivity σ (a.reducedMass b) (kB * T) := by
  have h := a.integral_relative_maxwellian b kB hT hT (n₁ := n₁) (n₂ := n₂) (u₁ := u) (u₂ := u)
    (g := fun v => σ (a.reducedMass b * ‖v‖ ^ 2 / 2) * ‖v‖)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by simpa only [sub_self, a.gaussianDistribution_relative_eq b kB hT] using hint)
  simp only [sub_self, a.gaussianDistribution_relative_eq b kB hT] at h
  exact h

end Species

end Plasma
