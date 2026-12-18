/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Plasma.KineticTheory.VelocityDistribution.Moments
/-!

# Gaussian velocity distributions

The moments of a Gaussian distribution with three different variances.

## i. Overview

A Gaussian velocity distribution with density `n`, mean velocity `u` and velocity variances `w i`
along the three coordinate axes is `n` times the product of three normal probability densities.
The Maxwellian is the case of three equal variances `k_B T / m`. The bi-Maxwellian, used for
strongly magnetized plasmas, has one variance along the magnetic field and another across it.

This module computes the moments of a Gaussian velocity distribution once for all these cases.

## ii. Key results

- `Plasma.KineticTheory.gaussianDistribution` : The Gaussian velocity distribution.
- `Plasma.KineticTheory.integral_prod_mul_gaussianDistribution` : The moment of a product of
  functions of the velocity components is a product of one-dimensional moments.
- `Plasma.KineticTheory.density_gaussianDistribution`,
  `Plasma.KineticTheory.meanVelocity_gaussianDistribution`,
  `Plasma.KineticTheory.pressureTensor_gaussianDistribution`,
  `Plasma.KineticTheory.heatFlux_gaussianDistribution` : The fluid moments.

## iii. Table of contents

- A. The definition
- B. Moments of products
- C. The fluid moments
- D. Integrability

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

namespace KineticTheory

open MeasureTheory ProbabilityTheory InnerProductSpace VelocityDistribution
open scoped NNReal

/-!

## A. The definition

-/

/-- The Gaussian velocity distribution with density `n`, mean velocity `u` and variance `w i` of the
velocity component along axis `i`. The variances must be positive for this interpretation. If one of
them is zero, then the function is zero everywhere and does not represent a degenerate Gaussian
measure. -/
noncomputable def gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ≥0) :
    VelocityDistribution := fun v => n * ∏ i, gaussianPDFReal (u i) (w i) (v i)

variable {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)} {w : Fin 3 → ℝ≥0}

/-- A Gaussian velocity distribution with nonnegative density is nonnegative. -/
lemma gaussianDistribution_nonneg (hn : 0 ≤ n) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gaussianDistribution n u w v :=
  mul_nonneg hn (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)

/-!

## B. Moments of products

-/

/-- The moment of a product of functions of the velocity components is `n` times the product of the
corresponding expectations for the one-dimensional normal distributions. -/
lemma integral_prod_mul_gaussianDistribution (hw : ∀ i, w i ≠ 0) (g : Fin 3 → ℝ → ℝ) :
    ∫ v, (∏ i, g i (v i)) * gaussianDistribution n u w v =
      n * ∏ i, ∫ x, g i x ∂(gaussianReal (u i) (w i)) := by
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : (∏ i, g i (v i)) * gaussianDistribution n u w v =
      n * ∏ i, gaussianPDFReal (u i) (w i) (v i) * g i (v i) := by
    rw [gaussianDistribution, Finset.prod_mul_distrib]
    ring
  simp only [h1, integral_const_mul]
  congr 1
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun x : Fin 3 → ℝ => ∏ i, gaussianPDFReal (u i) (w i) (x i) * g i (x i)),
    integral_fintype_prod_volume_eq_prod (fun i x => gaussianPDFReal (u i) (w i) x * g i x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_gaussianReal_eq_integral_smul (hw i)]
  rfl

/-- A product over the three components in which all factors but one are equal to one is that
factor. -/
private lemma prod_update_one (i : Fin 3) (g : ℝ → ℝ) (x : Fin 3 → ℝ) :
    ∏ k, (Function.update (fun _ _ => (1 : ℝ)) i g : Fin 3 → ℝ → ℝ) k (x k) = g (x i) := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The moment of a function of one velocity component. -/
lemma integral_comp_apply_mul_gaussianDistribution (hw : ∀ i, w i ≠ 0) (i : Fin 3) (g : ℝ → ℝ) :
    ∫ v, g (v i) * gaussianDistribution n u w v =
      n * ∫ x, g x ∂(gaussianReal (u i) (w i)) := by
  have h := integral_prod_mul_gaussianDistribution (n := n) (u := u) hw
    (Function.update (fun _ _ => 1) i g)
  simp only [prod_update_one] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The moment of a product of functions of two different velocity components. -/
lemma integral_mul_comp_apply_mul_gaussianDistribution (hw : ∀ i, w i ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (g₁ g₂ : ℝ → ℝ) :
    ∫ v, g₁ (v i) * g₂ (v j) * gaussianDistribution n u w v =
      n * ((∫ x, g₁ x ∂(gaussianReal (u i) (w i))) *
        ∫ x, g₂ x ∂(gaussianReal (u j) (w j))) := by
  have h := integral_prod_mul_gaussianDistribution (n := n) (u := u) hw
    (fun k => if k = i then g₁ else if k = j then g₂ else fun _ => 1)
  have hprod (F : Fin 3 → ℝ) (hF : ∀ k, k ≠ i → k ≠ j → F k = 1) : ∏ k, F k = F i * F j := by
    rw [← Finset.prod_subset (Finset.subset_univ {i, j}) fun k _ hk => ?_,
      Finset.prod_pair hij]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hF k hk.1 hk.2
  have hl (v : EuclideanSpace ℝ (Fin 3)) :=
    hprod (fun k => (if k = i then g₁ else if k = j then g₂ else fun _ => 1) (v k))
      fun k hi hj => by simp [hi, hj]
  have hr := hprod (fun k => ∫ x, (if k = i then g₁ else if k = j then g₂ else fun _ => 1) x
    ∂(gaussianReal (u k) (w k))) fun k hi hj => by simp [hi, hj]
  simp only [hl, hr] at h
  simpa [hij.symm] using h

/-!

## C. The fluid moments

-/

/-- The density of a Gaussian velocity distribution is the parameter `n`. -/
lemma density_gaussianDistribution (hw : ∀ i, w i ≠ 0) :
    density (gaussianDistribution n u w) = n := by
  simpa [density] using integral_comp_apply_mul_gaussianDistribution (n := n) (u := u) hw 0
    (fun _ => 1)

/-- The mean velocity of a Gaussian velocity distribution is the parameter `u`. -/
lemma meanVelocity_gaussianDistribution (hw : ∀ i, w i ≠ 0) (hn : n ≠ 0) :
    meanVelocity (gaussianDistribution n u w) = u := by
  ext i
  rw [meanVelocity_apply, density_gaussianDistribution hw,
    integral_comp_apply_mul_gaussianDistribution hw i (fun x => x), integral_id_gaussianReal,
    mul_div_cancel_left₀ _ hn]

/-- The first moment of a Gaussian measure about its mean is zero. -/
private lemma integral_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) ∂(gaussianReal μ v) = 0 := by
  have h : Integrable (fun x : ℝ => x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  rw [integral_sub h (integrable_const _), integral_id_gaussianReal]
  simp

/-- The second moment of a Gaussian measure about its mean is the variance. -/
private lemma integral_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) * (x - μ) ∂(gaussianReal μ v) = v := by
  have h := variance_id_gaussianReal (μ := μ) (v := v)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa [integral_id_gaussianReal, sq] using h

/-- The pressure tensor of a Gaussian velocity distribution is diagonal with entries
`m n (w i)`. -/
lemma pressureTensor_gaussianDistribution (m : ℝ) (hw : ∀ i, w i ≠ 0) (hn : n ≠ 0) :
    pressureTensor (gaussianDistribution n u w) m =
      Matrix.diagonal fun i => m * n * (w i : ℝ) := by
  ext i j
  rw [pressureTensor_apply, meanVelocity_gaussianDistribution hw hn]
  rcases eq_or_ne i j with rfl | hij
  · rw [integral_comp_apply_mul_gaussianDistribution hw i (fun x => (x - u i) * (x - u i)),
      integral_sub_sq_gaussianReal, Matrix.diagonal_apply_eq, mul_assoc]
  · rw [integral_mul_comp_apply_mul_gaussianDistribution hw hij (fun x => x - u i)
      (fun x => x - u j), integral_sub_gaussianReal, Matrix.diagonal_apply_ne _ hij]
    simp

/-- A Gaussian velocity distribution is symmetric about its mean velocity. -/
lemma gaussianDistribution_sub_eq_add (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianDistribution n u w (u - v) = gaussianDistribution n u w (u + v) := by
  simp [gaussianDistribution, gaussianPDFReal]

/-- The heat flux of a Gaussian velocity distribution vanishes. -/
lemma heatFlux_gaussianDistribution (m : ℝ) (hw : ∀ i, w i ≠ 0) (hn : n ≠ 0) :
    heatFlux (gaussianDistribution n u w) m = 0 := by
  refine heatFlux_eq_zero_of_symmetric m fun v => ?_
  rw [meanVelocity_gaussianDistribution hw hn, gaussianDistribution_sub_eq_add]

/-!

## D. Integrability

-/

/-- A product of functions of the velocity components is integrable against a Gaussian velocity
distribution if each factor is integrable for the corresponding normal distribution. -/
lemma integrable_prod_mul_gaussianDistribution (hw : ∀ i, w i ≠ 0) {g : Fin 3 → ℝ → ℝ}
    (hg : ∀ i, Integrable (g i) (gaussianReal (u i) (w i))) :
    Integrable fun v => (∏ i, g i (v i)) * gaussianDistribution n u w v := by
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : (∏ i, g i (v i)) * gaussianDistribution n u w v =
      n * ∏ i, gaussianPDFReal (u i) (w i) (v i) * g i (v i) := by
    rw [gaussianDistribution, Finset.prod_mul_distrib]
    ring
  have hpdf (i : Fin 3) : Integrable fun x => gaussianPDFReal (u i) (w i) x * g i x := by
    have h := hg i
    rw [gaussianReal_of_var_ne_zero _ (hw i), integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  simp only [h1]
  exact (((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr
      (Integrable.fintype_prod hpdf)).const_mul n

/-- A Gaussian velocity distribution is integrable. -/
lemma integrable_gaussianDistribution (hw : ∀ i, w i ≠ 0) :
    Integrable (gaussianDistribution n u w) := by
  simpa using integrable_prod_mul_gaussianDistribution (n := n) (u := u) (g := fun _ _ => 1) hw
    fun i => integrable_const _

/-- The kinetic energy of a Gaussian velocity distribution is finite. -/
lemma integrable_norm_sq_mul_gaussianDistribution (hw : ∀ i, w i ≠ 0) :
    Integrable fun v => ‖v‖ ^ 2 * gaussianDistribution n u w v := by
  have h (i : Fin 3) : Integrable fun v => v i ^ 2 * gaussianDistribution n u w v := by
    have hi := integrable_prod_mul_gaussianDistribution (n := n) (u := u)
      (g := Function.update (fun _ _ => 1) i fun x => x ^ 2) hw fun k => ?_
    · simpa only [prod_update_one] using hi
    · rcases eq_or_ne k i with rfl | hk
      · simpa using (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
      · simp [hk]
  have hsum := ((h 0).add (h 1)).add (h 2)
  refine hsum.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

end KineticTheory

end Plasma
