/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!

# The tensor of the Landau collision operator

The projection across the relative velocity, divided by the relative speed.

## i. Overview

In a small-angle Coulomb collision the relative velocity `g` changes by a small vector perpendicular
to `g`. The average of the square of this change is proportional to the tensor
`U(g) = (I - ĝ ĝ) / |g|`, where `ĝ` is the direction of `g`. The tensor is the Hessian of the length
`|g|`. It is even in `g`, symmetric and positive semidefinite, and it annihilates exactly the
multiples of `g`.

The tensor is unbounded at `g = 0`, with a norm of at most `1 / |g|`. In dimension at least two it
is locally integrable. Its value at `g = 0` therefore has no influence on integrals.

## ii. Key results

- `Plasma.landauTensor` : The tensor as a linear map.
- `Plasma.hasFDerivAt_norm_gradient` : The tensor is the Hessian of the length.
- `Plasma.inner_landauTensor_self` : The quadratic form of the tensor.
- `Plasma.landauTensor_apply_eq_zero_iff` : The kernel of the tensor.
- `Plasma.locallyIntegrable_landauTensor` : The tensor is locally integrable.

## iii. Table of contents

- A. Algebraic properties
- B. The Hessian of the length
- C. Integrability

## iv. References

* L. Landau, Kinetic equation for the Coulomb effect. [ref: landau_1936]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open InnerProductSpace MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!

## A. Algebraic properties

-/

/-- The tensor `(I - ĝ ĝ) / |g|` as a linear map. The value at `g = 0` is zero. -/
noncomputable def landauTensor (g : E) : E →L[ℝ] E :=
  ‖g‖⁻¹ • (ContinuousLinearMap.id ℝ E - (‖g‖ ^ 2)⁻¹ • (innerSL ℝ g).smulRight g)

/-- The tensor applied to a vector. -/
lemma landauTensor_apply (g w : E) :
    landauTensor g w = ‖g‖⁻¹ • (w - (⟪g, w⟫_ℝ / ‖g‖ ^ 2) • g) := by
  simp [landauTensor, smul_smul, div_eq_inv_mul]

/-- The value at `g = 0` is zero by convention. -/
@[simp]
lemma landauTensor_zero : landauTensor (0 : E) = 0 := by
  simp [landauTensor]

/-- The tensor is an even function of the relative velocity. -/
@[simp]
lemma landauTensor_neg (g : E) : landauTensor (-g) = landauTensor g := by
  ext w
  simp [landauTensor_apply, neg_div]

/-- The tensor annihilates the relative velocity. -/
@[simp]
lemma landauTensor_apply_self (g : E) : landauTensor g g = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [landauTensor_apply, real_inner_self_eq_norm_sq, div_self (by simpa using hg)]
    simp

/-- The tensor is symmetric. -/
lemma inner_landauTensor_left (g v w : E) :
    ⟪landauTensor g v, w⟫_ℝ = ⟪v, landauTensor g w⟫_ℝ := by
  simp only [landauTensor_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_comm g v]
  ring

/-- The values of the tensor are perpendicular to the relative velocity. -/
lemma inner_self_landauTensor (g w : E) : ⟪g, landauTensor g w⟫_ℝ = 0 := by
  rw [← inner_landauTensor_left, landauTensor_apply_self, inner_zero_left]

/-- The quadratic form of the tensor is the squared length of the component of `w` perpendicular to
`g`, divided by `|g|`. -/
lemma inner_landauTensor_self (g w : E) :
    ⟪w, landauTensor g w⟫_ℝ = ‖g‖⁻¹ * ‖w - (⟪g, w⟫_ℝ / ‖g‖ ^ 2) • g‖ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hg' : ‖g‖ ≠ 0 := by simpa using hg
    rw [landauTensor_apply, real_inner_smul_right, norm_sub_sq_real, inner_sub_right,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_self_eq_norm_sq, real_inner_comm g w]
    field_simp
    ring

/-- The tensor is positive semidefinite. -/
lemma inner_landauTensor_nonneg (g w : E) : 0 ≤ ⟪w, landauTensor g w⟫_ℝ := by
  rw [inner_landauTensor_self]
  positivity

/-- The kernel of the tensor consists of the multiples of the relative velocity. -/
lemma landauTensor_apply_eq_zero_iff {g : E} (hg : g ≠ 0) (w : E) :
    landauTensor g w = 0 ↔ w ∈ Submodule.span ℝ {g} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    rw [landauTensor_apply, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_iff_right hg,
      sub_eq_zero] at h
    exact ⟨_, h.symm⟩
  · rintro ⟨a, rfl⟩
    simp

/-- The quadratic form of the tensor vanishes exactly at the multiples of the relative velocity. -/
lemma inner_landauTensor_eq_zero_iff {g : E} (hg : g ≠ 0) (w : E) :
    ⟪w, landauTensor g w⟫_ℝ = 0 ↔ w ∈ Submodule.span ℝ {g} := by
  rw [← landauTensor_apply_eq_zero_iff hg, inner_landauTensor_self, landauTensor_apply, mul_eq_zero,
    smul_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- The tensor does not increase lengths by more than the factor `1 / |g|`. -/
lemma norm_landauTensor_le (g : E) : ‖landauTensor g‖ ≤ ‖g‖⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hg' : ‖g‖ ≠ 0 := by simpa using hg
  rw [landauTensor_apply, norm_smul, norm_inv, norm_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm g w]
  have h : ⟪g, w⟫_ℝ / ‖g‖ ^ 2 * ⟪g, w⟫_ℝ = (⟪g, w⟫_ℝ / ‖g‖) ^ 2 := by
    field_simp
  have h2 : (⟪g, w⟫_ℝ / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 = (⟪g, w⟫_ℝ / ‖g‖) ^ 2 := by
    field_simp
  rw [h, h2]
  nlinarith [sq_nonneg (⟪g, w⟫_ℝ / ‖g‖)]

/-!

## B. The Hessian of the length

-/

/-- The gradient of the length `|g|` is the direction `g / |g|`. -/
lemma hasFDerivAt_norm {g : E} (hg : g ≠ 0) :
    HasFDerivAt (fun g : E => ‖g‖) (innerSL ℝ (‖g‖⁻¹ • g)) g := by
  have hg' : ‖g‖ ^ 2 ≠ 0 := by simpa using hg
  have h := (hasStrictFDerivAt_norm_sq g).hasFDerivAt.sqrt hg'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  have : ‖g‖ ≠ 0 := by simpa using hg
  simp only [one_div, mul_inv_rev, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, map_smul]
  field_simp

/-- The derivative of the gradient `g / |g|` of the length is the tensor `(I - ĝ ĝ) / |g|`. -/
lemma hasFDerivAt_norm_gradient {g : E} (hg : g ≠ 0) :
    HasFDerivAt (fun g : E => ‖g‖⁻¹ • g) (landauTensor g) g := by
  have hg' : ‖g‖ ≠ 0 := by simpa using hg
  have h1 : HasFDerivAt (fun g : E => ‖g‖⁻¹) (-(‖g‖ ^ 2)⁻¹ • innerSL ℝ (‖g‖⁻¹ • g)) g :=
    (hasDerivAt_inv hg').comp_hasFDerivAt g (hasFDerivAt_norm hg)
  refine (h1.fun_smul (hasFDerivAt_id g)).congr_fderiv ?_
  ext w
  simp only [landauTensor_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul, smul_sub, smul_smul, id]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-!

## C. Integrability

-/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension at least two the function `1 / |g|` is integrable on each ball around the
origin. -/
lemma integrableOn_norm_inv (hE : 2 ≤ Module.finrank ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (R : ℝ) : IntegrableOn (fun g : E => ‖g‖⁻¹) (ball 0 R) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 : (ball (0 : E) R).indicator (fun g : E => ‖g‖⁻¹) =
      fun g => (Iio R).indicator (fun r => r⁻¹) ‖g‖ := by
    funext g
    simp [indicator]
  rw [← integrable_indicator_iff measurableSet_ball, h1, integrable_fun_norm_addHaar]
  have h2 : (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • (Iio R).indicator (fun r => r⁻¹) r) =
      (Iio R).indicator fun r => r ^ (Module.finrank ℝ E - 1) * r⁻¹ := by
    funext r
    by_cases hr : r ∈ Iio R <;> simp [hr]
  rw [h2, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have h3 : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 2)) (Iio R ∩ Ioi 0) := by
    refine (Continuous.integrableOn_Icc (a := 0) (b := R) (by fun_prop)).mono_set ?_
    exact fun r hr => ⟨le_of_lt hr.2, le_of_lt hr.1⟩
  refine h3.congr_fun (fun r hr => ?_) (measurableSet_Iio.inter measurableSet_Ioi)
  have hr' : r ≠ 0 := ne_of_gt hr.2
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 2 := ⟨_, (Nat.sub_add_cancel hE).symm⟩
  simp only [hn, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  field_simp
  ring

/-- In dimension at least two the tensor is locally integrable. -/
lemma locallyIntegrable_landauTensor (hE : 2 ≤ Module.finrank ℝ E) (μ : Measure E)
    [μ.IsAddHaarMeasure] : LocallyIntegrable (landauTensor : E → E →L[ℝ] E) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hcont : ContinuousOn (landauTensor : E → E →L[ℝ] E) {0}ᶜ := by
    unfold landauTensor
    have h1 : ContinuousOn (fun g : E => ‖g‖⁻¹) {0}ᶜ :=
      continuous_norm.continuousOn.inv₀ fun g hg => by simpa using hg
    have h2 : ContinuousOn (fun g : E => (‖g‖ ^ 2)⁻¹) {0}ᶜ :=
      (continuous_norm.pow 2).continuousOn.inv₀ fun g hg => by simpa using hg
    have h3 : Continuous fun g : E => (innerSL ℝ g).smulRight g := by fun_prop
    exact h1.smul (continuousOn_const.sub (h2.smul h3.continuousOn))
  have hmeas : AEStronglyMeasurable (landauTensor : E → E →L[ℝ] E) μ := by
    have h := hcont.aestronglyMeasurable (μ := μ) (measurableSet_singleton 0).compl
    rwa [Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])] at h
  intro g
  refine ⟨ball 0 (‖g‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  exact (integrableOn_norm_inv hE μ (‖g‖ + 1)).mono' hmeas.restrict
    (Filter.Eventually.of_forall norm_landauTensor_le)

/-- A change of the value at `g = 0` does not change integrals that contain the tensor. -/
lemma integral_landauTensor_update [DecidableEq E] [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → (E →L[ℝ] E) → F) (U₀ : E →L[ℝ] E) :
    ∫ g, φ g (Function.update landauTensor 0 U₀ g) ∂μ = ∫ g, φ g (landauTensor g) ∂μ := by
  refine integral_congr_ae ?_
  have h : ∀ᵐ g ∂μ, g ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with g hg
  rw [Function.update_of_ne hg]

end Plasma
