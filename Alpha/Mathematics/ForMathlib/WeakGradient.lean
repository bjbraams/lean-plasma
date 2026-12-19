/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
/-!

# Weak gradients and parallel increments

The uniqueness of weak gradients and their convolution with smooth functions.

## i. Overview

A locally integrable function `h` on a Euclidean space has the weak gradient `G` if
`∫ h Dφ(x) w = -∫ φ ⟪G, w⟫` for all smooth functions `φ` with compact support and all vectors `w`.
The convolution of `h` with such a function `φ` is then smooth and has the gradient `φ ⋆ G`.

Let `G₁` and `G₂` be locally integrable vector fields for which `G₁ v - G₂ w` is a multiple of
`v - w` for almost all pairs `(v, w)`. The vector `v - w` does not change if `v` and `w` are
translated by the same vector. Therefore the convolutions `φ ⋆ G₁` and `φ ⋆ G₂` have the same
property for all pairs.

## ii. Key results

- `HasWeakGradient` : The definition.
- `HasWeakGradient.of_contDiff` : A continuously differentiable function has a weak gradient.
- `HasWeakGradient.ae_eq` : The weak gradient is unique almost everywhere.
- `HasWeakGradient.gradient_convolution` : The gradient of a convolution.
- `exists_smul_convolution_sub` : Convolutions of vector fields with parallel increments.

## iii. Table of contents

- A. Weak gradients

## iv. References

* None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Convolution

/-!

## A. Weak gradients

-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The locally integrable function `h` has the locally integrable weak gradient `G`. -/
structure HasWeakGradient (h : E → ℝ) (G : E → E) (μ : Measure E) : Prop where
  /-- The function `h` is locally integrable. -/
  locallyIntegrable : LocallyIntegrable h μ
  /-- The weak gradient `G` is locally integrable. -/
  locallyIntegrable_gradient : LocallyIntegrable G μ
  /-- The integration by parts `∫ h ∂_w φ dμ = -∫ φ ⟪G, w⟫ dμ` for every smooth test function `φ`
  with compact support and every direction `w`. -/
  integral_eq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w,
    ∫ x, h x * fderiv ℝ φ x w ∂μ = -∫ x, φ x * ⟪G x, w⟫_ℝ ∂μ

namespace HasWeakGradient

/-- A continuously differentiable function has its gradient as a weak gradient. -/
lemma of_contDiff [μ.IsAddHaarMeasure] {h : E → ℝ} (hh : ContDiff ℝ 1 h) :
    HasWeakGradient h (gradient h) μ := by
  have hg : Continuous (gradient h) :=
    (toDual ℝ E).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)
  refine ⟨hh.continuous.locallyIntegrable, hg.locallyIntegrable, fun φ hφ hc w => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hd (x : E) : fderiv ℝ h x w = ⟪gradient h x, w⟫_ℝ := by
    rw [gradient, toDual_symm_apply]
  have hcd : Continuous fun x => fderiv ℝ h x w :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcφ : Continuous fun x => fderiv ℝ φ x w :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hcd.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hh.continuous.mul hcφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w).mul_left)
    ((hh.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hh.differentiable one_ne_zero x) fun x _ => hφ1.differentiable one_ne_zero x]
  simp only [hd, mul_comm]

/-- Functions that are equal almost everywhere have weak gradients that are equal almost
everywhere. -/
lemma ae_eq {h₁ h₂ : E → ℝ} {G₁ G₂ : E → E} (H₁ : HasWeakGradient h₁ G₁ μ)
    (H₂ : HasWeakGradient h₂ G₂ μ) (he : h₁ =ᵐ[μ] h₂) : G₁ =ᵐ[μ] G₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq H₁.locallyIntegrable_gradient
    H₂.locallyIntegrable_gradient fun φ hφ hc => ext_inner_right ℝ fun w => ?_
  have hi {G : E → E} (hG : LocallyIntegrable G μ) : Integrable (fun x => φ x • G x) μ :=
    hG.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have key {G : E → E} (hG : LocallyIntegrable G μ) :
      ⟪∫ x, φ x • G x ∂μ, w⟫_ℝ = ∫ x, φ x * ⟪G x, w⟫_ℝ ∂μ := by
    rw [real_inner_comm, ← integral_inner (hi hG)]
    simp only [real_inner_smul_right, real_inner_comm w]
  rw [key H₁.locallyIntegrable_gradient, key H₂.locallyIntegrable_gradient, ← neg_inj,
    ← H₁.integral_eq φ hφ hc, ← H₂.integral_eq φ hφ hc]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]

/-- The gradient of the convolution of a function with a smooth function with compact support is the
convolution of the weak gradient. -/
lemma gradient_convolution [μ.IsAddHaarMeasure] {h : E → ℝ} {G : E → E}
    (H : HasWeakGradient h G μ) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (x : E) : gradient (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ1
    H.locallyIntegrable x
  refine ext_inner_right ℝ fun w => ?_
  have hex := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E)
      (hφ1.continuous_fderiv one_ne_zero) H.locallyIntegrable x
  have hex' := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    hφ.continuous H.locallyIntegrable_gradient x
  have h2 : ⟪gradient (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) x, w⟫_ℝ =
      ∫ y, h y * fderiv ℝ φ (x - y) w ∂μ := by
    rw [gradient, toDual_symm_apply, h1.fderiv, convolution_def,
      ContinuousLinearMap.integral_apply hex,
      ← integral_sub_left_eq_self (fun y => h y * fderiv ℝ φ (x - y) w) μ x]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [ContinuousLinearMap.precompL_apply, mul_comm]
  have h3 : ⟪(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) x, w⟫_ℝ =
      ∫ y, φ (x - y) * ⟪G y, w⟫_ℝ ∂μ := by
    rw [convolution_def, real_inner_comm, ← integral_inner hex',
      ← integral_sub_left_eq_self (fun y => φ (x - y) * ⟪G y, w⟫_ℝ) μ x]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [real_inner_smul_right, real_inner_comm w]
  have h4 := H.integral_eq (fun y => φ (x - y)) (hφ.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x)) w
  have h5 (y : E) : fderiv ℝ (fun y => φ (x - y)) y w = -(fderiv ℝ φ (x - y) w) := by
    have h6 : HasFDerivAt (fun y => φ (x - y)) _ y :=
      HasFDerivAt.comp (f := fun y => x - y) y (hφ1.differentiable one_ne_zero (x - y)).hasFDerivAt
        ((hasFDerivAt_id y).const_sub x)
    rw [h6.fderiv]
    simp
  simp only [h5, mul_neg, integral_neg, neg_inj] at h4
  rw [h2, h3, h4]

end HasWeakGradient

/-- The linear map `D ↦ |x|² D - ⟪x, D⟫ x`. Its kernel consists of the multiples of `x`. -/
private noncomputable def parallelDefect (x : E) : E →L[ℝ] E :=
  ‖x‖ ^ 2 • ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The vector `‖x‖² D - ⟪x, D⟫ x`, which is zero if `D` is parallel to `x`. -/
private lemma parallelDefect_apply (x D : E) :
    parallelDefect x D = ‖x‖ ^ 2 • D - ⟪x, D⟫_ℝ • x := by
  simp [parallelDefect]

/-- Let `G₁ v - G₂ w` be a multiple of `v - w` for almost all pairs `(v, w)`. Then the convolutions
of the two vector fields with a continuous function with compact support have this property for all
pairs of different vectors. -/
lemma exists_smul_convolution_sub [μ.IsAddHaarMeasure] {G₁ G₂ : E → E}
    (h₁ : LocallyIntegrable G₁ μ) (h₂ : LocallyIntegrable G₂ μ)
    (h : ∀ᵐ p ∂μ.prod μ, ∃ k : ℝ, G₁ p.1 - G₂ p.2 = k • (p.1 - p.2)) {φ : E → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {v w : E} (hvw : v ≠ w) :
    ∃ k : ℝ, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G₁) v -
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G₂) w = k • (v - w) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp h)
  have hrel (p : E × E) (hp : p ∉ N) : ∃ k : ℝ, G₁ p.1 - G₂ p.2 = k • (p.1 - p.2) := by
    by_contra h0
    exact hp (hN h0)
  have hshift (t : E) : ∀ᵐ p ∂μ.prod μ, (p.1 - t, p.2 - t) ∉ N :=
    (measurePreserving_sub_right (μ.prod μ) (t, t)).quasiMeasurePreserving.ae
      (compl_mem_ae_iff.mpr hN0)
  have hmeas : MeasurableSet {q : E × E × E | (q.2.1 - q.1, q.2.2 - q.1) ∉ N} :=
    (by fun_prop : Measurable fun q : E × E × E => (q.2.1 - q.1, q.2.2 - q.1)) hNm.compl
  have hae := (Measure.ae_ae_comm (μ := μ) (ν := μ.prod μ)
    (p := fun t p => (p.1 - t, p.2 - t) ∉ N) hmeas).mp (.of_forall hshift)
  set F₁ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G₁
  set F₂ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G₂
  have hzero : (fun p : E × E => parallelDefect (p.1 - p.2) (F₁ p.1 - F₂ p.2)) =ᵐ[μ.prod μ]
      fun _ => 0 := by
    filter_upwards [hae] with p hp
    have i1 := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
      hφ h₁ p.1
    have i2 := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
      hφ h₂ p.2
    simp only [F₁, F₂, convolution_def]
    rw [← integral_sub i1 i2]
    refine (ContinuousLinearMap.integral_comp_comm _ (i1.sub i2)).symm.trans ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp] with t ht
    obtain ⟨k, hk⟩ := hrel _ ht
    dsimp only at hk
    simp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply, Pi.sub_apply]
    rw [← smul_sub, hk, sub_sub_sub_cancel_right, parallelDefect_apply, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    module
  have c1 : Continuous F₁ := hc.continuous_convolution_left _ hφ h₁
  have c2 : Continuous F₂ := hc.continuous_convolution_left _ hφ h₂
  have hcont : Continuous fun p : E × E => parallelDefect (p.1 - p.2) (F₁ p.1 - F₂ p.2) := by
    simp only [parallelDefect_apply]
    fun_prop
  have h3 := congrFun ((hcont.ae_eq_iff_eq (μ.prod μ) continuous_const).mp hzero) (v, w)
  rw [parallelDefect_apply, sub_eq_zero] at h3
  have hne : ‖v - w‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hvw
  refine ⟨(‖v - w‖ ^ 2)⁻¹ * ⟪v - w, F₁ v - F₂ w⟫_ℝ, ?_⟩
  rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hne, one_smul]
