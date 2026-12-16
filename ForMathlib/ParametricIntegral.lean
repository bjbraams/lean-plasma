/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
/-!

# Differentiation of integrals of functions with compact support

The derivative of an integral with respect to a parameter.

## i. Overview

For a continuously differentiable function `F` of a parameter `p` and a variable `v` that vanishes
for `v` outside a fixed compact set, the integral over `v` is differentiable in `p` and its
derivative is the integral of the derivative.

## ii. Key results

- `hasFDerivAt_setIntegral_of_contDiff` : The derivative of the integral over a compact set.
- `hasFDerivAt_integral_of_contDiff_of_isCompact` : The derivative of the integral.
- `contDiff_integral_of_contDiff_of_isCompact` : The integral is continuously differentiable.
- `fderiv_integral_apply_of_contDiff_of_isCompact` : The derivative of the integral in a given
  direction.

## iii. Table of contents

- A. Differentiation under the integral

## iv. References

* None.
-/

public section

open MeasureTheory Set

/-!

## A. Differentiation under the integral

-/

variable {H V E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure V} [IsFiniteMeasureOnCompacts μ]

/-- The integral of a continuously differentiable function `F (p, v)` over `v` in a compact set is
differentiable in the parameter `p`. -/
lemma hasFDerivAt_setIntegral_of_contDiff {F : H × V → E} (hF : ContDiff ℝ 1 F) {K : Set V}
    (hK : IsCompact K) (p₀ : H) :
    HasFDerivAt (fun p => ∫ v in K, F (p, v) ∂μ)
      (∫ v in K, (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) ∂μ) p₀ := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  set F' : H → V → H →L[ℝ] E :=
    fun p v => (fderiv ℝ F (p, v)).comp (ContinuousLinearMap.inl ℝ H V)
  have hder (p : H) (v : V) : HasFDerivAt (fun p => F (p, v)) (F' p v) p :=
    HasFDerivAt.comp (f := fun p => (p, v)) p
      (hF.differentiable one_ne_zero (p, v)).hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const v p))
  have hcont : Continuous fun q : H × V => F' q.1 q.2 :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ 1).prod hK).exists_bound_of_continuousOn
    hcont.continuousOn
  have hFc (p : H) : Continuous fun v => F (p, v) := hF.continuous.comp (by fun_prop)
  have hmem : ∀ᵐ v ∂μ.restrict K, v ∈ K := ae_restrict_mem hK.measurableSet
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
    (bound := fun _ => C) (Metric.closedBall_mem_nhds p₀ one_pos)
    (Filter.Eventually.of_forall fun p => (hFc p).aestronglyMeasurable)
    ((hFc p₀).continuousOn.integrableOn_compact hK)
    (hcont.comp (by fun_prop : Continuous fun v : V => (p₀, v))).aestronglyMeasurable
    (hmem.mono fun v hv p hp => hC (p, v) ⟨hp, hv⟩) (integrableOn_const hK.measure_lt_top.ne)
    (Filter.Eventually.of_forall fun v p _ => hder p v)

/-- The integral of a continuously differentiable function `F (p, v)` over `v` in a compact set is
continuously differentiable in the parameter `p`. -/
lemma contDiff_setIntegral_of_contDiff {F : H × V → E} (hF : ContDiff ℝ 1 F) {K : Set V}
    (hK : IsCompact K) : ContDiff ℝ 1 fun p => ∫ v in K, F (p, v) ∂μ := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, ?_, fun p => hasFDerivAt_setIntegral_of_contDiff hF hK p⟩
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have h := continuous_parametric_integral_of_continuous (μ := μ.restrict K)
    (f := fun p v => (fderiv ℝ F (p, v)).comp (ContinuousLinearMap.inl ℝ H V))
    ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const) hK
  rwa [Measure.restrict_restrict hK.measurableSet, inter_self] at h

/-- The integral of a continuously differentiable function `F (p, v)` over `v` is differentiable in
the parameter `p` if `F (p, v)` vanishes for all `v` outside a compact set that does not depend on
`p`. -/
lemma hasFDerivAt_integral_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : Set V} (hK : IsCompact K) (hsupp : ∀ p, ∀ v ∉ K, F (p, v) = 0) (p₀ : H) :
    HasFDerivAt (fun p => ∫ v, F (p, v) ∂μ)
      (∫ v, (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) ∂μ) p₀ := by
  have hzero (v : V) (hv : v ∉ K) :
      (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) = 0 := by
    have h : (fun p => F (p, v)) = fun _ => 0 := funext fun p => hsupp p v hv
    have h' : HasFDerivAt (fun p => F (p, v)) _ p₀ :=
      HasFDerivAt.comp (f := fun p => (p, v)) p₀
        (hF.differentiable one_ne_zero (p₀, v)).hasFDerivAt
        ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const v p₀))
    rw [h] at h'
    exact h'.unique (hasFDerivAt_const 0 p₀)
  have h := hasFDerivAt_setIntegral_of_contDiff (μ := μ) hF hK p₀
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at h
  simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hsupp _ v hv] using h

/-- The integral of a continuously differentiable function `F (p, v)` over `v` is continuously
differentiable in the parameter `p` if `F (p, v)` vanishes for all `v` outside a compact set that
does not depend on `p`. -/
lemma contDiff_integral_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : Set V} (hK : IsCompact K) (hsupp : ∀ p, ∀ v ∉ K, F (p, v) = 0) :
    ContDiff ℝ 1 fun p => ∫ v, F (p, v) ∂μ := by
  simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hsupp _ v hv] using
    contDiff_setIntegral_of_contDiff (μ := μ) hF hK

omit [FiniteDimensional ℝ H] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
/-- The derivative of a continuously differentiable function `F (p, v)` with respect to the
parameter `p` in a fixed direction is continuous in `v`. -/
lemma continuous_fderiv_parameter_apply {F : H × V → E} (hF : ContDiff ℝ 1 F) (p₀ w : H) :
    Continuous fun v => fderiv ℝ (fun p => F (p, v)) p₀ w := by
  have h (v : V) : fderiv ℝ (fun p => F (p, v)) p₀ w = fderiv ℝ F (p₀, v) (w, 0) := by
    have hd : HasFDerivAt (fun p => F (p, v))
        ((fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V)) p₀ :=
      HasFDerivAt.comp (f := fun p => (p, v)) p₀
        (hF.differentiable one_ne_zero (p₀, v)).hasFDerivAt
        ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const v p₀))
    rw [hd.fderiv]
    rfl
  simp only [h]
  exact ((hF.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun v : V => (p₀, v)))
    |>.clm_apply continuous_const

omit [FiniteDimensional ℝ H] [SecondCountableTopology V] in
/-- Under the hypotheses of `hasFDerivAt_integral_of_contDiff_of_isCompact` the derivative of
`F (p, v)` with respect to the parameter in a fixed direction is integrable in `v`. -/
lemma integrable_fderiv_parameter_apply {F : H × V → E} (hF : ContDiff ℝ 1 F) {K : Set V}
    (hK : IsCompact K) (hsupp : ∀ p, ∀ v ∉ K, F (p, v) = 0) (p₀ w : H) :
    Integrable (fun v => fderiv ℝ (fun p => F (p, v)) p₀ w) μ := by
  refine (continuous_fderiv_parameter_apply hF p₀ w).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun v hv => ?_)
  have h : (fun p => F (p, v)) = fun _ => 0 := funext fun p => hsupp p v hv
  rw [h]
  simp

/-- Under the hypotheses of `hasFDerivAt_integral_of_contDiff_of_isCompact` the derivative of the
integral in a given direction is the integral of the derivative in that direction. -/
lemma fderiv_integral_apply_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : Set V} (hK : IsCompact K) (hsupp : ∀ p, ∀ v ∉ K, F (p, v) = 0) (p₀ w : H) :
    fderiv ℝ (fun p => ∫ v, F (p, v) ∂μ) p₀ w = ∫ v, fderiv ℝ (fun p => F (p, v)) p₀ w ∂μ := by
  have hd (v : V) : HasFDerivAt (fun p => F (p, v))
      ((fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V)) p₀ :=
    HasFDerivAt.comp (f := fun p => (p, v)) p₀
      (hF.differentiable one_ne_zero (p₀, v)).hasFDerivAt
      ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const v p₀))
  have hcont : Continuous fun v => (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) :=
    ((hF.continuous_fderiv one_ne_zero).comp
      (by fun_prop : Continuous fun v : V => (p₀, v))).clm_comp continuous_const
  have hint : Integrable (fun v => (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun v hv => by
      have h : (fun p => F (p, v)) = fun _ => 0 := funext fun p => hsupp p v hv
      have h' := hd v
      rw [h] at h'
      exact h'.unique (hasFDerivAt_const 0 p₀))
  rw [(hasFDerivAt_integral_of_contDiff_of_isCompact hF hK hsupp p₀).fderiv,
    ContinuousLinearMap.integral_apply hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => by simp only [(hd v).fderiv])
