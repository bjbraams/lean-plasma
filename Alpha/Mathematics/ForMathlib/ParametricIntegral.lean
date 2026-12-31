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

open MeasureTheory Set Topology

/-!

## A. Differentiation under the integral

-/

variable {H V E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure V} [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ H] [SecondCountableTopology V] in
/-- The integral of a continuously differentiable function `F (p, v)` over `v` in a compact set is
differentiable in the parameter `p`. This is Mathlib's `hasFDerivAt_integral_of_contDiffOn` with the
derivative written as a partial derivative of `F`. -/
lemma hasFDerivAt_setIntegral_of_contDiff {F : H × V → E} (hF : ContDiff ℝ 1 F) {K : Set V}
    (hK : IsCompact K) (p₀ : H) :
    HasFDerivAt (fun p => ∫ v in K, F (p, v) ∂μ)
      (∫ v in K, (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) ∂μ) p₀ := by
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := μ) (f := fun p v => F (p, v))
    (x₀ := p₀) Filter.univ_mem hK hK.measure_lt_top.ne subset_rfl hF.contDiffOn
  refine h.congr_fderiv (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  have hd : HasFDerivAt (fun p => F (p, v))
      ((fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V)) p₀ :=
    HasFDerivAt.comp (f := fun p => (p, v)) p₀ (hF.differentiable one_ne_zero (p₀, v)).hasFDerivAt
      ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const v p₀))
  exact hd.fderiv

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

omit [FiniteDimensional ℝ H] [SecondCountableTopology V] in
/-- The integral of a continuously differentiable function `F (p, v)` over `v` is differentiable in
the parameter at `p₀` if there is a compact set such that `F (p, v)` vanishes for all `p` near `p₀`
and all `v` outside this set. -/
lemma hasFDerivAt_integral_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : Set V} (hK : IsCompact K) {p₀ : H} (hsupp : ∀ᶠ p in 𝓝 p₀, ∀ v ∉ K, F (p, v) = 0) :
    HasFDerivAt (fun p => ∫ v, F (p, v) ∂μ)
      (∫ v, (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) ∂μ) p₀ := by
  have hzero (v : V) (hv : v ∉ K) :
      (fderiv ℝ F (p₀, v)).comp (ContinuousLinearMap.inl ℝ H V) = 0 := by
    have h : (fun p => F (p, v)) =ᶠ[𝓝 p₀] fun _ => 0 := hsupp.mono fun p hp => hp v hv
    have h' : HasFDerivAt (fun p => F (p, v)) _ p₀ :=
      HasFDerivAt.comp (f := fun p => (p, v)) p₀
        (hF.differentiable one_ne_zero (p₀, v)).hasFDerivAt
        ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const v p₀))
    exact h'.unique ((hasFDerivAt_const 0 p₀).congr_of_eventuallyEq h)
  have h := hasFDerivAt_setIntegral_of_contDiff (μ := μ) hF hK p₀
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at h
  exact h.congr_of_eventuallyEq (hsupp.mono fun p hp =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hp).symm)

/-- The integral of a continuously differentiable function `F (p, v)` over `v` is continuously
differentiable in the parameter `p` if there is a compact set near every `p₀` such that `F (p, v)`
vanishes for all `p` near `p₀` and all `v` outside this set. -/
lemma contDiff_integral_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : H → Set V} (hK : ∀ p₀, IsCompact (K p₀))
    (hsupp : ∀ p₀, ∀ᶠ p in 𝓝 p₀, ∀ v ∉ K p₀, F (p, v) = 0) :
    ContDiff ℝ 1 fun p => ∫ v, F (p, v) ∂μ :=
  contDiff_iff_contDiffAt.mpr fun p₀ =>
    (contDiff_setIntegral_of_contDiff (μ := μ) hF (hK p₀)).contDiffAt.congr_of_eventuallyEq
      ((hsupp p₀).mono fun _ hp => (setIntegral_eq_integral_of_forall_compl_eq_zero hp).symm)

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
    (hK : IsCompact K) {p₀ : H} (hsupp : ∀ᶠ p in 𝓝 p₀, ∀ v ∉ K, F (p, v) = 0) (w : H) :
    Integrable (fun v => fderiv ℝ (fun p => F (p, v)) p₀ w) μ := by
  refine (continuous_fderiv_parameter_apply hF p₀ w).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun v hv => ?_)
  have h : (fun p => F (p, v)) =ᶠ[𝓝 p₀] fun _ => 0 := hsupp.mono fun p hp => hp v hv
  rw [h.fderiv_eq]
  simp

omit [FiniteDimensional ℝ H] [SecondCountableTopology V] in
/-- Under the hypotheses of `hasFDerivAt_integral_of_contDiff_of_isCompact` the derivative of the
integral in a given direction is the integral of the derivative in that direction. -/
lemma fderiv_integral_apply_of_contDiff_of_isCompact {F : H × V → E} (hF : ContDiff ℝ 1 F)
    {K : Set V} (hK : IsCompact K) {p₀ : H} (hsupp : ∀ᶠ p in 𝓝 p₀, ∀ v ∉ K, F (p, v) = 0)
    (w : H) :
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
      have h : (fun p => F (p, v)) =ᶠ[𝓝 p₀] fun _ => 0 := hsupp.mono fun p hp => hp v hv
      exact (hd v).unique ((hasFDerivAt_const 0 p₀).congr_of_eventuallyEq h))
  rw [(hasFDerivAt_integral_of_contDiff_of_isCompact hF hK hsupp).fderiv,
    ContinuousLinearMap.integral_apply hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => by simp only [(hd v).fderiv])
