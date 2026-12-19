/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.CauchyIntegralFourier
public import Alpha.Plasma.Waves.ElectrostaticStability
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Alpha.Mathematics.ForMathlib.HalfPlaneRealValues
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The Penrose criterion

A condition on the velocity distribution that is equivalent to growing waves.

## i. Overview

Let `F` be the weighted sum `∑ q² f₀ / (ε₀ m)` of the distribution functions of a uniform
collisionless plasma. An electrostatic wave with wavenumber `k` grows if the dielectric function
`1 - k⁻² ∫ F'(v) / (v - u) dv` has a zero `u` in the upper half-plane. Penrose's criterion relates
the growing waves to the integrals

`P(w) = ∫ (F(v) - F(w)) / (v - w)² dv`

at the velocities `w` where `F' = 0`. Three statements must be distinguished.

- Some wavenumber on the line: there is a growing wave for some `k` if and only if `P(w) > 0` at
  some local minimum `w` of `F`. Here the zeros of `F'` are assumed to be simple.
- A fixed wavenumber: if `P(w) ≤ a` for all zeros of `F'` except the minimum `w₀`, then for
  `k² > a` the wave with wavenumber `k` grows if and only if `k² < P(w₀)`.
- A periodic plasma of length `L` has the wavenumbers `2 π m / L` only. If `a = 0` in the previous
  statement, there is a growing wave if and only if `(2 π / L)² < P(w₀)`.

The proofs use the values of the dielectric function at real phase velocities in place of the
argument principle. The number of the zeros is found in `Alpha.Plasma.Waves.PenroseRootCount`.

The distribution functions need four integrable derivatives but no particular decay.

## ii. Key results

- `Plasma.IsSmoothProfile` : The smoothness of the weighted sum of the distribution functions.
- `Plasma.isSmoothProfile_schwartzMap` : Schwartz functions are smooth profiles.
- `Plasma.penroseIntegral` : The integral `P(w)`.
- `Plasma.HasGrowingWave` : The existence of a growing wave for one wavenumber.
- `Plasma.exists_hasGrowingWave_near` : Growing waves at a minimum with `P(w) > 0`.
- `Plasma.exists_hasGrowingWave_iff` : The Penrose criterion.
- `Plasma.hasGrowingWave_iff_sq_lt` : The criterion for a fixed wavenumber.
- `Plasma.exists_hasGrowingWave_torus_iff` : The criterion for a periodic plasma.

## iii. Table of contents

- A. Profiles and growing waves
- B. The values of the Cauchy integral at real velocities
- C. Growing waves for some wavenumber
- D. Growing waves for a fixed wavenumber

## iv. References

* O. Penrose, Electrostatic instabilities of a uniform non-Maxwellian plasma. [ref: penrose_1960]
* D. R. Nicholson, Introduction to Plasma Theory, on the stability of electrostatic waves.
  [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open Complex Filter MeasureTheory Set Topology Bornology

open scoped FourierTransform

variable {F : ℝ → ℝ}

/-!

## A. Profiles and growing waves

-/

/-- The weighted sum `F` of the distribution functions has four continuous derivatives, and these
are integrable. -/
structure IsSmoothProfile (F : ℝ → ℝ) : Prop where
  /-- The function has four continuous derivatives. -/
  contDiff : ContDiff ℝ 4 F
  /-- The first four derivatives are integrable. -/
  integrable : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Integrable (iteratedDeriv j F)

/-- A Schwartz function is a smooth profile. -/
lemma isSmoothProfile_schwartzMap (F : SchwartzMap ℝ ℝ) : IsSmoothProfile F where
  contDiff := F.smooth 4
  integrable j _ _ := by
    have h := F.integrable_pow_mul_iteratedFDeriv volume 0 j
    refine h.mono' ((F.smooth j).continuous_iteratedDeriv j le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- The integral `∫ (F(v) - F(w)) / (v - w)² dv` in the Penrose criterion. -/
noncomputable def penroseIntegral (F : ℝ → ℝ) (w : ℝ) : ℝ := ∫ v : ℝ, (F v - F w) / (v - w) ^ 2

/-- There is a growing electrostatic wave with wavenumber `k`. Its phase velocity is a zero of the
dielectric function in the upper half-plane. -/
def HasGrowingWave (F : ℝ → ℝ) (k : ℝ) : Prop :=
  ∃ u : ℂ, 0 < u.im ∧ electrostaticDielectric F k u = 0

/-- The integral in the Penrose criterion is not positive at a velocity where `F` is largest. -/
lemma penroseIntegral_nonpos {w : ℝ} (h : ∀ v, F v ≤ F w) : penroseIntegral F w ≤ 0 :=
  integral_nonpos fun v => div_nonpos_of_nonpos_of_nonneg (by simpa using h v) (sq_nonneg _)

/-!

## B. The values of the Cauchy integral at real velocities

-/

namespace IsSmoothProfile

/-- A smooth profile is differentiable. -/
private lemma differentiable (hF : IsSmoothProfile F) : Differentiable ℝ F :=
  hF.contDiff.differentiable (by norm_num)

/-- The derivative of a smooth profile has three continuous derivatives. -/
lemma contDiff_deriv (hF : IsSmoothProfile F) : ContDiff ℝ 3 (deriv F) :=
  (contDiff_succ_iff_deriv (n := 3)).mp (by exact_mod_cast hF.contDiff) |>.2.2

/-- The derivative of a smooth profile is integrable. -/
lemma integrable_deriv (hF : IsSmoothProfile F) : Integrable (deriv F) := by
  simpa using hF.integrable 1 le_rfl (by norm_num)

/-- The derivative of a smooth profile is integrable as a complex-valued function. -/
lemma integrable_ofReal_deriv (hF : IsSmoothProfile F) :
    Integrable fun v => ((deriv F v : ℝ) : ℂ) := hF.integrable_deriv.ofReal

/-- The derivatives up to the third order of `F'` with complex values are the derivatives of `F'`
with real values. -/
private lemma iteratedDeriv_ofReal_deriv (hF : IsSmoothProfile F) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv j (fun v => ((deriv F v : ℝ) : ℂ)) =
      fun v => ((iteratedDeriv (j + 1) F v : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext v
    have h1 : DifferentiableAt ℝ (iteratedDeriv (j + 1) F) v :=
      (hF.contDiff.differentiable_iteratedDeriv (j + 1) (by
        have : j + 1 < 4 := by omega
        exact_mod_cast this)) v
    rw [(h1.hasDerivAt.ofReal_comp).deriv, ← iteratedDeriv_succ]

/-- The Fourier transform of the derivative of a smooth profile and its first moment are
integrable. -/
lemma integrable_fourier (hF : IsSmoothProfile F) :
    Integrable (𝓕 fun v => ((deriv F v : ℝ) : ℂ)) ∧
      Integrable fun s : ℝ => (s : ℂ) * 𝓕 (fun v => ((deriv F v : ℝ) : ℂ)) s := by
  set G : ℝ → ℂ := fun v => ((deriv F v : ℝ) : ℂ) with hG
  have hGi : Integrable G := hF.integrable_deriv.ofReal
  have hGd : ContDiff ℝ ((3 : ℕ∞) : WithTop ℕ∞) G := ofRealCLM.contDiff.comp hF.contDiff_deriv
  have hGj (j : ℕ) (hj : (j : ℕ∞) ≤ 3) : Integrable (iteratedDeriv j G) := by
    have hj' : j ≤ 3 := by exact_mod_cast hj
    rw [hF.iteratedDeriv_ofReal_deriv hj']
    exact (hF.integrable (j + 1) (by omega) (by omega)).ofReal
  have hc : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hGi
  have hbound (f : ℝ → ℂ) (s : ℝ) : ‖𝓕 f s‖ ≤ ∫ v, ‖f v‖ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul]
  set A := ∫ v, ‖G v‖ with hA
  set B := ∫ v, ‖iteratedDeriv 3 G v‖ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have h3 (s : ℝ) : |s| ^ 3 * ‖𝓕 G s‖ ≤ B := by
    have h := hbound (iteratedDeriv 3 G) s
    rw [Real.fourier_iteratedDeriv hGd hGj (by norm_num)] at h
    simp only [norm_smul, norm_pow, norm_mul, norm_I, mul_one, norm_real, norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    refine le_trans ?_ h
    have h4 : |s| ≤ 2 * Real.pi * |s| := by
      nlinarith [abs_nonneg s, Real.pi_gt_three]
    gcongr
  have hdom (s : ℝ) : (1 + |s|) * ‖𝓕 G s‖ ≤ 4 * (A + B) * (1 + s ^ 2)⁻¹ := by
    have h0 := hbound G s
    have h3' := h3 s
    have hn := norm_nonneg (𝓕 G s)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← sq_abs s]
    have h5 : (1 + |s|) * (1 + |s| ^ 2) ≤ 4 * (1 + |s| ^ 3) := by
      nlinarith [abs_nonneg s, sq_nonneg (|s| - 1), mul_nonneg (abs_nonneg s)
        (sq_nonneg (|s| - 1))]
    calc (1 + |s|) * ‖𝓕 G s‖ * (1 + |s| ^ 2) = (1 + |s|) * (1 + |s| ^ 2) * ‖𝓕 G s‖ := by ring
      _ ≤ 4 * (1 + |s| ^ 3) * ‖𝓕 G s‖ := by gcongr
      _ = 4 * (‖𝓕 G s‖ + |s| ^ 3 * ‖𝓕 G s‖) := by ring
      _ ≤ 4 * (A + B) := by gcongr
  have hi := integrable_inv_one_add_sq.const_mul (4 * (A + B))
  constructor
  · refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun s => le_trans ?_ (hdom s))
    nlinarith [abs_nonneg s, norm_nonneg (𝓕 G s), mul_nonneg (abs_nonneg s) (norm_nonneg (𝓕 G s))]
  · refine hi.mono' (continuous_ofReal.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun s => le_trans ?_ (hdom s))
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg (𝓕 G s)]

/-- A differentiable function with a zero `w` is bounded near `w` by a
multiple of the distance from `w`. -/
private lemma exists_abs_le_mul_abs_sub {g : ℝ → ℝ} (hg : Differentiable ℝ g) {w : ℝ}
    (hw : g w = 0) : ∃ M, 0 ≤ M ∧ ∀ v, |v - w| ≤ 1 → |g v| ≤ M * |v - w| := by
  have hc : ContinuousOn (dslope g w) (Metric.closedBall w 1) :=
    ((continuousOn_dslope (s := univ) univ_mem).mpr
      ⟨hg.continuous.continuousOn, hg w⟩).mono (subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall w 1).exists_bound_of_continuousOn hc
  refine ⟨M, (norm_nonneg _).trans (hM w (Metric.mem_closedBall_self one_pos.le)), fun v hv => ?_⟩
  have h1 := sub_smul_dslope g w v
  rw [hw, sub_zero] at h1
  rw [← h1, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM v (by rwa [Metric.mem_closedBall, Real.dist_eq]))
    (abs_nonneg _)

/-- If the derivative of `F` is at most `M |v - w|` near `w`, then `F v - F w` is at most
`M |v - w|²` there. -/
private lemma abs_sub_le_mul_sq (hF : Differentiable ℝ F) {w M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v, |v - w| ≤ 1 → |deriv F v| ≤ M * |v - w|) {v : ℝ} (hv : |v - w| ≤ 1) :
    |F v - F w| ≤ M * |v - w| ^ 2 := by
  have h := (convex_closedBall w |v - w|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := deriv F) (C := M * |v - w|)
    (fun x _ => (hF x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      exact (hM x (hx.trans hv)).trans (by gcongr))
    (Metric.mem_closedBall_self (abs_nonneg _))
    (show v ∈ Metric.closedBall w |v - w| by rw [Metric.mem_closedBall, Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The difference of two values of a smooth profile is at most the integral of `|F'|`. -/
private lemma abs_sub_le_integral (hF : IsSmoothProfile F) (v w : ℝ) :
    |F v - F w| ≤ ∫ v, ‖deriv F v‖ := by
  rw [← intervalIntegral.integral_deriv_eq_sub (fun x _ => hF.differentiable x)
    hF.integrable_deriv.intervalIntegrable, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hF.integrable_deriv.norm (Eventually.of_forall fun _ => norm_nonneg _))

/-- If `g` is integrable and at most `M |v - w|` near `w`, then `g v / (v - w)` is integrable. -/
private lemma integrable_div_sub {g : ℝ → ℝ} (hg : Integrable g) {w M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v, |v - w| ≤ 1 → |g v| ≤ M * |v - w|) : Integrable fun v => g v / (v - w) := by
  have hbd : Integrable fun v => 2 * M * (1 + (v - w) ^ 2)⁻¹ + ‖g v‖ :=
    ((integrable_inv_one_add_sq.comp_sub_right w).const_mul _).add hg.norm
  refine hbd.mono' (hg.aestronglyMeasurable.div₀ (by fun_prop)) ?_
  filter_upwards [(by simp [ae_iff] : ∀ᵐ v : ℝ, v ≠ w)] with v hv
  have hv' : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hv)
  rw [norm_div, Real.norm_eq_abs (v - w)]
  rcases le_total |v - w| 1 with h | h
  · have h1 : ‖g v‖ / |v - w| ≤ M := by
      rw [div_le_iff₀ hv']
      exact hM v h
    have h2 : M ≤ 2 * M * (1 + (v - w) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← sq_abs]
      nlinarith [abs_nonneg (v - w), pow_le_one₀ (abs_nonneg (v - w)) h (n := 2)]
    linarith [norm_nonneg (g v)]
  · have h1 : ‖g v‖ / |v - w| ≤ ‖g v‖ := div_le_self (norm_nonneg _) h
    have h2 : 0 ≤ 2 * M * (1 + (v - w) ^ 2)⁻¹ := by positivity
    linarith

/-- If `f` is bounded by `B` and at most `M |v - w|²` near `w`, then `f v / (v - w)²` is
integrable. -/
private lemma integrable_div_sub_sq {f : ℝ → ℝ} (hf : Measurable f) {w M B : ℝ} (hM0 : 0 ≤ M)
    (hB : ∀ v, |f v| ≤ B) (hM : ∀ v, |v - w| ≤ 1 → |f v| ≤ M * |v - w| ^ 2) :
    Integrable fun v => f v / (v - w) ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB w)
  refine ((integrable_inv_one_add_sq.comp_sub_right w).const_mul (2 * (M + B))).mono'
    (hf.div (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [(by simp [ae_iff] : ∀ᵐ v : ℝ, v ≠ w)] with v hv
  have hv' : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hv)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (v - w)), ← sq_abs (v - w),
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total |v - w| 1 with h | h
  · have h1 := pow_le_one₀ (abs_nonneg (v - w)) h (n := 2)
    calc |f v| * (1 + |v - w| ^ 2) ≤ M * |v - w| ^ 2 * 2 := by
          gcongr
          · exact hM v h
          · linarith
      _ ≤ 2 * (M + B) * |v - w| ^ 2 := by nlinarith [mul_nonneg hB0 (sq_nonneg |v - w|)]
  · have h1 : 1 ≤ |v - w| ^ 2 := one_le_pow₀ h
    calc |f v| * (1 + |v - w| ^ 2) ≤ B * (2 * |v - w| ^ 2) := by
          gcongr
          · exact hB v
          · linarith
      _ ≤ 2 * (M + B) * |v - w| ^ 2 := by nlinarith [mul_nonneg hM0 (sq_nonneg |v - w|)]

/-- The derivative of the difference quotient `(F v - F w) / (v - w)` with respect to `v`. -/
private lemma hasDerivAt_differenceQuotient (hF : Differentiable ℝ F) {v w : ℝ} (hv : v ≠ w) :
    HasDerivAt (fun v => (F v - F w) / (v - w))
      (deriv F v / (v - w) - (F v - F w) / (v - w) ^ 2) v := by
  have h1 := sub_ne_zero.mpr hv
  refine (((hF v).hasDerivAt.sub_const (F w)).fun_div
    ((hasDerivAt_id v).sub_const w) h1).congr_deriv ?_
  simp only [id]
  field_simp

/-- Let `F v - F w` be bounded and at most `M |v - w|²` near `w`. Then the derivative of the
difference quotient `(F v - F w) / (v - w)` has the integral zero if it is integrable. -/
private lemma integral_deriv_differenceQuotient_eq_zero (hF : Differentiable ℝ F) {w M B : ℝ}
    (hB : ∀ v, |F v - F w| ≤ B) (hM : ∀ v, |v - w| ≤ 1 → |F v - F w| ≤ M * |v - w| ^ 2)
    (hi : Integrable fun v => deriv F v / (v - w) - (F v - F w) / (v - w) ^ 2) :
    ∫ v, (deriv F v / (v - w) - (F v - F w) / (v - w) ^ 2) = 0 := by
  set H : ℝ → ℝ := fun v => (F v - F w) / (v - w) with hH
  have hHw : H w = 0 := by simp [hH]
  have hHc : ContinuousAt H w := by
    rw [ContinuousAt, hHw]
    refine squeeze_zero_norm' (a := fun v => M * |v - w|) ?_ ?_
    · filter_upwards [Metric.closedBall_mem_nhds w one_pos] with v hv
      rw [Metric.mem_closedBall, Real.dist_eq] at hv
      rcases eq_or_ne v w with rfl | hvw
      · simp [hH]
      · have hv' : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hvw)
        rw [hH, Real.norm_eq_abs, abs_div, div_le_iff₀ hv']
        calc _ ≤ _ := hM v hv
          _ = _ := by ring
    · have h1 : Continuous fun v => M * |v - w| := by fun_prop
      simpa using h1.tendsto w
  have hHlim {l : Filter ℝ} (hl : Tendsto (fun v => |v - w|) l atTop) : Tendsto H l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun v => B / |v - w|) (fun v => ?_)
      (tendsto_const_nhds.div_atTop hl)
    rw [hH, Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (hB v) (abs_nonneg _)
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto hHc.continuousWithinAt
    (fun v hv => hasDerivAt_differenceQuotient hF (ne_of_gt hv)) hi.integrableOn
    (hHlim (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-w) tendsto_id)))
  have h2 := integral_Iic_of_hasDerivAt_of_tendsto hHc.continuousWithinAt
    (fun v hv => hasDerivAt_differenceQuotient hF (ne_of_lt hv)) hi.integrableOn
    (hHlim (tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-w) tendsto_id)))
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := w) hi.integrableOn hi.integrableOn
  rw [h1, h2, hHw, sub_zero, add_zero] at h3
  exact h3.symm

/-- At a zero `w` of `F'` the integral of `F'(v) / (v - w)` converges and is equal to the integral
in the Penrose criterion. -/
lemma integral_deriv_div_eq_penroseIntegral (hF : IsSmoothProfile F) {w : ℝ} (hw : deriv F w = 0) :
    Integrable (fun v => deriv F v / (v - w)) ∧
      ∫ v, deriv F v / (v - w) = penroseIntegral F w := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_mul_abs_sub
    (hF.contDiff_deriv.differentiable (by norm_num)) hw
  have hFB (v : ℝ) := hF.abs_sub_le_integral v w
  have hFM (v : ℝ) (hv : |v - w| ≤ 1) := abs_sub_le_mul_sq hF.differentiable hM0 hM hv
  have hi1 := integrable_div_sub hF.integrable_deriv hM0 hM
  have hi2 : Integrable fun v => (F v - F w) / (v - w) ^ 2 := integrable_div_sub_sq
    (hF.contDiff.continuous.sub continuous_const).measurable hM0 hFB hFM
  refine ⟨hi1, ?_⟩
  -- The integral of the derivative of `(F v - F w) / (v - w)` is zero.
  have h3 := integral_deriv_differenceQuotient_eq_zero hF.differentiable hFB hFM (hi1.sub hi2)
  have h4 := integral_sub hi1 hi2
  rw [penroseIntegral]
  linarith

end IsSmoothProfile

/-- The Cauchy integral of `F'` with its values on the real axis. -/
noncomputable def profileCauchy (F : ℝ → ℝ) : ℂ → ℂ :=
  cauchyExtension fun v => ((deriv F v : ℝ) : ℂ)

/-- The dispersion relation in terms of the Cauchy integral. -/
lemma hasGrowingWave_iff_profileCauchy (hF : IsSmoothProfile F) {k : ℝ} (hk : k ≠ 0) :
    HasGrowingWave F k ↔ ∃ u : ℂ, 0 < u.im ∧ profileCauchy F u = ((k ^ 2 : ℝ) : ℂ) := by
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hk)
  rw [electrostaticDielectric, integral_div_sub_eq_cauchyExtension hF.integrable_ofReal_deriv hu,
    sub_eq_zero, eq_comm, div_eq_one_iff_eq hk2, profileCauchy, ofReal_pow]

/-- If the Cauchy integral has a real value at a real velocity `w`, then `F' = 0` there and the
value is the integral in the Penrose criterion. -/
lemma profileCauchy_eq_ofReal_iff (hF : IsSmoothProfile F) {w κ : ℝ} :
    profileCauchy F w = κ ↔ deriv F w = 0 ∧ κ = penroseIntegral F w := by
  have hval (hw : deriv F w = 0) : profileCauchy F w = (penroseIntegral F w : ℝ) := by
    obtain ⟨h1, h2⟩ := hF.integral_deriv_div_eq_penroseIntegral hw
    have h3 (v : ℝ) : ((deriv F v : ℝ) : ℂ) / (v - w) = ((deriv F v / (v - w) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [profileCauchy, cauchyExtension_ofReal_eq_integral hF.integrable_ofReal_deriv
      hF.integrable_fourier.1 (by simp only [h3]; exact h1.ofReal)]
    simp only [h3]
    rw [integral_complex_ofReal, h2]
  constructor
  · intro h
    have h1 := cauchyExtension_ofReal_im hF.contDiff_deriv.continuous hF.integrable_deriv
      hF.integrable_fourier.1 w
    rw [← profileCauchy, h, ofReal_im] at h1
    have hw : deriv F w = 0 := (mul_eq_zero.mp h1.symm).resolve_left Real.pi_ne_zero
    exact ⟨hw, ofReal_injective (h.symm.trans (hval hw))⟩
  · rintro ⟨hw, rfl⟩
    exact hval hw

/-- The Cauchy integral is strictly differentiable at a real velocity from within the closed upper
half-plane. The derivative has the imaginary part `π F''`. -/
lemma exists_hasDerivWithinAt_profileCauchy (hF : IsSmoothProfile F) (w : ℝ) :
    ∃ c : ℂ, HasDerivWithinAt (profileCauchy F) c {u | 0 ≤ u.im} w ∧
      c.im = Real.pi * deriv (deriv F) w ∧
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Metric.ball (w : ℂ) δ, ∀ z ∈ Metric.ball (w : ℂ) δ,
        0 ≤ u.im → 0 ≤ z.im →
          ‖profileCauchy F u - profileCauchy F z - c * (u - z)‖ ≤ ε * ‖u - z‖ := by
  have hd := hasDerivWithinAt_cauchyExtension hF.integrable_fourier.1 hF.integrable_fourier.2
    (u := (w : ℂ)) (by simp)
  refine ⟨_, hd, ?_, fun ε hε => exists_norm_cauchyExtension_sub_sub_le hF.integrable_fourier.1
    hF.integrable_fourier.2 (by simp) hε⟩
  have h1 : HasDerivWithinAt (fun x : ℝ => (x : ℂ)) 1 univ w :=
    ((hasDerivAt_id w).ofReal_comp).hasDerivWithinAt
  have h2 := hd.scomp w h1 (fun x _ => by simp)
  rw [hasDerivWithinAt_univ, one_smul] at h2
  have h3 := imCLM.hasFDerivAt.comp_hasDerivAt w h2
  have h4 : (imCLM ∘ (cauchyExtension fun v => ((deriv F v : ℝ) : ℂ)) ∘ fun x : ℝ => (x : ℂ)) =
      fun x => Real.pi * deriv F x := by
    funext x
    exact cauchyExtension_ofReal_im hF.contDiff_deriv.continuous hF.integrable_deriv
      hF.integrable_fourier.1 x
  rw [h4] at h3
  have h5 := ((hF.contDiff_deriv.differentiable (by norm_num)) w).hasDerivAt.const_mul Real.pi
  exact h3.unique h5

/-!

## C. Growing waves for some wavenumber

-/

/-- Growing waves near the threshold. If `F` has a nondegenerate minimum at `w` and the integral
`P(w)` is positive, then there are growing waves with `k² < P(w)` arbitrarily close to `P(w)`. -/
lemma exists_hasGrowingWave_near (hF : IsSmoothProfile F) {w : ℝ} (hw : deriv F w = 0)
    (hw' : 0 < deriv (deriv F) w) (hP : 0 < penroseIntegral F w) {a : ℝ}
    (ha : a < penroseIntegral F w) :
    ∃ k : ℝ, 0 < k ∧ a < k ^ 2 ∧ k ^ 2 < penroseIntegral F w ∧ HasGrowingWave F k := by
  obtain ⟨c, hc, hci, -⟩ := exists_hasDerivWithinAt_profileCauchy hF w
  have hsub : {u : ℂ | 0 < u.im} ⊆ {u | 0 ≤ u.im} := fun u (hu : 0 < u.im) => hu.le
  have hci0 : 0 < c.im := by rw [hci]; exact mul_pos Real.pi_pos hw'
  obtain ⟨u, κ, hu, huκ, hκ, hside⟩ := exists_im_pos_eq_near
    ((continuousOn_cauchyExtension hF.integrable_fourier.1).mono hsub) (hc.mono hsub)
    ((profileCauchy_eq_ofReal_iff hF).mpr ⟨hw, rfl⟩) hci0.ne'
    (lt_min (sub_pos.mpr ha) hP)
  have h1 : κ < penroseIntegral F w := sub_pos.mp (pos_of_mul_pos_left hside hci0.le)
  have h2 := (abs_lt.mp hκ).1
  have h3 := min_le_left (penroseIntegral F w - a) (penroseIntegral F w)
  have h4 := min_le_right (penroseIntegral F w - a) (penroseIntegral F w)
  have hκ0 : 0 < κ := by linarith
  have hk0 : 0 < √κ := Real.sqrt_pos.mpr hκ0
  have hk2 : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
  refine ⟨√κ, hk0, by rw [hk2]; linarith, by rw [hk2]; exact h1, ?_⟩
  rw [hasGrowingWave_iff_profileCauchy hF hk0.ne', hk2]
  exact ⟨u, hu, huκ⟩

/-- The largest wavenumber of the growing waves. If there is a growing wave with wavenumber `k`,
then there is a velocity `w` with `F'(w) = 0`, `F''(w) ≥ 0` and `k'² < P(w)` for all growing waves.
-/ lemma HasGrowingWave.exists_sq_lt (hF : IsSmoothProfile F) {k : ℝ} (hk : k ≠ 0)
    (h : HasGrowingWave F k) :
    ∃ w : ℝ, deriv F w = 0 ∧ 0 ≤ deriv (deriv F) w ∧
      ∀ k' : ℝ, k' ≠ 0 → HasGrowingWave F k' → k' ^ 2 < penroseIntegral F w := by
  have hfou := hF.integrable_fourier
  have hsub : {u : ℂ | 0 < u.im} ⊆ {u | 0 ≤ u.im} := fun u (hu : 0 < u.im) => hu.le
  have hcont := continuousOn_cauchyExtension hfou.1
  obtain ⟨w, κ, hwκ, -, hmax⟩ := exists_real_gt_of_im_pos hcont
    (differentiableOn_cauchyExtension hfou.1 hfou.2) (tendsto_cauchyExtension hfou.1)
    (by positivity : 0 < k ^ 2) ((hasGrowingWave_iff_profileCauchy hF hk).mp h)
  obtain ⟨hw, rfl⟩ := (profileCauchy_eq_ofReal_iff hF).mp hwκ
  refine ⟨w, hw, ?_, fun k' hk' h' => hmax _ ((hasGrowingWave_iff_profileCauchy hF hk').mp h')⟩
  by_contra hneg
  obtain ⟨c, hc, hci, -⟩ := exists_hasDerivWithinAt_profileCauchy hF w
  have hci0 : c.im < 0 := by
    rw [hci]
    exact mul_neg_of_pos_of_neg Real.pi_pos (not_le.mp hneg)
  obtain ⟨u, κ, hu, huκ, -, hside⟩ := exists_im_pos_eq_near (hcont.mono hsub) (hc.mono hsub)
    hwκ hci0.ne one_pos
  have h1 := hmax κ ⟨u, hu, huκ⟩
  nlinarith

/-- A local minimum is a zero of the first derivative at which the second derivative is not
negative. -/
lemma deriv_deriv_nonneg_of_isLocalMin (hF : IsSmoothProfile F) {w : ℝ}
    (h : IsLocalMin F w) : 0 ≤ deriv (deriv F) w := by
  by_contra hneg
  have hmax := isLocalMax_of_deriv_deriv_neg (not_le.mp hneg) h.deriv_eq_zero
    hF.contDiff.continuous.continuousAt
  have hconst : F =ᶠ[𝓝 w] fun _ => F w := by
    filter_upwards [h, hmax] with v h1 h2 using le_antisymm h2 h1
  have h1 : deriv F =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with v hv
    rw [hv.deriv_eq, deriv_const]
  rw [h1.deriv_eq, deriv_const] at hneg
  exact hneg le_rfl

/-- The Penrose criterion. Let the zeros of `F'` be simple. There is a growing electrostatic wave
for some wavenumber if and only if `∫ (F(v) - F(w)) / (v - w)² dv > 0` at some local minimum `w` of
`F`. -/
theorem exists_hasGrowingWave_iff (hF : IsSmoothProfile F)
    (hsimple : ∀ w, deriv F w = 0 → deriv (deriv F) w ≠ 0) :
    (∃ k : ℝ, k ≠ 0 ∧ HasGrowingWave F k) ↔
      ∃ w : ℝ, IsLocalMin F w ∧ 0 < penroseIntegral F w := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨w, hw, hw', hmax⟩ := h.exists_sq_lt hF hk
    exact ⟨w, isLocalMin_of_deriv_deriv_pos (hw'.lt_of_ne (hsimple w hw).symm) hw
      hF.contDiff.continuous.continuousAt, (by positivity : 0 < k ^ 2).trans (hmax k hk h)⟩
  · rintro ⟨w, hmin, hP⟩
    have hw := hmin.deriv_eq_zero
    obtain ⟨k, hk, -, -, h⟩ := exists_hasGrowingWave_near hF hw
      ((deriv_deriv_nonneg_of_isLocalMin hF hmin).lt_of_ne (hsimple w hw).symm) hP hP
    exact ⟨k, hk.ne', h⟩

/-!

## D. Growing waves for a fixed wavenumber

-/

/-- The stability of a wave changes only at the critical wavenumbers. If no zero `w` of `F'` has a
value `P(w)` in the interval `(a, b)` with `a ≥ 0`, then the waves with `k²` in the interval all
grow or none of them does. -/
lemma HasGrowingWave.of_mem_Ioo (hF : IsSmoothProfile F) {a b k k' : ℝ} (ha : 0 ≤ a)
    (hab : ∀ w, deriv F w = 0 → penroseIntegral F w ∉ Ioo a b) (hk : k ^ 2 ∈ Ioo a b)
    (hk' : k' ^ 2 ∈ Ioo a b) (h : HasGrowingWave F k) : HasGrowingWave F k' := by
  have hne {k : ℝ} (hk : k ^ 2 ∈ Ioo a b) : k ≠ 0 := by
    rintro rfl
    have := hk.1
    norm_num at this
    linarith
  have hfou := hF.integrable_fourier
  rw [hasGrowingWave_iff_profileCauchy hF (hne hk')]
  refine exists_im_pos_eq_of_mem_Ioo (continuousOn_cauchyExtension hfou.1)
    (differentiableOn_cauchyExtension hfou.1 hfou.2) (tendsto_cauchyExtension hfou.1) ha
    (fun x κ hκ hx => ?_) hk hk' ((hasGrowingWave_iff_profileCauchy hF (hne hk)).mp h)
  obtain ⟨hx0, rfl⟩ := (profileCauchy_eq_ofReal_iff hF).mp hx
  exact hab x hx0 hκ

/-- The Penrose criterion for a fixed wavenumber. Let `F` have a nondegenerate minimum at `w₀` and
let `P(w) ≤ a` at all other zeros `w` of `F'`, where `a ≥ 0`. A wave with `k² > a` grows if and only
if `k² < P(w₀)`. -/
lemma hasGrowingWave_iff_sq_lt (hF : IsSmoothProfile F) {w₀ a k : ℝ} (hw₀ : deriv F w₀ = 0)
    (hw₀' : 0 < deriv (deriv F) w₀) (ha : 0 ≤ a)
    (hother : ∀ w, w ≠ w₀ → deriv F w = 0 → penroseIntegral F w ≤ a) (hk : a < k ^ 2) :
    HasGrowingWave F k ↔ k ^ 2 < penroseIntegral F w₀ := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
    linarith
  constructor
  · intro h
    obtain ⟨w, hw, -, hmax⟩ := h.exists_sq_lt hF hk0
    have h1 := hmax k hk0 h
    rcases eq_or_ne w w₀ with rfl | hne
    · exact h1
    · linarith [hother w hne hw]
  · intro h
    obtain ⟨k₁, -, hk₁a, hk₁, h₁⟩ := exists_hasGrowingWave_near hF hw₀ hw₀'
      (ha.trans_lt (hk.trans h)) (hk.trans h)
    refine h₁.of_mem_Ioo hF ha (fun w hw hmem => ?_) ⟨hk₁a, hk₁⟩ ⟨hk, h⟩
    rcases eq_or_ne w w₀ with rfl | hne
    · exact lt_irrefl _ hmem.2
    · linarith [hother w hne hw, hmem.1]

/-- The Penrose criterion for a plasma with period `L`. Let `F` have a nondegenerate minimum at `w₀`
and let `P(w) ≤ 0` at all other zeros `w` of `F'`. This holds if `F` has its largest value at all
other zeros. Then one of the waves with the wavenumbers `2 π m / L` grows if and only if
`(2 π / L)² < P(w₀)`. -/
lemma exists_hasGrowingWave_torus_iff (hF : IsSmoothProfile F) {w₀ L : ℝ} (hL : 0 < L)
    (hw₀ : deriv F w₀ = 0) (hw₀' : 0 < deriv (deriv F) w₀)
    (hother : ∀ w, w ≠ w₀ → deriv F w = 0 → penroseIntegral F w ≤ 0) :
    (∃ m : ℤ, m ≠ 0 ∧ HasGrowingWave F (2 * Real.pi * m / L)) ↔
      (2 * Real.pi / L) ^ 2 < penroseIntegral F w₀ := by
  have hπ := Real.pi_pos
  have hpos : 0 < (2 * Real.pi / L) ^ 2 := by positivity
  constructor
  · rintro ⟨m, hm, h⟩
    have hm' : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m ^ 2 := Int.one_le_abs (pow_ne_zero 2 hm) |>.trans_eq (abs_sq m)
      exact_mod_cast h1
    have hsq : (2 * Real.pi * m / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2 := by ring
    have h1 : (2 * Real.pi / L) ^ 2 ≤ (2 * Real.pi * m / L) ^ 2 := by
      rw [hsq]
      exact le_mul_of_one_le_right hpos.le hm'
    exact h1.trans_lt ((hasGrowingWave_iff_sq_lt hF hw₀ hw₀' le_rfl hother
      (hpos.trans_le h1)).mp h)
  · intro h
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Int.cast_one, mul_one]
    exact (hasGrowingWave_iff_sq_lt hF hw₀ hw₀' le_rfl hother hpos).mpr h

end Plasma
