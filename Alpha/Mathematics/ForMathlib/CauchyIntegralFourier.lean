/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The Cauchy integral in the upper half-plane as a Fourier integral

A representation of the Cauchy integral that extends to the real axis.

## i. Overview

For an integrable function `g` on the real line and `u` in the open upper half-plane
`∫ g v / (v - u) dv = 2 π i ∫_0^∞ exp (2 π i s u) 𝓕 g s ds`.
If `𝓕 g` is integrable, the right-hand side is defined and continuous on the closed half-plane and
tends to zero at infinity. If `s 𝓕 g s` is integrable as well, the right-hand side has a derivative
in the closed half-plane at each point, including the points of the real axis.

## ii. Key results

- `cauchyExtension` : The integral on the right-hand side.
- `integral_div_sub_eq_cauchyExtension` : The identity above.
- `continuousOn_cauchyExtension`, `tendsto_cauchyExtension` : Continuity and decay.
- `hasDerivWithinAt_cauchyExtension` : The derivative, also at real numbers.
- `exists_norm_cauchyExtension_sub_sub_le` : Strict differentiability, also at real numbers.
- `cauchyExtension_ofReal_im` : For real-valued `g` the imaginary part at a real number `x` is
  `π g x`, which is the imaginary part in the Sokhotski–Plemelj formula.
- `cauchyExtension_ofReal_eq_integral` : The value at a real number where `g v / (v - x)` is
  integrable.

## iii. Table of contents

- A. The Cauchy integral

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter Topology Set Bornology

open scoped Real FourierTransform ContDiff ComplexConjugate

/-!

## A. The Cauchy integral

-/

variable {g : ℝ → ℂ}

/-- The function `2 π i ∫_0^∞ exp (2 π i s u) 𝓕 g s ds` of `u` in the closed upper half-plane. It
extends the Cauchy integral `∫ g v / (v - u) dv` from the open half-plane. -/
@[expose] noncomputable def cauchyExtension (g : ℝ → ℂ) (u : ℂ) : ℂ :=
  2 * π * I * ∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * 𝓕 g s

/-- The absolute value of `exp (2 π i s u)` is `exp (-2 π s Im u)`. -/
private lemma norm_exp_phase (s : ℝ) (u : ℂ) :
    ‖exp (2 * π * I * s * u)‖ = Real.exp (-(2 * π * s * u.im)) := by
  rw [norm_exp]
  congr 1
  have h : (2 * π * I * s * u : ℂ) = ((2 * π * s : ℝ) : ℂ) * (I * u) := by push_cast; ring
  rw [h, re_ofReal_mul, I_mul_re]
  ring

/-- The absolute value of `exp (2 π i s u)` is at most one for `s ≥ 0` and `Im u ≥ 0`. -/
private lemma norm_exp_phase_le {s : ℝ} (hs : 0 ≤ s) {u : ℂ} (hu : 0 ≤ u.im) :
    ‖exp (2 * π * I * s * u)‖ ≤ 1 := by
  rw [norm_exp_phase, Real.exp_le_one_iff, neg_nonpos]
  have := Real.pi_pos
  positivity

/-- The function `exp (2 π i s u)` is continuous in `s`. -/
private lemma continuous_phase (u : ℂ) : Continuous fun s : ℝ => exp (2 * π * I * s * u) := by
  fun_prop

/-- The integrand of the extension is integrable. -/
private lemma integrableOn_phase_mul {h : ℝ → ℂ} (hh : Integrable h) {u : ℂ} (hu : 0 ≤ u.im) :
    IntegrableOn (fun s : ℝ => exp (2 * π * I * s * u) * h s) (Ioi 0) :=
  hh.integrableOn.bdd_mul (continuous_phase u).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun _ hs => norm_exp_phase_le (le_of_lt hs) hu))

/-- The Cauchy integral of an integrable function at a point of the open upper half-plane. -/
lemma integral_div_sub_eq_cauchyExtension (hg : Integrable g) {u : ℂ} (hu : 0 < u.im) :
    ∫ v : ℝ, g v / (v - u) = cauchyExtension g u := by
  have hπ := Real.pi_pos
  have h1 (v : ℝ) : g v / (v - u) =
      2 * π * I * ∫ s : ℝ in Ioi 0, g v * exp (2 * π * I * (u - v) * s) := by
    have hre : (2 * π * I * (u - v) : ℂ).re < 0 := by
      have h : (2 * π * I * (u - v) : ℂ) = ((2 * π : ℝ) : ℂ) * (I * (u - v)) := by push_cast; ring
      rw [h, re_ofReal_mul, I_mul_re, sub_im, ofReal_im, sub_zero]
      nlinarith
    have hne : (v : ℂ) - u ≠ 0 := fun h => hu.ne' (by simpa using congrArg im h)
    have hne' : u - (v : ℂ) ≠ 0 := fun h => hne (by rw [← neg_sub, h, neg_zero])
    have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre, ofReal_zero, mul_zero, exp_zero]
    have hI := I_ne_zero
    field_simp
    ring
  have hexp : Integrable (fun s : ℝ => exp (-(2 * π * u.im : ℝ) * s))
      (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_complex_Ioi (by
      rw [neg_re, ofReal_re, neg_lt_zero]; positivity) 0
  have hint : Integrable (Function.uncurry fun (v s : ℝ) => g v * exp (2 * π * I * (u - v) * s))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hcont : Continuous fun z : ℝ × ℝ => exp (((2 * π * z.2 * (u.re - z.1) : ℝ) : ℂ) * I) := by
      fun_prop
    have h2 := (hg.mul_prod hexp).mul_bdd (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_exp_ofReal_mul_I _).le)
    refine h2.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [mul_assoc, ← exp_add]
    congr 2
    have h3 : u = u.re + u.im * I := (re_add_im u).symm
    conv_rhs => rw [h3]
    push_cast
    linear_combination -(2 * π * u.im * z.2 : ℂ) * I_sq
  simp only [h1]
  rw [integral_const_mul, integral_integral_swap hint, cauchyExtension]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← exp_add, mul_comm (g v)]
  congr 2
  push_cast
  ring

/-- The extension of the Cauchy integral is continuous on the closed upper half-plane. -/
lemma continuousOn_cauchyExtension (hF : Integrable (𝓕 g)) :
    ContinuousOn (cauchyExtension g) {u | 0 ≤ u.im} := by
  refine continuousOn_const.mul (continuousOn_of_dominated (bound := fun s => ‖𝓕 g s‖)
    (fun u hu => (integrableOn_phase_mul hF hu).aestronglyMeasurable) (fun u hu => ?_)
    hF.norm.integrableOn (Eventually.of_forall fun s => by fun_prop))
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_phase_le (le_of_lt hs) hu)

/-- The decay for a smooth function with compact support. -/
private lemma norm_integral_phase_le {φ : ℝ → ℂ} (hφ : HasCompactSupport φ) (hφ' : ContDiff ℝ ∞ φ)
    {u : ℂ} (hu : 0 ≤ u.im) (hu0 : u ≠ 0) :
    ‖∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * φ s‖ ≤
      (‖φ 0‖ + ∫ s, ‖deriv φ s‖) / (2 * π * ‖u‖) := by
  have hπ := Real.pi_pos
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hi1 : Integrable φ := hφ'.continuous.integrable_of_hasCompactSupport hφ
  have hi2 : Integrable (deriv φ) :=
    (hφ'.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφ.deriv
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => exp (2 * π * I * s * u) * φ s)
      (2 * π * I * u * (exp (2 * π * I * s * u) * φ s) +
        exp (2 * π * I * s * u) * deriv φ s) s := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * π * I * s * u : ℂ)) (2 * π * I * u) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (2 * π * I : ℂ)).mul_const u
    refine (h1.cexp.fun_mul (hφ'.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
    ring
  have hlim : Tendsto (fun s : ℝ => exp (2 * π * I * s * u) * φ s) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have h1 := (hasCompactSupport_iff_eventuallyEq.mp hφ)
    have h2 : atTop ≤ coclosedCompact ℝ := by
      rw [coclosedCompact_eq_cocompact]
      exact atTop_le_cocompact
    filter_upwards [h2 h1] with s hs
    rw [hs, Pi.zero_apply, mul_zero]
  have hb1 := (integrableOn_phase_mul hi1 hu).const_mul (2 * π * I * u)
  have hb2 := integrableOn_phase_mul hi2 hu
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun s _ => hd s) (hb1.add hb2) hlim
  rw [integral_add hb1 hb2, integral_const_mul, ofReal_zero, mul_zero, zero_mul, exp_zero,
    one_mul, zero_sub] at h
  have h3 : ‖∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * deriv φ s‖ ≤ ∫ s, ‖deriv φ s‖ := by
    refine (norm_integral_le_of_norm_le hi2.norm.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))).trans
      (setIntegral_le_integral hi2.norm (Eventually.of_forall fun s => norm_nonneg _))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_phase_le (le_of_lt hs) hu)
  rw [le_div_iff₀ (by positivity)]
  have h4 : ‖(2 * π * I * u : ℂ)‖ = 2 * π * ‖u‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hπ.le, norm_ofNat,
      mul_one]
  rw [mul_comm, ← h4, ← norm_mul, eq_sub_of_add_eq h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  gcongr

/-- The extension of the Cauchy integral tends to zero at infinity in the closed upper half-plane.
This is a lemma of Riemann and Lebesgue, uniform in the imaginary part. -/
lemma tendsto_cauchyExtension (hF : Integrable (𝓕 g)) :
    Tendsto (cauchyExtension g) (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0) := by
  have hmain : Tendsto (fun u : ℂ => ∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * 𝓕 g s)
      (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨φ, hφ, hφ', hφε⟩ := (memLp_one_iff_integrable.mpr hF).exist_eLpNorm_sub_le
      ENNReal.one_ne_top le_rfl (half_pos hε)
    have hi1 : Integrable φ := hφ'.continuous.integrable_of_hasCompactSupport hφ
    have hsub := hF.sub hi1
    have hnorm : ∫ s, ‖(𝓕 g - φ) s‖ ≤ ε / 2 := by
      rw [integral_norm_eq_lintegral_eNorm hsub.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hφε
    have hA : Tendsto (fun u : ℂ => (‖φ 0‖ + ∫ s, ‖deriv φ s‖) / (2 * π * ‖u‖)) (cobounded ℂ)
        (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_norm_cobounded_atTop.const_mul_atTop (by positivity))
    rw [eventually_inf_principal]
    filter_upwards [hA.eventually_lt_const (half_pos hε), eventually_ne_cobounded (0 : ℂ)]
      with u hu hu0 hui
    have h1 : ∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * 𝓕 g s =
        (∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * (𝓕 g - φ) s) +
          ∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * φ s := by
      rw [← integral_add (integrableOn_phase_mul hsub hui) (integrableOn_phase_mul hi1 hui)]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]
      ring
    have h2 : ‖∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * (𝓕 g - φ) s‖ ≤
        ∫ s, ‖(𝓕 g - φ) s‖ := by
      refine (norm_integral_le_of_norm_le hsub.norm.integrableOn
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))).trans
        (setIntegral_le_integral hsub.norm (Eventually.of_forall fun s => norm_nonneg _))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_phase_le (le_of_lt hs) hui)
    rw [dist_zero_right, h1]
    calc _ ≤ ε / 2 + (‖φ 0‖ + ∫ s, ‖deriv φ s‖) / (2 * π * ‖u‖) :=
          (norm_add_le _ _).trans (add_le_add (h2.trans hnorm)
            (norm_integral_phase_le hφ hφ' hui hu0))
      _ < ε := by linarith
  have h := hmain.const_mul (2 * π * I : ℂ)
  rwa [mul_zero] at h

/-- The extension of the Cauchy integral has a derivative in the closed upper half-plane at every
point, also at the points of the real axis, if `s 𝓕 g s` is integrable. -/
lemma hasDerivWithinAt_cauchyExtension (hF : Integrable (𝓕 g))
    (hF1 : Integrable fun s : ℝ => (s : ℂ) * 𝓕 g s) {u : ℂ} (hu : 0 ≤ u.im) :
    HasDerivWithinAt (cauchyExtension g)
      (2 * π * I * ∫ s : ℝ in Ioi 0, 2 * π * I * s * exp (2 * π * I * s * u) * 𝓕 g s)
      {u | 0 ≤ u.im} u := by
  have hπ := Real.pi_pos
  have hd (s : ℝ) (w : ℂ) : HasDerivAt (fun w : ℂ => exp (2 * π * I * s * w))
      (2 * π * I * s * exp (2 * π * I * s * w)) w := by
    have h1 : HasDerivAt (fun w : ℂ => 2 * π * I * s * w) (2 * π * I * s) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * π * I * s : ℂ)
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have hb {s : ℝ} (hs : 0 ≤ s) {w : ℂ} (hw : 0 ≤ w.im) :
      ‖exp (2 * π * I * s * w) - exp (2 * π * I * s * u)‖ ≤ 2 * π * s * ‖w - u‖ := by
    refine (convex_halfSpace_im_ge 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd s z).hasDerivWithinAt) (fun z hz => ?_) hu hw
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, norm_ofNat,
      Real.norm_of_nonneg hπ.le, Real.norm_of_nonneg hs, mul_one]
    exact mul_le_of_le_one_right (by positivity) (norm_exp_phase_le hs hz)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun w : ℂ => ∫ s : ℝ in Ioi 0,
      (w - u)⁻¹ * (exp (2 * π * I * s * w) - exp (2 * π * I * s * u)) * 𝓕 g s)
      (𝓝[{u | 0 ≤ u.im} \ {u}] u)
      (𝓝 (∫ s : ℝ in Ioi 0, 2 * π * I * s * exp (2 * π * I * s * u) * 𝓕 g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => 2 * π * ‖(s : ℂ) * 𝓕 g s‖) (Eventually.of_forall fun w => ?_) ?_
      (hF1.norm.const_mul _).integrableOn (Eventually.of_forall fun s => ?_)
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
      exact hF.aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with w hw
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      have hs' : 0 ≤ s := le_of_lt hs
      have hwu : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inv_mul_le_iff₀ hwu, mul_comm ‖w - u‖]
      exact hb hs' hw.1
    · refine Tendsto.mul_const _ ?_
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp
        ((hd s u).hasDerivWithinAt (s := {u | 0 ≤ u.im})))
      refine h1.congr fun w => ?_
      rw [slope_def_module, smul_eq_mul]
  refine (hlim.const_mul (2 * π * I : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hkey : ∫ s : ℝ in Ioi 0,
      (w - u)⁻¹ * (exp (2 * π * I * s * w) - exp (2 * π * I * s * u)) * 𝓕 g s =
      (w - u)⁻¹ * ((∫ s : ℝ in Ioi 0, exp (2 * π * I * s * w) * 𝓕 g s) -
        ∫ s : ℝ in Ioi 0, exp (2 * π * I * s * u) * 𝓕 g s) := by
    rw [← integral_sub (integrableOn_phase_mul hF hw.1) (integrableOn_phase_mul hF hu),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    ring
  rw [slope_def_module, smul_eq_mul, cauchyExtension, cauchyExtension, hkey]
  ring

/-- The extension of the Cauchy integral is strictly differentiable in the closed upper half-plane
at every point. The error of the linear approximation is uniformly small relative to the distance of
two points near the given point. -/
lemma exists_norm_cauchyExtension_sub_sub_le (hF : Integrable (𝓕 g))
    (hF1 : Integrable fun s : ℝ => (s : ℂ) * 𝓕 g s) {u : ℂ} (hu : 0 ≤ u.im) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball u δ, ∀ z ∈ Metric.ball u δ, 0 ≤ w.im → 0 ≤ z.im →
      ‖cauchyExtension g w - cauchyExtension g z -
        (2 * π * I * ∫ s : ℝ in Ioi 0, 2 * π * I * s * exp (2 * π * I * s * u) * 𝓕 g s) *
          (w - z)‖ ≤ ε * ‖w - z‖ := by
  set D : ℂ → ℂ := fun u =>
    2 * π * I * ∫ s : ℝ in Ioi 0, 2 * π * I * s * exp (2 * π * I * s * u) * 𝓕 g s with hD
  have hDc : ContinuousOn D {u | 0 ≤ u.im} := by
    have h1 : D = fun u => 2 * π * I * ∫ s : ℝ in Ioi 0,
        exp (2 * π * I * s * u) * (2 * π * I * (s * 𝓕 g s)) := by
      funext u
      simp only [hD]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only
      ring
    have h2 := hF1.const_mul (2 * π * I : ℂ)
    rw [h1]
    refine continuousOn_const.mul (continuousOn_of_dominated
      (bound := fun s => ‖2 * π * I * (s * 𝓕 g s)‖)
      (fun u hu => (integrableOn_phase_mul h2 hu).aestronglyMeasurable) (fun u hu => ?_)
      h2.norm.integrableOn (Eventually.of_forall fun s => by fun_prop))
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul (exp _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_phase_le (le_of_lt hs) hu)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hDc u hu) ε hε
  refine ⟨δ, hδ, fun w hw z hz hwi hzi => ?_⟩
  set S : Set ℂ := Metric.ball u δ ∩ {u | 0 ≤ u.im} with hS
  have hconv : Convex ℝ S := (convex_ball u δ).inter (convex_halfSpace_im_ge 0)
  have hd : ∀ y ∈ S, HasDerivWithinAt (fun y => cauchyExtension g y - D u * y) (D y - D u) S y :=
    fun y hy => by
      have h2 := (hasDerivAt_id y).const_mul (D u)
      rw [mul_one] at h2
      exact ((hasDerivWithinAt_cauchyExtension hF hF1 hy.2).mono inter_subset_right).fun_sub
        h2.hasDerivWithinAt
  have hb : ∀ y ∈ S, ‖D y - D u‖ ≤ ε := fun y hy => by
    rw [← dist_eq_norm]
    exact (hball hy.2 hy.1).le
  have h3 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ⟨hz, hzi⟩ ⟨hw, hwi⟩
  have h4 : cauchyExtension g w - cauchyExtension g z - D u * (w - z) =
      cauchyExtension g w - D u * w - (cauchyExtension g z - D u * z) := by ring
  rw [h4]
  exact h3

/-- The extension of the Cauchy integral is holomorphic on the open upper half-plane. -/
lemma differentiableOn_cauchyExtension (hF : Integrable (𝓕 g))
    (hF1 : Integrable fun s : ℝ => (s : ℂ) * 𝓕 g s) :
    DifferentiableOn ℂ (cauchyExtension g) {u | 0 < u.im} := by
  have hsub : {u : ℂ | 0 < u.im} ⊆ {u | 0 ≤ u.im} := fun u (hu : 0 < u.im) => hu.le
  exact fun u hu => (hasDerivWithinAt_cauchyExtension hF hF1 (hsub hu)).differentiableWithinAt.mono
    hsub

/-- For a real-valued function `g` the imaginary part of the extension of the Cauchy integral at a
real number `x` is `π g x`. -/
lemma cauchyExtension_ofReal_im {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (hF : Integrable (𝓕 fun v => (g v : ℂ))) (x : ℝ) :
    (cauchyExtension (fun v => (g v : ℂ)) x).im = π * g x := by
  set G : ℝ → ℂ := fun v => (g v : ℂ) with hG
  set h : ℝ → ℂ := fun s => exp (2 * π * I * s * x) * 𝓕 G s with hh
  have hinv : ∫ s, h s = g x := by
    have h1 := congrFun
      (Continuous.fourierInv_fourier_eq (continuous_ofReal.comp hc) hg.ofReal hF) x
    rw [Real.fourierInv_eq'] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) h1
    simp only [hh, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  have hconj (s : ℝ) : h (-s) = conj (h s) := by
    simp only [hh, map_mul]
    have h1 : exp (2 * π * I * ((-s : ℝ) : ℂ) * x) = conj (exp (2 * π * I * s * x)) := by
      rw [← exp_conj]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
      push_cast
      ring
    have h2 : 𝓕 G (-s) = conj (𝓕 G s) := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [hG, smul_eq_mul, map_mul, conj_ofReal]
      rw [← exp_conj]
      congr 2
      simp only [map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    rw [h1, h2]
  have hi : Integrable h := by
    refine hF.bdd_mul (c := 1) (continuous_phase x).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [norm_exp_phase, ofReal_im]
    simp
  have hsplit : ∫ s, h s = (∫ s in Ioi 0, h s) + conj (∫ s in Ioi 0, h s) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, add_comm]
    congr 1
    have h1 := integral_comp_neg_Ioi (0 : ℝ) h
    rw [neg_zero] at h1
    rw [← h1, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall hconj)
  rw [hinv, add_conj] at hsplit
  have h2 : g x = 2 * (∫ s in Ioi 0, h s).re := by exact_mod_cast hsplit
  have h3 : cauchyExtension G x = ((2 * π : ℝ) : ℂ) * (I * ∫ s in Ioi 0, h s) := by
    rw [cauchyExtension]
    push_cast
    ring
  rw [h3, im_ofReal_mul, I_mul_im, h2]
  ring

/-- The extension of the Cauchy integral at a real number `x` is the integral of `g v / (v - x)` if
this function is integrable. -/
lemma cauchyExtension_ofReal_eq_integral (hg : Integrable g) (hF : Integrable (𝓕 g)) {x : ℝ}
    (hx : Integrable fun v : ℝ => g v / (v - x)) :
    cauchyExtension g x = ∫ v : ℝ, g v / (v - x) := by
  have hpath : Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[>] 0) (𝓝[{u | 0 ≤ u.im}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Continuous fun y : ℝ => (x + y * I : ℂ) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      simpa using hy'.le
  have h1 : Tendsto (fun y : ℝ => cauchyExtension g (x + y * I)) (𝓝[>] 0)
      (𝓝 (cauchyExtension g x)) :=
    (continuousOn_cauchyExtension hF x (by simp)).tendsto.comp hpath
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun y : ℝ => ∫ v : ℝ, g v / (v - (x + y * I))) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ, g v / (v - x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖g v / (v - x)‖) ?_ ?_
      hx.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      refine hg.aestronglyMeasurable.div₀ (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      have hae : ∀ᵐ v : ℝ, v ≠ x := by simp [ae_iff]
      filter_upwards [hae] with v hv
      rw [norm_div, norm_div]
      have h3 : 0 < ‖(v : ℂ) - x‖ := norm_pos_iff.mpr (by
        rw [← ofReal_sub]
        exact ofReal_ne_zero.mpr (sub_ne_zero.mpr hv))
      refine div_le_div_of_nonneg_left (norm_nonneg _) h3 ?_
      have h4 := abs_re_le_norm ((v : ℂ) - (x + y * I))
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
      simpa using h4
    · have hae : ∀ᵐ v : ℝ, v ≠ x := by simp [ae_iff]
      filter_upwards [hae] with v hv
      have h3 : (v : ℂ) - x ≠ 0 := by
        rw [← ofReal_sub]
        exact ofReal_ne_zero.mpr (sub_ne_zero.mpr hv)
      exact tendsto_const_nhds.div
        ((tendsto_const_nhds (x := (v : ℂ))).sub (hpath.mono_right nhdsWithin_le_nhds)) h3
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  exact integral_div_sub_eq_cauchyExtension hg (by simpa using hy')
