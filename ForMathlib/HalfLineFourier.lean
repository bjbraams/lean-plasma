/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
/-!

# The Fourier integral on the half-line at complex frequencies

Exponential decay of a function and the strip of analyticity of its transform.

## i. Overview

For a function `f` on the half-line let `G ω = ∫_0^∞ exp (i ω t) f t dt`. If `f t` is bounded by
`A exp (-c t)`, then `G` is holomorphic in the half-plane `Im ω > -c`. Conversely let `f` be
continuous with `f 0 = 0`. If `G` has a holomorphic continuation to the strip down to `Im ω = -γ`
that decays as `|ω|⁻²`, then `f t` is bounded by a constant times `exp (-γ t)`. The proof moves the
line of integration in the inversion formula.

## ii. Key results

- `halfLineFourier` : The Fourier integral on the half-line.
- `hasDerivAt_halfLineFourier` : The derivative with respect to the frequency.
- `integral_line_eq_of_strip` : An integral along a horizontal line does not change if the line is
  moved in a strip in which the integrand is holomorphic and decays.
- `norm_le_of_continuation` : Exponential decay from a continuation of the Fourier integral.

## iii. Table of contents

- A. The Fourier integral and its derivative
- B. Moving the line of integration

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter Topology Set

open scoped Real FourierTransform

/-!

## A. The Fourier integral and its derivative

-/

/-- The Fourier integral `∫_0^∞ exp (i ω t) f t dt` of a function on the half-line at the complex
frequency `ω`. -/
@[expose] noncomputable def halfLineFourier (f : ℝ → ℂ) (ω : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, exp (I * ω * t) * f t

variable {f : ℝ → ℂ} {A c : ℝ} {ω : ℂ}

/-- The absolute value of `exp (i ω t)` is `exp (-Im ω t)`. -/
private lemma norm_phase (ω : ℂ) (t : ℝ) : ‖exp (I * ω * t)‖ = Real.exp (-(ω.im * t)) := by
  rw [norm_exp, re_mul_ofReal, I_mul_re, neg_mul]

/-- The integrand of the Fourier integral on the half-line is integrable if the function decays
faster than the exponential grows. -/
lemma integrableOn_halfLineFourier (hf : ContinuousOn f (Ici 0))
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (-(c * t))) (hω : -c < ω.im) :
    IntegrableOn (fun t : ℝ => exp (I * ω * t) * f t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => A * Real.exp (-(c + ω.im) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul A
  refine h1.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  · exact (Continuous.continuousOn (by fun_prop)).mul (hf.mono Ioi_subset_Ici_self)
  · have h2 : -(c + ω.im) * t = -(ω.im * t) + -(c * t) := by ring
    rw [norm_mul, norm_phase, h2, Real.exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb t (le_of_lt ht)) (Real.exp_pos _).le

/-- The bound `A / (c + Im ω)` of the Fourier integral on the half-line. -/
lemma norm_halfLineFourier_le (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (-(c * t)))
    (hω : -c < ω.im) : ‖halfLineFourier f ω‖ ≤ A / (c + ω.im) := by
  have h1 : IntegrableOn (fun t : ℝ => A * Real.exp (-(c + ω.im) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul A
  have h2 : ∫ t : ℝ in Ioi 0, A * Real.exp (-(c + ω.im) * t) = A / (c + ω.im) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div,
      div_neg, neg_neg, mul_one_div]
  rw [← h2]
  refine norm_integral_le_of_norm_le h1
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have h3 : -(c + ω.im) * t = -(ω.im * t) + -(c * t) := by ring
  rw [norm_mul, norm_phase, h3, Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb t (le_of_lt ht)) (Real.exp_pos _).le

/-- The Fourier integral on the half-line is differentiable with respect to the frequency in the
half-plane `Im ω > -c` if the function is bounded by a multiple of `exp (-c t)`. -/
lemma hasDerivAt_halfLineFourier (hf : ContinuousOn f (Ici 0))
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (-(c * t))) (hω : -c < ω.im) :
    HasDerivAt (halfLineFourier f) (halfLineFourier (fun t => I * t * f t) ω) ω := by
  set δ : ℝ := (c + ω.im) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hb 0 le_rfl)
    simpa using h1
  have hbound : IntegrableOn (fun t : ℝ => A * (2 / δ) * Real.exp (-(δ / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => exp (I * w * t) * f t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hf.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := fun w (t : ℝ) => exp (I * w * t) * f t)
    (F' := fun w (t : ℝ) => exp (I * w * t) * (I * t * f t)) (x₀ := ω)
    (Metric.ball_mem_nhds ω hδ0) (Eventually.of_forall hmeas)
    (integrableOn_halfLineFourier hf hb hω)
    (ContinuousOn.aestronglyMeasurable ((Continuous.continuousOn (by fun_prop)).mul
      ((Continuous.continuousOn (by fun_prop)).mul (hf.mono Ioi_subset_Ici_self)))
      measurableSet_Ioi) ?_ hbound (Eventually.of_forall fun t w _ => ?_)
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht w hw => ?_)
    have ht0 : 0 < t := ht
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (abs_lt.mp ((abs_im_le_norm (w - ω)).trans_lt hw)).1
    rw [sub_im] at h1
    have h2 : t ≤ 2 / δ * Real.exp (δ / 2 * t) := by
      have h3 := Real.add_one_le_exp (δ / 2 * t)
      calc t = 2 / δ * (δ / 2 * t) := by field_simp
        _ ≤ _ := by gcongr; linarith
    rw [norm_mul, norm_phase, norm_mul, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg ht0.le]
    calc Real.exp (-(w.im * t)) * (t * ‖f t‖)
        ≤ Real.exp (-(w.im * t)) * (2 / δ * Real.exp (δ / 2 * t) *
          (A * Real.exp (-(c * t)))) := by gcongr; exact hb t ht0.le
      _ = A * (2 / δ) * Real.exp (-(w.im * t) + δ / 2 * t + -(c * t)) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ _ := by
          gcongr
          nlinarith
  · have h1 : HasDerivAt (fun w : ℂ => I * w * t) (I * t) w := by
      simpa using ((hasDerivAt_id w).const_mul I).mul_const (t : ℂ)
    refine (h1.cexp.mul_const (f t)).congr_deriv ?_
    ring

/-- The Fourier integral of an exponential function on the half-line. -/
lemma halfLineFourier_exp {z : ℂ} (h : z.im < ω.im) :
    halfLineFourier (fun t => exp (-(I * z * t))) ω = I / (ω - z) := by
  have h1 : (I * (ω - z)).re < 0 := by
    rw [I_mul_re, sub_im]
    linarith
  have hne : ω - z ≠ 0 := fun h0 => by
    have := congrArg im h0
    rw [sub_im, zero_im] at this
    linarith
  have h2 (t : ℝ) : exp (I * ω * t) * exp (-(I * z * t)) = exp (I * (ω - z) * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [halfLineFourier]
  simp only [h2]
  rw [integral_exp_mul_complex_Ioi h1, ofReal_zero, mul_zero, exp_zero]
  have hI := I_ne_zero
  field_simp
  linear_combination -I_sq

/-!

## B. Moving the line of integration

-/

/-- Let `g` be continuous on the closed strip `a ≤ Im z ≤ b`, holomorphic in its interior and
bounded by `C / (1 + (Re z)²)`. The integrals of `g` along the two boundary lines are equal. -/
lemma integral_line_eq_of_strip {g : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g {z | a ≤ z.im ∧ z.im ≤ b})
    (hd : DifferentiableOn ℂ g {z | a < z.im ∧ z.im < b})
    (hb : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C / (1 + z.re ^ 2)) :
    ∫ x : ℝ, g (x + a * I) = ∫ x : ℝ, g (x + b * I) := by
  have hline {y : ℝ} (hy : a ≤ y) (hy' : y ≤ b) : Integrable fun x : ℝ => g (x + y * I) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable (continuousOn_univ.mp
        (hc.comp (Continuous.continuousOn (by fun_prop)) fun x _ => ?_))
      simpa using ⟨hy, hy'⟩
    · have h1 := hb (x + y * I) (by simpa using hy) (by simpa using hy')
      simpa [div_eq_mul_inv] using h1
  have hrect (R : ℝ) (hR : 0 ≤ R) :
      ‖(∫ x : ℝ in -R..R, g (x + a * I)) - ∫ x : ℝ in -R..R, g (x + b * I)‖ ≤
        2 * (C / (1 + R ^ 2) * (b - a)) := by
    have h1 := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
      ⟨-R, a⟩ ⟨R, b⟩ (hc.mono fun z hz => ?_) (hd.mono fun z hz => ?_)
    · simp only at h1
      have hside {r : ℝ} (hr : r ^ 2 = R ^ 2) :
          ‖∫ y : ℝ in a..b, g (r + y * I)‖ ≤ C / (1 + R ^ 2) * (b - a) := by
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun y : ℝ => g (r + y * I)) (a := a) (b := b) (C := C / (1 + R ^ 2))
          fun y hy => by
            rw [uIoc_of_le hab] at hy
            have h3 := hb (r + y * I) (by simpa using hy.1.le) (by simpa using hy.2)
            simpa [hr] using h3
        rwa [abs_of_nonneg (by linarith)] at h2
      have h4 : (∫ x : ℝ in -R..R, g (x + a * I)) - ∫ x : ℝ in -R..R, g (x + b * I) =
          I • (∫ y : ℝ in a..b, g (((-R : ℝ) : ℂ) + y * I)) -
            I • ∫ y : ℝ in a..b, g ((R : ℂ) + y * I) := by
        linear_combination h1
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul, two_mul]
      exact add_le_add (hside (by ring)) (hside rfl)
    · rw [uIcc_of_le hab] at hz
      exact hz.2
    · rw [min_eq_left hab, max_eq_right hab] at hz
      exact hz.2
  have h1 := (intervalIntegral_tendsto_integral (hline le_rfl hab) tendsto_neg_atTop_atBot
    tendsto_id).sub (intervalIntegral_tendsto_integral (hline hab le_rfl) tendsto_neg_atTop_atBot
    tendsto_id)
  have h2 : Tendsto (fun R : ℝ => 2 * (C / (1 + R ^ 2) * (b - a))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h4 := ((tendsto_const_nhds (x := C)).div_atTop h3).mul_const (b - a) |>.const_mul 2
    simpa using h4
  have h3 : Tendsto (fun R : ℝ => (∫ x : ℝ in -R..R, g (x + a * I)) -
      ∫ x : ℝ in -R..R, g (x + b * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 0).mono hrect) h2
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h3)

/-- The phase factor at the complex frequency `x + i η` is the product of a phase factor and a real
exponential function. -/
private lemma exp_phase_add_mul_I (x η t : ℝ) :
    exp (I * (x + η * I) * t) = exp (I * x * t) * exp (-(η * t : ℝ)) := by
  rw [← exp_add]
  congr 1
  push_cast
  linear_combination (η * t : ℂ) * I_sq

/-- The function `exp (-η t) f t` on the half-line, extended by zero to negative times. -/
private noncomputable def weightedExtension (f : ℝ → ℂ) (η : ℝ) : ℝ → ℂ :=
  (Ici 0).indicator fun t => exp (-(η * t : ℝ)) * f t

/-- The extension by zero is continuous if the function vanishes at time zero. -/
private lemma continuous_weightedExtension (hf : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0) (η : ℝ) :
    Continuous (weightedExtension f η) := by
  have h1 : weightedExtension f η =
      fun t => if 0 ≤ t then exp (-(η * t : ℝ)) * f (max t 0) else 0 := by
    funext t
    by_cases h : 0 ≤ t <;> simp [weightedExtension, h]
  rw [h1]
  have h2 : Continuous fun t : ℝ => exp (-(η * t : ℝ)) * f (max t 0) :=
    Continuous.mul (by fun_prop) (hf.comp_continuous (by fun_prop) fun t => le_max_right t 0)
  refine Continuous.if_le h2 continuous_const continuous_const continuous_id fun t ht => ?_
  simp [← ht, hf0]

/-- The extension by zero is integrable if the weight decays faster than the function grows. -/
private lemma integrable_weightedExtension (hf : ContinuousOn f (Ici 0)) {Λ η : ℝ} (hη : Λ < η)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (Λ * t)) : Integrable (weightedExtension f η) := by
  rw [weightedExtension, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have h1 := integrableOn_halfLineFourier (c := -Λ) (ω := (η * I : ℂ)) hf
    (fun t ht => by simpa using hb t ht) (by simpa using hη)
  refine h1.congr (Eventually.of_forall fun t => ?_)
  have h2 := exp_phase_add_mul_I 0 η t
  simp only [ofReal_zero, zero_add, mul_zero, zero_mul, exp_zero, one_mul] at h2
  simp only [h2]

/-- The Fourier transform of the extension by zero is the Fourier integral on the half-line at a
complex frequency with the imaginary part `η`. -/
private lemma fourier_weightedExtension (f : ℝ → ℂ) (η s : ℝ) :
    𝓕 (weightedExtension f η) s = halfLineFourier f ((-(2 * π) * s : ℝ) + η * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, halfLineFourier, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases h : 0 ≤ t
  · simp only [weightedExtension, indicator_of_mem (mem_Ici.mpr h), exp_phase_add_mul_I,
      smul_eq_mul]
    rw [← mul_assoc]
    congr 3
    push_cast
    ring
  · simp [weightedExtension, h]

/-- The inversion formula for the Fourier integral on the half-line. -/
private lemma inversion (hf : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0) {Λ η : ℝ} (hη : Λ < η)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (Λ * t))
    (hi : Integrable fun x : ℝ => halfLineFourier f (x + η * I)) {t : ℝ} (ht : 0 ≤ t) :
    f t = (2 * π : ℂ)⁻¹ *
      ∫ x : ℝ, halfLineFourier f (x + η * I) * exp (-(I * (x + η * I) * t)) := by
  have hπ := Real.pi_pos
  have hFi : Integrable (𝓕 (weightedExtension f η)) :=
    (hi.comp_mul_left' (R := -(2 * π)) (neg_ne_zero.mpr (by positivity))).congr
      (Eventually.of_forall fun s => (fourier_weightedExtension f η s).symm)
  have h1 := congrFun ((continuous_weightedExtension hf hf0 η).fourierInv_fourier_eq
    (integrable_weightedExtension hf hη hb) hFi) t
  rw [Real.fourierInv_eq'] at h1
  have h2 : ∫ s : ℝ, exp (↑(2 * π * (inner ℝ s t)) * I) • 𝓕 (weightedExtension f η) s =
      ∫ s : ℝ, (fun x : ℝ => halfLineFourier f (x + η * I) * exp (-(I * x * t)))
        (-(2 * π) * s) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [fourier_weightedExtension, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [h2, Measure.integral_comp_mul_left
    (fun x : ℝ => halfLineFourier f (x + η * I) * exp (-(I * x * t)))] at h1
  have h3 : weightedExtension f η t = exp (-(η * t : ℝ)) * f t := by
    simp [weightedExtension, ht]
  rw [h3, abs_inv, abs_neg, abs_of_pos (by positivity), real_smul] at h1
  have h4 : f t = exp ((η * t : ℝ)) * (exp (-(η * t : ℝ)) * f t) := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [h4, ← h1, mul_left_comm, ← integral_const_mul]
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_left_comm, ← exp_add]
  congr 2
  linear_combination (η * t : ℂ) * I_sq

/-- A function that is continuous on a closed horizontal strip and bounded by `C / (Re z)²` for
large `|Re z|` is bounded by a multiple of `1 / (1 + (Re z)²)` on the whole strip. -/
lemma exists_norm_le_div_one_add_sq {G : ℂ → ℂ} {a b ρ C : ℝ}
    (hGc : ContinuousOn G {z | a ≤ z.im ∧ z.im ≤ b})
    (hGb : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ρ ≤ |z.re| → ‖G z‖ ≤ C / z.re ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖G z‖ ≤ B / (1 + z.re ^ 2) := by
  set ρ' : ℝ := max ρ 1 with hρ'
  have hcomp : IsCompact (Icc (-ρ') ρ' ×ℂ Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hGc.mono fun z hz => hz.2)
  refine ⟨max (2 * |C|) (|M| * (1 + ρ' ^ 2)), by positivity, fun z h1 h2 => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_total ρ' |z.re| with h | h
  · have h3 : 1 ≤ |z.re| := (le_max_right _ _).trans h
    have h4 : 1 ≤ z.re ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h3
    have h5 := hGb z h1 h2 ((le_max_left _ _).trans h)
    have h6 : ‖G z‖ ≤ |C| / z.re ^ 2 := h5.trans (by gcongr; exact le_abs_self C)
    rw [le_div_iff₀ (by positivity)] at h6
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [norm_nonneg (G z)]
  · have h3 := (hM z ⟨abs_le.mp h, h1, h2⟩).trans (le_abs_self M)
    refine le_trans ?_ (le_max_right _ _)
    have h4 : z.re ^ 2 ≤ ρ' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    gcongr

/-- Exponential decay from a continuation of the Fourier integral. Let `f` be continuous on the
half-line with `f 0 = 0` and at most exponential growth, `|f t| ≤ A exp (Λ t)`. Let `G` be
continuous on the closed strip `-γ ≤ Im ω ≤ η`, where `η > Λ`, and holomorphic in its interior. Let
`G` be bounded by `B / (1 + (Re ω)²)` and equal to the Fourier integral of `f` on the upper
boundary. Then `|f t| ≤ B / 2 exp (-γ t)`. -/
lemma norm_le_of_continuation (hf : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    {Λ η γ B : ℝ} (hη : Λ < η) (hγη : -γ ≤ η)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (Λ * t)) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {z | -γ ≤ z.im ∧ z.im ≤ η})
    (hGd : DifferentiableOn ℂ G {z | -γ < z.im ∧ z.im < η})
    (hB : ∀ z : ℂ, -γ ≤ z.im → z.im ≤ η → ‖G z‖ ≤ B / (1 + z.re ^ 2))
    (hG : ∀ x : ℝ, halfLineFourier f (x + η * I) = G (x + η * I)) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ B / 2 * Real.exp (-(γ * t)) := by
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hB (η * I) (by simpa using hγη) (by simp))
    simpa using h1
  have hi : Integrable fun x : ℝ => halfLineFourier f (x + η * I) := by
    simp only [hG]
    refine (integrable_inv_one_add_sq.const_mul B).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable (continuousOn_univ.mp
        (hGc.comp (Continuous.continuousOn (by fun_prop)) fun x _ => ?_))
      simpa using hγη
    · have h1 := hB (x + η * I) (by simpa using hγη) (by simp)
      simpa [div_eq_mul_inv] using h1
  have hnorm (z : ℂ) : ‖exp (-(I * z * t))‖ = Real.exp (z.im * t) := by
    rw [norm_exp, neg_re, re_mul_ofReal, I_mul_re, neg_mul, neg_neg]
  have hshift := integral_line_eq_of_strip (g := fun z => G z * exp (-(I * z * t)))
    (a := -γ) (b := η) (C := B * Real.exp (η * t)) hγη
    (hGc.mul (Continuous.continuousOn (by fun_prop)))
    (hGd.mul (Differentiable.differentiableOn (by fun_prop))) (fun z h1 h2 => by
      rw [norm_mul, hnorm, mul_div_right_comm]
      exact mul_le_mul (hB z h1 h2) (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le
        (by positivity))
  rw [inversion hf hf0 hη hb hi ht]
  simp only [hG]
  rw [← hshift, norm_mul, norm_inv, norm_mul, norm_ofNat, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h1 : ‖∫ x : ℝ, G (x + (-γ : ℝ) * I) * exp (-(I * (x + (-γ : ℝ) * I) * t))‖ ≤
      ∫ x : ℝ, B * Real.exp (-(γ * t)) * (1 + x ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall fun x => ?_)
    have h2 := hB (x + (-γ : ℝ) * I) (by simp) (by simpa using hγη)
    rw [norm_mul, hnorm]
    have h3 : ((x : ℂ) + (-γ : ℝ) * I).im = -γ := by simp
    have h4 : ((x : ℂ) + (-γ : ℝ) * I).re = x := by simp
    rw [h4] at h2
    rw [h3, neg_mul]
    calc _ ≤ B / (1 + x ^ 2) * Real.exp (-(γ * t)) := by gcongr
      _ = _ := by ring
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
  calc _ ≤ (2 * π)⁻¹ * (B * Real.exp (-(γ * t)) * π) := by gcongr
    _ = _ := by
      have hπ := Real.pi_pos.ne'
      field_simp
