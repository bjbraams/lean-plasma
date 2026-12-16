/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Magnetohydrodynamics.SuydamCriterion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The converse of Suydam's criterion

## i. Overview

Let `r_s` be a resonant radius of a screw pinch at which the safety factor has a nonzero derivative.
If `p' + r B_z² (q' / q)² / (8 μ₀) < 0` at `r_s`, then there are trial functions of negative energy
in every neighbourhood of this radius. The present module shows that the criterion is sharp for such
trial functions. If the sum is zero or positive, and the profiles are twice differentiable, then
Newcomb's energy is nonnegative for all trial functions in a sufficiently small neighbourhood that
vanish at the ends of an interval on one side of `r_s`. In particular the marginal case, in which
the sum is zero, is stable against localized perturbations.

With `x = r - r_s` the energy near `r_s` is `∫ (f ξ'² + g ξ²) dx` with `f = A x² + O(x³)` and
`g = -C + O(x)`, and the criterion is `4 C > A`. For `4 C ≤ A` one has for the function
`w = A x / 2 + A x √x`, and for all `ξ`, the inequality `f ξ'² + g ξ² ≥ -(w ξ²)'`. The second term
of `w` compensates the errors of higher order in the coefficients.

The statement concerns only trial functions near the resonant radius. It does not exclude an
instability with an extended displacement.

## ii. Key results

- `Plasma.radialEnergy_nonneg_right` : The energy for general coefficients, right of the resonance.
- `Plasma.radialEnergy_nonneg_near` : The energy on both sides of the resonance.
- `Plasma.ScrewPinch.radialEnergy_nonneg_of_suydam` : Stability against localized perturbations.
- `Plasma.ScrewPinch.exists_localized_iff` : The criterion is necessary and sufficient.

## iii. Table of contents

- A. Coefficients with a double zero
- B. The coefficients of the screw pinch
- C. The converse

## iv. References

* W. A. Newcomb, Hydromagnetic stability of a diffuse linear pinch. [ref: newcomb_1960]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Real MeasureTheory intervalIntegral Filter Topology Asymptotics

/-!

## A. Coefficients with a double zero

-/

/-- The quadratic form in `ξ` and `ξ'` is nonnegative if `s = √x` is small. -/
private lemma marginal_form {A M s y y' : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (hs : 0 < s)
    (hs' : s * (2 * (3 * M + A)) ≤ A) :
    0 ≤ (A * (s ^ 2) ^ 2 - M * (s ^ 2) ^ 3) * y' ^ 2 + (-(A / 4) - M * s ^ 2) * y ^ 2 +
      ((A / 2 + A * (3 / 2 * s)) * y ^ 2 + (A / 2 * s ^ 2 + A * (s ^ 2 * s)) * (2 * y * y')) := by
  have hMs : 0 ≤ M * s := by positivity
  have hAs : 0 < A * s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : M * s ^ 2 ≤ A / 12 := by nlinarith
  have ha : 0 < A - M * s ^ 2 := by linarith
  -- The discriminant.
  have h2 : 0 ≤ (A - M * s ^ 2) * (A / 4 + 3 / 2 * (A * s) - M * s ^ 2) - (A / 2 + A * s) ^ 2 := by
    have e : (A - M * s ^ 2) * (A / 4 + 3 / 2 * (A * s) - M * s ^ 2) - (A / 2 + A * s) ^ 2 =
        s * (A * (A / 2 - s * (5 / 4 * M + A + 3 / 2 * (M * s))) + M * s * (M * s ^ 2)) := by ring
    rw [e]
    refine mul_nonneg hs.le (add_nonneg (mul_nonneg hA.le ?_) (by positivity))
    nlinarith
  have h3 : 0 ≤ (A - M * s ^ 2) * ((A - M * s ^ 2) * (s ^ 2 * y') ^ 2 +
      2 * (A / 2 + A * s) * (s ^ 2 * y') * y +
        (A / 4 + 3 / 2 * (A * s) - M * s ^ 2) * y ^ 2) := by
    have e : (A - M * s ^ 2) * ((A - M * s ^ 2) * (s ^ 2 * y') ^ 2 +
        2 * (A / 2 + A * s) * (s ^ 2 * y') * y +
        (A / 4 + 3 / 2 * (A * s) - M * s ^ 2) * y ^ 2) =
        ((A - M * s ^ 2) * (s ^ 2 * y') + (A / 2 + A * s) * y) ^ 2 +
          ((A - M * s ^ 2) * (A / 4 + 3 / 2 * (A * s) - M * s ^ 2) - (A / 2 + A * s) ^ 2) *
            y ^ 2 := by ring
    rw [e]
    positivity
  have h4 := nonneg_of_mul_nonneg_right h3 ha
  linarith

/-- Let `f ≥ A x² - M x³` and `g ≥ -A / 4 - M x` for small `x = r - r_s > 0`, with `A > 0`. Then the
energy is nonnegative for every trial function that vanishes at the ends of an interval to the right
of `r_s` and sufficiently close to it. -/
theorem radialEnergy_nonneg_right {f g : ℝ → ℝ} {A M rs δ : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hf : ContinuousOn f (Set.Ioo rs (rs + δ)))
    (hg : ContinuousOn g (Set.Ioo rs (rs + δ)))
    (hfA : ∀ r ∈ Set.Ioo rs (rs + δ), A * (r - rs) ^ 2 - M * (r - rs) ^ 3 ≤ f r)
    (hgA : ∀ r ∈ Set.Ioo rs (rs + δ), -(A / 4) - M * (r - rs) ≤ g r) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ a b, rs < a → a ≤ b → b < rs + δ' → ∀ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) → ContinuousOn ξ' (Set.Icc a b) →
        ξ a = 0 → ξ b = 0 → 0 ≤ radialEnergy f g ξ ξ' a b := by
  set s₀ := A / (2 * (3 * M + A)) with hs₀
  have hden : 0 < 2 * (3 * M + A) := by positivity
  have hs₀0 : 0 < s₀ := div_pos hA hden
  refine ⟨min δ (s₀ ^ 2), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  intro a b ha hab hb ξ ξ' hξ hξ' hξa hξb
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hsub : Set.Icc a b ⊆ Set.Ioo rs (rs + δ) := fun r hr =>
    ⟨ha.trans_le hr.1, by linarith [hr.2, min_le_left δ (s₀ ^ 2)]⟩
  have hx {r : ℝ} (hr : r ∈ Set.Icc a b) : 0 < r - rs := sub_pos.mpr (hsub hr).1
  have hξc : ContinuousOn ξ (Set.Icc a b) := fun r hr => (hξ r hr).continuousAt.continuousWithinAt
  -- The multiplier `w = A x / 2 + A x √x`.
  have hw : ∀ r ∈ Set.uIcc a b, HasDerivAt
      (fun r => (A / 2 * (r - rs) + A * ((r - rs) * √(r - rs))) * ξ r ^ 2)
      ((A / 2 + A * (3 / 2 * √(r - rs))) * ξ r ^ 2 +
        (A / 2 * (r - rs) + A * ((r - rs) * √(r - rs))) * (2 * ξ r * ξ' r)) r := by
    intro r hr
    rw [hu] at hr
    have h1 := (hasDerivAt_id' r).sub_const rs
    have h2 := h1.sqrt (hx hr).ne'
    refine (((h1.const_mul (A / 2)).fun_add ((h1.fun_mul h2).const_mul A)).fun_mul
      ((hξ r hr).fun_pow 2)).congr_deriv ?_
    have h3 : √(r - rs) ≠ 0 := (sqrt_pos.mpr (hx hr)).ne'
    have h4 : √(r - rs) * √(r - rs) = r - rs := mul_self_sqrt (hx hr).le
    have h5 : (r - rs) * (1 / (2 * √(r - rs))) = √(r - rs) / 2 := by
      rw [mul_one_div, div_eq_div_iff (mul_ne_zero two_ne_zero h3) two_ne_zero]
      linarith
    rw [h5]
    push_cast
    ring
  have c1 : ContinuousOn (fun r => (A / 2 + A * (3 / 2 * √(r - rs))) * ξ r ^ 2 +
      (A / 2 * (r - rs) + A * ((r - rs) * √(r - rs))) * (2 * ξ r * ξ' r)) (Set.uIcc a b) := by
    rw [hu]
    fun_prop
  have c2 : ContinuousOn (fun r => f r * ξ' r ^ 2 + g r * ξ r ^ 2) (Set.uIcc a b) := by
    rw [hu]
    exact ((hf.mono hsub).mul (hξ'.pow 2)).add ((hg.mono hsub).mul (hξc.pow 2))
  have h0 := integral_eq_sub_of_hasDerivAt hw c1.intervalIntegrable
  rw [hξa, hξb] at h0
  have h1 : 0 ≤ ∫ r in a..b, ((f r * ξ' r ^ 2 + g r * ξ r ^ 2) +
      ((A / 2 + A * (3 / 2 * √(r - rs))) * ξ r ^ 2 +
        (A / 2 * (r - rs) + A * ((r - rs) * √(r - rs))) * (2 * ξ r * ξ' r))) := by
    refine integral_nonneg hab fun r hr => ?_
    have hs : 0 < √(r - rs) := sqrt_pos.mpr (hx hr)
    have hs2 : √(r - rs) ^ 2 = r - rs := sq_sqrt (hx hr).le
    have hs3 : √(r - rs) ≤ s₀ := by
      refine sqrt_le_iff.mpr ⟨hs₀0.le, ?_⟩
      linarith [hr.2, min_le_right δ (s₀ ^ 2)]
    have h2 := marginal_form (y := ξ r) (y' := ξ' r) hA hM hs ((le_div_iff₀ hden).mp hs3)
    rw [hs2] at h2
    have h3 := mul_le_mul_of_nonneg_right (hfA r (hsub hr)) (sq_nonneg (ξ' r))
    have h4 := mul_le_mul_of_nonneg_right (hgA r (hsub hr)) (sq_nonneg (ξ r))
    linarith
  rw [integral_add c2.intervalIntegrable c1.intervalIntegrable, h0] at h1
  simpa [radialEnergy] using h1

/-- Reflection at the radius `r_s`. -/
private lemma radialEnergy_reflect (f g ξ ξ' : ℝ → ℝ) (c a b : ℝ) :
    radialEnergy (fun r => f (c - r)) (fun r => g (c - r)) (fun r => ξ (c - r))
      (fun r => -ξ' (c - r)) (c - b) (c - a) = radialEnergy f g ξ ξ' a b := by
  simp only [radialEnergy, neg_sq]
  rw [integral_comp_sub_left (fun r => f r * ξ' r ^ 2 + g r * ξ r ^ 2) c]
  simp

/-- Let `f ≥ A x² - M |x|³` and `g ≥ -A / 4 - M |x|` near `r_s`, with `x = r - r_s` and `A > 0`.
Then the energy is nonnegative for every trial function that vanishes at the ends of an interval
that is sufficiently close to `r_s` and does not contain `r_s`. -/
theorem radialEnergy_nonneg_near {f g : ℝ → ℝ} {A M rs δ : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hf : ContinuousOn f (Set.Ioo (rs - δ) (rs + δ)))
    (hg : ContinuousOn g (Set.Ioo (rs - δ) (rs + δ)))
    (hfA : ∀ r ∈ Set.Ioo (rs - δ) (rs + δ), A * (r - rs) ^ 2 - M * |r - rs| ^ 3 ≤ f r)
    (hgA : ∀ r ∈ Set.Ioo (rs - δ) (rs + δ), -(A / 4) - M * |r - rs| ≤ g r) :
    ∃ δ' > 0, ∀ a b, rs - δ' < a → a ≤ b → b < rs + δ' → rs ∉ Set.Icc a b → ∀ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) → ContinuousOn ξ' (Set.Icc a b) →
        ξ a = 0 → ξ b = 0 → 0 ≤ radialEnergy f g ξ ξ' a b := by
  have hs1 : Set.Ioo rs (rs + δ) ⊆ Set.Ioo (rs - δ) (rs + δ) := fun r hr =>
    ⟨by linarith [hr.1], hr.2⟩
  have hmap : Set.MapsTo (fun r => 2 * rs - r) (Set.Ioo rs (rs + δ))
      (Set.Ioo (rs - δ) (rs + δ)) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have habs {r : ℝ} (hr : r ∈ Set.Ioo rs (rs + δ)) : |r - rs| = r - rs :=
    abs_of_pos (sub_pos.mpr hr.1)
  have habs' (r : ℝ) : |2 * rs - r - rs| = |r - rs| := by
    rw [← abs_neg]
    congr 1
    ring
  obtain ⟨δ₁, h1, -, h1'⟩ := radialEnergy_nonneg_right hA hM hδ (hf.mono hs1) (hg.mono hs1)
    (fun r hr => by simpa [habs hr] using hfA r (hs1 hr))
    (fun r hr => by simpa [habs hr] using hgA r (hs1 hr))
  obtain ⟨δ₂, h2, -, h2'⟩ := radialEnergy_nonneg_right (f := fun r => f (2 * rs - r))
    (g := fun r => g (2 * rs - r)) hA hM hδ (hf.comp (by fun_prop) hmap)
    (hg.comp (by fun_prop) hmap)
    (fun r hr => by
      have h := hfA _ (hmap hr)
      simp only [habs', habs hr] at h
      refine le_trans (le_of_eq ?_) h
      ring)
    (fun r hr => by
      have h := hgA _ (hmap hr)
      simp only [habs', habs hr] at h
      exact h)
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun a b ha hab hb hrs ξ ξ' hξ hξ' hξa hξb => ?_⟩
  have hm1 := min_le_left δ₁ δ₂
  have hm2 := min_le_right δ₁ δ₂
  by_cases h : rs < a
  · exact h1' a b h hab (by linarith) ξ ξ' hξ hξ' hξa hξb
  · have hb' : b < rs := by
      by_contra h'
      exact hrs ⟨not_lt.mp h, not_lt.mp h'⟩
    rw [← radialEnergy_reflect f g ξ ξ' (2 * rs) a b]
    have hm : Set.MapsTo (fun r => 2 * rs - r) (Set.Icc (2 * rs - b) (2 * rs - a))
        (Set.Icc a b) := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine h2' _ _ (by linarith) (by linarith) (by linarith) _ _ (fun r hr => ?_)
      ((hξ'.comp (by fun_prop) hm).neg) (by simpa using hξb) (by simpa using hξa)
    exact ((hξ _ (hm hr)).comp r ((hasDerivAt_id' r).const_sub (2 * rs))).congr_deriv (by ring)

/-!

## B. The coefficients of the screw pinch

-/

/-- The error of the linear approximation of a function with a differentiable derivative is of the
second order. -/
private lemma isBigO_linear {F : ℝ → ℝ} {rs : ℝ} (hF : ContDiffAt ℝ 2 F rs) :
    (fun r => F r - F rs - deriv F rs * (r - rs)) =O[𝓝 rs] fun r => (r - rs) ^ 2 := by
  have hd : ∀ᶠ r in 𝓝 rs, HasDerivAt F (deriv F r) r := by
    filter_upwards [hF.eventually (by simp)] with r hr
    exact (hr.differentiableAt two_ne_zero).hasDerivAt
  have hF' : DifferentiableAt ℝ (deriv F) rs :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      ).differentiableAt one_ne_zero
  obtain ⟨C, hC⟩ := hF'.isBigO_sub.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hC)
  refine IsBigO.of_bound |C| (Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun r hr => ?_⟩)
  have hseg : Set.uIcc rs r ⊆ Metric.ball rs ε := by
    rw [← segment_eq_uIcc]
    exact (convex_ball rs ε).segment_subset (Metric.mem_ball_self hε) hr
  have hle {s : ℝ} (hs : s ∈ Set.uIcc rs r) : |s - rs| ≤ |r - rs| :=
    Set.abs_sub_left_of_mem_uIcc hs
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc rs r)
    (f := fun r => F r - F rs - deriv F rs * (r - rs)) (f' := fun s => deriv F s - deriv F rs)
    (C := |C| * |r - rs|) (x := rs) (y := r)
    (fun s hs => by
      refine HasDerivAt.hasDerivWithinAt ?_
      refine ((((hball s (hseg hs)).1.sub_const (F rs)).fun_sub
        (((hasDerivAt_id' s).sub_const rs).const_mul (deriv F rs)))).congr_deriv (by ring))
    (fun s hs => ((hball s (hseg hs)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hle hs) (abs_nonneg C)))
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [sub_self, mul_zero, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  rw [norm_pow, Real.norm_eq_abs, mul_assoc, sq]

/-- A bound of the order `x ^ n` holds with a constant in a neighbourhood. -/
private lemma exists_bound {h : ℝ → ℝ} {rs : ℝ} {n : ℕ}
    (hh : h =O[𝓝 rs] fun r => (r - rs) ^ n) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ r in 𝓝 rs, |h r| ≤ M * |r - rs| ^ n := by
  obtain ⟨C, hC, hb⟩ := hh.exists_nonneg
  refine ⟨C, hC, hb.bound.mono fun r hr => ?_⟩
  simpa only [Real.norm_eq_abs, abs_pow] using hr

namespace ScrewPinch

variable {P : ScrewPinch} {k m : ℝ}

/-- Newcomb's coefficients near a resonant radius `r_s`. With `x = r - r_s`, the derivative `φ` of
`F` at `r_s` and `N = k² r_s² + m²` one has `f = (r_s³ φ² / N) x² + O(x³)` and
`g = 2 k² r_s² μ₀ p' / N + O(x)`. -/
lemma newcomb_isBigO {rs φ : ℝ} (hrs : 0 < rs) (hk : k ≠ 0) (hBθ : ContDiffAt ℝ 2 P.Bθ rs)
    (hBz : ContDiffAt ℝ 2 P.Bz rs) (hp : DifferentiableAt ℝ P.p' rs)
    (hres : P.parallelWaveNumber k m rs = 0) (hφ : HasDerivAt (P.parallelWaveNumber k m) φ rs) :
    ((fun r => P.newcombF k m r - rs ^ 3 * φ ^ 2 / (k ^ 2 * rs ^ 2 + m ^ 2) * (r - rs) ^ 2) =O[𝓝 rs]
        fun r => (r - rs) ^ 3) ∧
      (fun r => P.newcombG k m r -
        2 * k ^ 2 * rs ^ 2 * P.μ₀ * P.p' rs / (k ^ 2 * rs ^ 2 + m ^ 2)) =O[𝓝 rs]
          fun r => (r - rs) ^ 1 := by
  have hrs' := hrs.ne'
  have hN : k ^ 2 * rs ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hN2 : (k ^ 2 * rs ^ 2 + m ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hF2 : ContDiffAt ℝ 2 (P.parallelWaveNumber k m) rs :=
    (contDiffAt_const.mul hBz).add ((contDiffAt_const.mul hBθ).div contDiffAt_id hrs')
  have dθ := hBθ.differentiableAt two_ne_zero
  have dz := hBz.differentiableAt two_ne_zero
  have dF := hφ.differentiableAt
  constructor
  · have h1 : (fun r => P.parallelWaveNumber k m r - φ * (r - rs)) =O[𝓝 rs]
        fun r => (r - rs) ^ 2 := by
      simpa [hres, hφ.deriv] using isBigO_linear hF2
    have h2 : P.parallelWaveNumber k m =O[𝓝 rs] fun r => r - rs := by
      simpa [hres] using dF.isBigO_sub
    have h3 : (fun r => P.parallelWaveNumber k m r + φ * (r - rs)) =O[𝓝 rs] fun r => r - rs :=
      h2.add ((isBigO_refl _ _).const_mul_left φ)
    have h4 : (fun r => r ^ 3 / (k ^ 2 * r ^ 2 + m ^ 2) - rs ^ 3 / (k ^ 2 * rs ^ 2 + m ^ 2))
        =O[𝓝 rs] fun r => r - rs := by
      have : DifferentiableAt ℝ (fun r => r ^ 3 / (k ^ 2 * r ^ 2 + m ^ 2)) rs := by
        fun_prop (disch := assumption)
      exact this.isBigO_sub
    have h5 := (h4.mul (h2.pow 2)).congr_right (g₂ := fun r => (r - rs) ^ 3) fun r => by ring
    have h6 := ((h1.mul h3).const_mul_left (rs ^ 3 / (k ^ 2 * rs ^ 2 + m ^ 2))).congr_right
      (g₂ := fun r => (r - rs) ^ 3) fun r => by ring
    refine (h5.add h6).congr_left fun r => ?_
    rw [newcombF]
    ring
  · have h1 : DifferentiableAt ℝ (P.newcombG k m) rs := by
      unfold newcombG
      fun_prop (disch := assumption)
    have h2 : P.newcombG k m rs =
        2 * k ^ 2 * rs ^ 2 * P.μ₀ * P.p' rs / (k ^ 2 * rs ^ 2 + m ^ 2) := by
      rw [newcombG, hres]
      ring
    simpa only [pow_one, h2] using h1.isBigO_sub

/-!

## C. The converse

-/

/-- If `p' + r B_z² (q' / q)² / (8 μ₀) ≥ 0` at a resonant radius with `q' ≠ 0`, then Newcomb's
energy is nonnegative for all trial functions that vanish at the ends of an interval that is
sufficiently close to the resonant radius and does not contain it. -/
theorem radialEnergy_nonneg_of_suydam {R₀ q' rs : ℝ} (hR : R₀ ≠ 0) (hrs : 0 < rs) (hk : k ≠ 0)
    (hBθ0 : P.Bθ rs ≠ 0) (hBz0 : P.Bz rs ≠ 0) (hBθ : ContDiffAt ℝ 2 P.Bθ rs)
    (hBz : ContDiffAt ℝ 2 P.Bz rs) (hp : DifferentiableAt ℝ P.p' rs)
    (hq : HasDerivAt (P.safetyFactor R₀) q' rs) (hq' : q' ≠ 0)
    (hres : P.parallelWaveNumber k m rs = 0)
    (hcrit : 0 ≤ P.p' rs + rs * P.Bz rs ^ 2 * (q' / P.safetyFactor R₀ rs) ^ 2 / (8 * P.μ₀)) :
    ∃ δ > 0, ∀ a b, rs - δ < a → a ≤ b → b < rs + δ → rs ∉ Set.Icc a b → ∀ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) → ContinuousOn ξ' (Set.Icc a b) →
        ξ a = 0 → ξ b = 0 → 0 ≤ radialEnergy (P.newcombF k m) (P.newcombG k m) ξ ξ' a b := by
  have hμ := P.μ₀_pos
  have hF := hasDerivAt_parallelWaveNumber hR hrs hBθ0 hBz0
    (hBz.differentiableAt two_ne_zero).hasDerivAt hq hres
  have hq0 : P.safetyFactor R₀ rs ≠ 0 :=
    div_ne_zero (mul_ne_zero hrs.ne' hBz0) (mul_ne_zero hR hBθ0)
  set φ := k * P.Bz rs * (q' / P.safetyFactor R₀ rs) with hφ
  have hφ0 : φ ≠ 0 := mul_ne_zero (mul_ne_zero hk hBz0) (div_ne_zero hq' hq0)
  set N := k ^ 2 * rs ^ 2 + m ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set A := rs ^ 3 * φ ^ 2 / N with hA
  have hA0 : 0 < A := by positivity
  set G := 2 * k ^ 2 * rs ^ 2 * P.μ₀ * P.p' rs / N with hG
  have hAG : -(A / 4) ≤ G := by
    have h1 : 4 * G + A = 8 * k ^ 2 * rs ^ 2 * P.μ₀ / N * (P.p' rs +
        rs * P.Bz rs ^ 2 * (q' / P.safetyFactor R₀ rs) ^ 2 / (8 * P.μ₀)) := by
      rw [hA, hG, hφ]
      field_simp
      ring
    have h2 : 0 ≤ 4 * G + A := h1 ▸ mul_nonneg (by positivity) hcrit
    linarith
  obtain ⟨b1, b2⟩ := newcomb_isBigO (P := P) hrs hk hBθ hBz hp hres hF
  obtain ⟨M₁, hM₁, e1⟩ := exists_bound b1
  obtain ⟨M₂, hM₂, e2⟩ := exists_bound b2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((e1.and e2).and (Ioi_mem_nhds hrs))
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Set.Ioo (rs - ε) (rs + ε) ⊆ Set.Ioi 0 := fun r hr => (hball r hr).2
  have hne3 : ∀ r ∈ Set.Ioo (rs - ε) (rs + ε), r ≠ 0 := fun r hr => (hsub hr : 0 < r).ne'
  have hne : ∀ r ∈ Set.Ioo (rs - ε) (rs + ε), k ^ 2 * r ^ 2 + m ^ 2 ≠ 0 := fun r hr => by
    have := hne3 r hr
    positivity
  have hne2 : ∀ r ∈ Set.Ioo (rs - ε) (rs + ε), (k ^ 2 * r ^ 2 + m ^ 2) ^ 2 ≠ 0 := fun r hr =>
    pow_ne_zero 2 (hne r hr)
  have c1 := P.continuousOn_Bθ.mono hsub
  have c2 := P.continuousOn_Bz.mono hsub
  have c3 := P.continuousOn_p'.mono hsub
  have cF : ContinuousOn (P.parallelWaveNumber k m) (Set.Ioo (rs - ε) (rs + ε)) := by
    unfold parallelWaveNumber
    fun_prop (disch := assumption)
  refine radialEnergy_nonneg_near (M := M₁ + M₂) hA0 (by positivity) hε ?_ ?_
    (fun r hr => ?_) (fun r hr => ?_)
  · unfold newcombF
    fun_prop (disch := assumption)
  · unfold newcombG
    fun_prop (disch := assumption)
  · have h1 := (abs_le.mp (hball r hr).1.1).1
    have h2 : 0 ≤ M₂ * |r - rs| ^ 3 := by positivity
    linarith
  · have h1 := (abs_le.mp (hball r hr).1.2).1
    have h2 : 0 ≤ M₁ * |r - rs| := by positivity
    rw [pow_one] at h1
    linarith

/-- Suydam's criterion is necessary and sufficient for the existence of localized trial functions
with negative energy. At a resonant radius with `q' ≠ 0` such functions exist in every neighbourhood
if and only if `p' + r B_z² (q' / q)² / (8 μ₀) < 0`. -/
theorem exists_localized_iff {R₀ q' rs : ℝ} (hR : R₀ ≠ 0) (hrs : 0 < rs) (hk : k ≠ 0)
    (hBθ0 : P.Bθ rs ≠ 0) (hBz0 : P.Bz rs ≠ 0) (hBθ : ContDiffAt ℝ 2 P.Bθ rs)
    (hBz : ContDiffAt ℝ 2 P.Bz rs) (hp : DifferentiableAt ℝ P.p' rs)
    (hq : HasDerivAt (P.safetyFactor R₀) q' rs) (hq' : q' ≠ 0)
    (hres : P.parallelWaveNumber k m rs = 0) :
    (∀ δ > 0, ∃ a b, rs - δ < a ∧ a < b ∧ b < rs + δ ∧ rs ∉ Set.Icc a b ∧ ∃ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) ∧
      ContinuousOn ξ' (Set.Icc a b) ∧ ξ a = 0 ∧ ξ b = 0 ∧
        radialEnergy (P.newcombF k m) (P.newcombG k m) ξ ξ' a b < 0) ↔
      P.p' rs + rs * P.Bz rs ^ 2 * (q' / P.safetyFactor R₀ rs) ^ 2 / (8 * P.μ₀) < 0 := by
  constructor
  · intro h
    by_contra hcrit
    obtain ⟨δ, hδ, h1⟩ := radialEnergy_nonneg_of_suydam hR hrs hk hBθ0 hBz0 hBθ hBz hp hq hq' hres
      (not_lt.mp hcrit)
    obtain ⟨a, b, ha, hab, hb, hn, ξ, ξ', e1, e2, e3, e4, e5⟩ := h δ hδ
    exact e5.not_ge (h1 a b ha hab.le hb hn ξ ξ' e1 e2 e3 e4)
  · intro hcrit δ hδ
    obtain ⟨a, b, ha, hab, hb, h⟩ := suydam hR hrs hk hBθ0 hBz0
      (hBz.differentiableAt two_ne_zero).hasDerivAt hq hres hcrit hδ
    exact ⟨a, b, by linarith, hab, hb, fun h' => ha.not_ge h'.1, h⟩

end ScrewPinch

end Plasma
