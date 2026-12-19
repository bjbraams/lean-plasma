/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Sheath.BohmCriterion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The profile of the potential in a sheath

The monotonic decrease of the potential from the plasma to the wall.

## i. Overview

In a planar sheath the scaled potential drop `x` obeys Poisson's equation `x'' = n_i - n_e`, where
the length is in units of the Debye length. If the electric field tends to zero where `x` tends to
zero, then `(x')² / 2` is the Sagdeev function of `x`, and the profile follows from an integral. At
the distance `s` from the wall, where the potential drop is `x_w`, the value `x` satisfies

`s = ∫ dy / √(2 S(y))` from `x` to `x_w`.

For `M ≥ 1` the function `S` is positive, so that `x` decreases with the distance. Near the edge of
the sheath `S(y)` is at most a constant times `y²`. The integral then diverges like a logarithm, and
the edge with zero field lies at infinite distance.

The same estimate shows that a solution with `x = 0` and `x' = 0` at a finite point is zero. A
sheath in this model cannot start at a regular point with zero field.

## ii. Key results

- `Plasma.sheathDistance` : The distance from the wall as a function of the potential drop.
- `Plasma.tendsto_sheathDistance` : The distance of the edge is infinite.
- `Plasma.exists_sheathProfile` : The profile for a given potential drop at the wall.
- `Plasma.sheath_eq_zero_of_zero_data` : The solution with zero data at a regular point.

## iii. Table of contents

- A. The distance from the wall
- B. The profile
- C. Zero data at a regular point

## iv. References

* K.-U. Riemann, The Bohm criterion and sheath formation. [ref: riemann_1991]
-/

@[expose] public section

namespace Plasma

open Set Filter MeasureTheory
open scoped Topology

variable {M xw : ℝ}

/-!

## A. The distance from the wall

-/

/-- The distance from the wall to the point with the potential drop `x`, for the potential drop `xw`
at the wall. The unit is the Debye length. -/
noncomputable def sheathDistance (M xw x : ℝ) : ℝ := ∫ y in x..xw, 1 / √(2 * sagdeev M y)

/-- The Sagdeev function is differentiable at positive arguments. -/
private lemma hasDerivAt_sagdeev_of_pos {x : ℝ} (hM : 1 ≤ M) (hx : 0 < x) :
    HasDerivAt (sagdeev M) (sheathIonDensity M x - Real.exp (-x)) x :=
  hasDerivAt_sagdeev (by linarith) (by positivity)

/-- The integrand is continuous at positive arguments. -/
private lemma continuousOn_integrand (hM : 1 ≤ M) :
    ContinuousOn (fun y => 1 / √(2 * sagdeev M y)) (Ioi 0) := by
  have h1 : ContinuousOn (sagdeev M) (Ioi 0) := fun x hx =>
    (hasDerivAt_sagdeev_of_pos hM hx).continuousAt.continuousWithinAt
  refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.mul h1)) fun x hx => ?_
  exact (Real.sqrt_pos.mpr (mul_pos two_pos (sagdeev_pos hM hx))).ne'

/-- The integrand of the sheath distance is integrable on intervals of positive numbers. -/
private lemma intervalIntegrable_integrand (hM : 1 ≤ M) {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    IntervalIntegrable (fun y => 1 / √(2 * sagdeev M y)) volume x x' := by
  refine ((continuousOn_integrand hM).mono fun y hy => ?_).intervalIntegrable
  exact (lt_min hx hx').trans_le hy.1

/-- The derivative of the sheath distance. -/
private lemma hasStrictDerivAt_sheathDistance (hM : 1 ≤ M) (hxw : 0 < xw) {x : ℝ} (hx : 0 < x) :
    HasStrictDerivAt (sheathDistance M xw) (-(1 / √(2 * sagdeev M x))) x :=
  intervalIntegral.integral_hasStrictDerivAt_left (intervalIntegrable_integrand hM hx hxw)
    ((continuousOn_integrand hM).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((continuousOn_integrand hM).continuousAt (Ioi_mem_nhds hx))

/-- The distance from the wall decreases with the potential drop. -/
lemma strictAntiOn_sheathDistance (hM : 1 ≤ M) (hxw : 0 < xw) :
    StrictAntiOn (sheathDistance M xw) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx =>
    (hasStrictDerivAt_sheathDistance hM hxw hx).hasDerivAt.continuousAt.continuousWithinAt)
      fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasStrictDerivAt_sheathDistance hM hxw hx).hasDerivAt.deriv, neg_lt_zero]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (sagdeev_pos hM hx)))

/-- The constant in the bound `2 S(y) ≤ C y²` for `0 ≤ y ≤ xw`. -/
private lemma two_mul_sagdeev_le (hM : 1 ≤ M) {y : ℝ} (hy : 0 ≤ y) (hyw : y ≤ xw) :
    2 * sagdeev M y ≤ (1 + xw) * y ^ 2 := by
  have hM0 : 0 < M := by linarith
  have h1 := sagdeev_le hM0 hy
  have h2 : (1 - 1 / M ^ 2) * y ^ 2 / 2 ≤ y ^ 2 / 2 := by
    have : 0 ≤ 1 / M ^ 2 * y ^ 2 := by positivity
    linarith
  have h3 : y ^ 3 / (2 * M ^ 4) ≤ xw * y ^ 2 / 2 := by
    have h4 : (1 : ℝ) ≤ M ^ 4 := one_le_pow₀ hM
    calc y ^ 3 / (2 * M ^ 4) ≤ y ^ 3 / (2 * 1) := by gcongr
      _ = y * y ^ 2 / 2 := by ring
      _ ≤ xw * y ^ 2 / 2 := by gcongr
  linarith

/-- The distance from the wall is at least a constant times the logarithm of `xw / x`. -/
lemma log_le_sheathDistance (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) (hxw : x ≤ xw) :
    1 / √(1 + xw) * Real.log (xw / x) ≤ sheathDistance M xw x := by
  have hxw0 := hx.trans_le hxw
  rw [← integral_one_div_of_pos hx hxw0, ← intervalIntegral.integral_const_mul, sheathDistance]
  refine intervalIntegral.integral_mono_on hxw ?_ (intervalIntegrable_integrand hM hx hxw0)
    fun y hy => ?_
  · refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [uIcc_of_le hxw] at hy
    have hy0 : y ≠ 0 := (hx.trans_le hy.1).ne'
    exact (continuousAt_const.mul (continuousAt_const.div continuousAt_id hy0)).continuousWithinAt
  · have hy0 := hx.trans_le hy.1
    have h1 : √(2 * sagdeev M y) ≤ √(1 + xw) * y := by
      have h2 : √(1 + xw) * y = √((1 + xw) * y ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hy0.le]
      rw [h2]
      exact Real.sqrt_le_sqrt (two_mul_sagdeev_le hM hy0.le hy.2)
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr (mul_pos two_pos (sagdeev_pos hM hy0))) h1

/-- The edge of the sheath, where the potential drop and the field are zero, is at infinite
distance. -/
lemma tendsto_sheathDistance (hM : 1 ≤ M) (hxw : 0 < xw) :
    Tendsto (sheathDistance M xw) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x => xw / x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hxw
  have h2 := (Real.tendsto_log_atTop.comp h1).const_mul_atTop
    (by positivity : 0 < 1 / √(1 + xw))
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [Ioc_mem_nhdsGT hxw] with x hx
  exact log_le_sheathDistance hM hx.1 hx.2

/-!

## B. The profile

-/

/-- For each potential drop `xw > 0` at the wall and each Mach number `M ≥ 1` there is a profile
`x(s)`, as a function of the distance `s` from the wall. The potential drop decreases from `xw` at
the wall to zero at infinity. The field is the square root of `2 S(x)`, and Poisson's equation holds
at each distance. -/
lemma exists_sheathProfile (hM : 1 ≤ M) (hxw : 0 < xw) :
    ∃ x : ℝ → ℝ, x 0 = xw ∧ (∀ s, 0 ≤ s → 0 < x s) ∧ StrictAntiOn x (Ici 0) ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ s, 0 ≤ s → HasDerivAt x (-√(2 * sagdeev M (x s))) s ∧
        HasDerivAt (fun s => -√(2 * sagdeev M (x s)))
          (sheathIonDensity M (x s) - Real.exp (-x s)) s := by
  set G := sheathDistance M xw with hG
  have hanti : StrictAntiOn G (Ioi 0) := strictAntiOn_sheathDistance hM hxw
  have hGw : G xw = 0 := by rw [hG, sheathDistance, intervalIntegral.integral_same]
  -- Each distance occurs.
  have hsurj (s : ℝ) (hs : 0 ≤ s) : s ∈ G '' Ioi 0 := by
    obtain ⟨y, hy, hys⟩ := (((tendsto_sheathDistance hM hxw).eventually_ge_atTop s).and
      (Ioc_mem_nhdsGT hxw)).exists
    have hcont : ContinuousOn G (Icc y xw) := fun z hz =>
      (hasStrictDerivAt_sheathDistance hM hxw
        (hys.1.trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt
    obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc' hys.2 hcont ⟨hGw.le.trans hs, hy⟩
    exact ⟨z, hys.1.trans_le hz.1, hzs⟩
  set x := Function.invFunOn G (Ioi 0) with hx
  have hxpos (s : ℝ) (hs : 0 ≤ s) : 0 < x s := Function.invFunOn_mem (hsurj s hs)
  have hxeq (s : ℝ) (hs : 0 ≤ s) : G (x s) = s := Function.invFunOn_eq (hsurj s hs)
  have hleft (y : ℝ) (hy : 0 < y) : x (G y) = y := hanti.injOn.leftInvOn_invFunOn hy
  have hSpos (s : ℝ) (hs : 0 ≤ s) : 0 < √(2 * sagdeev M (x s)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (sagdeev_pos hM (hxpos s hs)))
  have hderiv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt x (-√(2 * sagdeev M (x s))) s := by
    have h1 := hasStrictDerivAt_sheathDistance hM hxw (hxpos s hs)
    have h2 := h1.to_local_left_inverse (g := x)
      (neg_ne_zero.mpr (one_div_pos.mpr (hSpos s hs)).ne')
      (by filter_upwards [Ioi_mem_nhds (hxpos s hs)] with y hy using hleft y hy)
    rw [← hG, hxeq s hs] at h2
    refine h2.hasDerivAt.congr_deriv ?_
    rw [inv_neg, one_div, inv_inv]
  have hxanti : StrictAntiOn x (Ici 0) := fun s hs t ht hst => by
    by_contra hle
    have h1 := hanti.antitoneOn (hxpos s hs) (hxpos t ht) (not_lt.mp hle)
    rw [hxeq s hs, hxeq t ht] at h1
    exact absurd h1 (not_le.mpr hst)
  refine ⟨x, ?_, hxpos, hxanti, ?_, fun s hs => ⟨hderiv s hs, ?_⟩⟩
  · rw [← hGw]
    exact hleft xw hxw
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 0 (G ε) + 1, fun s hs => ?_⟩
    have hs0 : 0 ≤ s := by linarith [le_max_left 0 (G ε)]
    have hsG : G ε < s := by linarith [le_max_right 0 (G ε)]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hxpos s hs0)]
    by_contra hle
    have h1 := hanti.antitoneOn hε (hxpos s hs0) (not_lt.mp hle)
    rw [hxeq s hs0] at h1
    exact absurd h1 (not_le.mpr hsG)
  · have h1 := ((hasDerivAt_sagdeev_of_pos hM (hxpos s hs)).comp s (hderiv s hs)).const_mul 2
    have h2 := (h1.sqrt (mul_pos two_pos (sagdeev_pos hM (hxpos s hs))).ne').fun_neg
    refine h2.congr_deriv ?_
    have h3 := (hSpos s hs).ne'
    simp only [Function.comp_apply]
    field_simp

/-!

## C. Zero data at a regular point

-/

/-- A nonnegative solution of Poisson's equation on an interval is zero if the potential drop and
the field are zero at its left end. -/
lemma sheath_eq_zero_of_zero_data (hM : 1 ≤ M) {x x' : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ ξ ∈ Icc a b, HasDerivAt x (x' ξ) ξ)
    (hpoisson : ∀ ξ ∈ Icc a b,
      HasDerivAt x' (sheathIonDensity M (x ξ) - Real.exp (-x ξ)) ξ)
    (hpos : ∀ ξ ∈ Icc a b, 0 ≤ x ξ) (h0 : x a = 0) (h0' : x' a = 0) {ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    x ξ = 0 := by
  have hM0 : 0 < M := by linarith
  have hcont : ContinuousOn x (Icc a b) := fun ξ h => (hx ξ h).continuousAt.continuousWithinAt
  have hfirst : ∀ ξ ∈ Icc a b, x' ξ ^ 2 = 2 * sagdeev M (x ξ) := by
    have hd (ξ : ℝ) (h : ξ ∈ Icc a b) :
        HasDerivAt (fun ξ => x' ξ ^ 2 - 2 * sagdeev M (x ξ)) 0 ξ := by
      have h2 : 0 < 1 + 2 * x ξ / M ^ 2 := by
        have := hpos ξ h
        positivity
      have h3 := ((hpoisson ξ h).fun_pow 2).fun_sub
        (((hasDerivAt_sagdeev hM0 h2).comp ξ (hx ξ h)).const_mul 2)
      refine h3.congr_deriv ?_
      ring
    have h4 := constant_of_has_deriv_right_zero
      (fun ξ h => (hd ξ h).continuousAt.continuousWithinAt)
      (fun ξ h => (hd ξ (Ico_subset_Icc_self h)).hasDerivWithinAt)
    intro ξ h
    have h5 := h4 ξ h
    rw [h0, h0', sagdeev_zero] at h5
    linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ξ hξ)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := √(1 + (C + 1))) hcont
    (fun ξ h => (hx ξ (Ico_subset_Icc_self h)).hasDerivWithinAt) h0 (fun ξ h => ?_) ξ hξ
  have h' := Ico_subset_Icc_self h
  have h1 : x ξ ≤ C + 1 := by linarith [(le_abs_self (x ξ)).trans (hC ξ h')]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs (x ξ),
    ← Real.sqrt_mul (by positivity), hfirst ξ h']
  exact Real.sqrt_le_sqrt (two_mul_sagdeev_le hM (hpos ξ h') h1)

end Plasma
