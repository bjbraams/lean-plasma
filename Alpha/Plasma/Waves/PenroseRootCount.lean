/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.PenroseCriterion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
import Alpha.Mathematics.ForMathlib.HalfPlaneRootCount
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
/-!

# The number of growing electrostatic waves

The count of unstable roots from the extrema of the distribution function.

## i. Overview

Let `F` be the weighted sum of the distribution functions of a uniform collisionless plasma, as in
`Alpha.Plasma.Waves.PenroseCriterion`, with finitely many extrema and no other zeros of `F'`. Let

`P(w) = ∫ (F(v) - F(w)) / (v - w)² dv`.

The number of growing waves with the wavenumber `k` is the number of zeros of the dielectric
function in the upper half-plane, counted with multiplicity. It is equal to

(the number of minima `w` with `P(w) > k²`) - (the number of maxima `w` with `P(w) ≥ k²`).

This is the result of Nyquist's method. The dielectric function at real phase velocities describes a
curve that crosses the real axis at the extrema of `F`, upwards at a maximum and downwards at a
minimum. The number of zeros is the number of turns of the curve about the origin.

The formula decides the stability of each wavenumber, also if `k²` is equal to a value `P(w)`. There
is a growing wave if and only if the minima outnumber the maxima in the formula. In a periodic
plasma of length `L` it applies to each of the wavenumbers `2 π m / L`.

## ii. Key results

- `Plasma.growingWaveCount` : The number of growing waves with multiplicity.
- `Plasma.growingWaveCount_add_ncard` : The number of growing waves in terms of the extrema.
- `Plasma.hasGrowingWave_iff_ncard_lt` : The criterion for each wavenumber.

## iii. Table of contents

- A. The number of growing waves
- B. The number of growing waves in terms of the extrema
- C. The criterion for each wavenumber

## iv. References

* O. Penrose, Electrostatic instabilities of a uniform non-Maxwellian plasma. [ref: penrose_1960]
* D. R. Nicholson, Introduction to Plasma Theory, on the stability of electrostatic waves.
  [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open Complex Filter Set Topology

variable {F : ℝ → ℝ}

/-!

## A. The number of growing waves

-/

/-- The number of growing waves with wavenumber `k`. This is the number of zeros of the dielectric
function in the upper half-plane, counted with multiplicity. The value is zero if there are
infinitely many zeros. -/
noncomputable def growingWaveCount (F : ℝ → ℝ) (k : ℝ) : ℕ :=
  ∑ᶠ u ∈ {u : ℂ | 0 < u.im}, analyticOrderNatAt (electrostaticDielectric F k) u

/-- The Cauchy integral of `F'` is holomorphic in the upper half-plane. -/
private lemma differentiableOn_profileCauchy (hF : IsSmoothProfile F) :
    DifferentiableOn ℂ (profileCauchy F) {u | 0 < u.im} :=
  differentiableOn_cauchyExtension hF.integrable_fourier.1 hF.integrable_fourier.2

/-- The zeros of the dielectric function are the roots of an equation for the Cauchy integral of
`F'`, with the same multiplicities. -/
private lemma growingWaveCount_eq (hF : IsSmoothProfile F) {k : ℝ} (hk : k ≠ 0) :
    growingWaveCount F k = halfPlaneRootCount (profileCauchy F) (k ^ 2 : ℝ) := by
  have hU : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const continuous_im
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 hk)
  refine finsum_mem_congr rfl fun u hu => ?_
  have hev : electrostaticDielectric F k =ᶠ[𝓝 u]
      fun w => -((k ^ 2 : ℝ) : ℂ)⁻¹ * (profileCauchy F w - (k ^ 2 : ℝ)) := by
    filter_upwards [hU.mem_nhds hu] with w hw
    rw [electrostaticDielectric,
      integral_div_sub_eq_cauchyExtension hF.integrable_ofReal_deriv hw,
      ← ofReal_pow, profileCauchy]
    field_simp
    ring
  have han : AnalyticAt ℂ (fun w => profileCauchy F w - (k ^ 2 : ℝ)) u :=
    (DifferentiableOn.analyticOnNhd (differentiableOn_profileCauchy hF) hU u hu).sub
      analyticAt_const
  rw [analyticOrderNatAt, analyticOrderAt_congr hev, ← analyticOrderNatAt]
  exact analyticOrderNatAt_const_mul han (neg_ne_zero.mpr (inv_ne_zero hk2))

/-!

## B. The number of growing waves in terms of the extrema

-/

/-- The zeros of `F'` at which `F'' > 0` are the local minima, if all zeros of `F'` are simple. -/
private lemma isLocalMin_iff (hF : IsSmoothProfile F)
    (hsimple : ∀ w, deriv F w = 0 → deriv (deriv F) w ≠ 0) (w : ℝ) :
    IsLocalMin F w ↔ deriv F w = 0 ∧ 0 < deriv (deriv F) w := by
  constructor
  · intro h
    have h1 := h.deriv_eq_zero
    exact ⟨h1, (deriv_deriv_nonneg_of_isLocalMin hF h).lt_of_ne (hsimple w h1).symm⟩
  · rintro ⟨h1, h2⟩
    exact isLocalMin_of_deriv_deriv_pos h2 h1 hF.contDiff.continuous.continuousAt

/-- The zeros of `F'` at which `F'' < 0` are the local maxima, if all zeros of `F'` are simple. -/
private lemma isLocalMax_iff (hF : IsSmoothProfile F)
    (hsimple : ∀ w, deriv F w = 0 → deriv (deriv F) w ≠ 0) (w : ℝ) :
    IsLocalMax F w ↔ deriv F w = 0 ∧ deriv (deriv F) w < 0 := by
  constructor
  · intro h
    have h1 := h.deriv_eq_zero
    refine ⟨h1, lt_of_le_of_ne ?_ (hsimple w h1)⟩
    by_contra hneg
    have hmin := isLocalMin_of_deriv_deriv_pos (not_le.mp hneg) h1
      hF.contDiff.continuous.continuousAt
    have hconst : F =ᶠ[𝓝 w] fun _ => F w := by
      filter_upwards [h, hmin] with v h2 h3 using le_antisymm h2 h3
    have h2 : deriv F =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hconst.eventuallyEq_nhds] with v hv
      rw [hv.deriv_eq, deriv_const]
    rw [h2.deriv_eq, deriv_const] at hneg
    exact hneg le_rfl
  · rintro ⟨h1, h2⟩
    exact isLocalMax_of_deriv_deriv_neg h2 h1 hF.contDiff.continuous.continuousAt

/-- The number of growing waves. Let `F'` have finitely many zeros, all of them simple. For each
wavenumber `k ≠ 0` there are finitely many growing waves. Their number with multiplicity is the
number of local minima `w` of `F` with `P(w) > k²` minus the number of local maxima with `P(w) ≥
k²`. -/
lemma growingWaveCount_add_ncard (hF : IsSmoothProfile F) (hfin : {w | deriv F w = 0}.Finite)
    (hsimple : ∀ w, deriv F w = 0 → deriv (deriv F) w ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    {u : ℂ | 0 < u.im ∧ electrostaticDielectric F k u = 0}.Finite ∧
      growingWaveCount F k + {w | IsLocalMax F w ∧ k ^ 2 ≤ penroseIntegral F w}.ncard =
        {w | IsLocalMin F w ∧ k ^ 2 < penroseIntegral F w}.ncard := by
  classical
  have hfou := hF.integrable_fourier
  have hD (w : ℝ) := exists_hasDerivWithinAt_profileCauchy hF w
  choose c _ hci hstrict using hD
  have hmem (w : ℝ) : w ∈ hfin.toFinset ↔ deriv F w = 0 := by simp
  obtain ⟨h1, h2⟩ := halfPlaneRootCount_add_card (f := profileCauchy F)
    (continuousOn_cauchyExtension hfou.1) (differentiableOn_profileCauchy hF)
    (tendsto_cauchyExtension hfou.1) hfin.toFinset (penroseIntegral F) c
    (fun w hw => (profileCauchy_eq_ofReal_iff hF).mpr ⟨(hmem w).mp hw, rfl⟩)
    (fun w hw => by
      rw [hci]
      exact mul_ne_zero Real.pi_ne_zero (hsimple w ((hmem w).mp hw)))
    (fun w _ => hstrict w)
    (fun w κ _ hwκ => (hmem w).mpr ((profileCauchy_eq_ofReal_iff hF).mp hwκ).1)
    (κ := k ^ 2) (by positivity)
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hk)
  constructor
  · refine h1.subset fun u hu => ⟨hu.1, ?_⟩
    have h3 := hu.2
    rw [electrostaticDielectric,
      integral_div_sub_eq_cauchyExtension hF.integrable_ofReal_deriv hu.1,
      sub_eq_zero, eq_comm, div_eq_one_iff_eq hk2] at h3
    rw [profileCauchy, h3, ofReal_pow]
  · have hmax : {w | IsLocalMax F w ∧ k ^ 2 ≤ penroseIntegral F w} =
        (hfin.toFinset.filter fun w => k ^ 2 ≤ penroseIntegral F w ∧ (c w).im < 0 : Finset ℝ) := by
      ext w
      simp only [mem_ofPred_eq, Finset.coe_filter, hmem, isLocalMax_iff hF hsimple, hci,
        mul_neg_iff, Real.pi_pos, Real.pi_pos.not_gt, true_and, false_and, or_false]
      tauto
    have hmin : {w | IsLocalMin F w ∧ k ^ 2 < penroseIntegral F w} =
        (hfin.toFinset.filter fun w => k ^ 2 < penroseIntegral F w ∧ 0 < (c w).im : Finset ℝ) := by
      ext w
      simp only [mem_ofPred_eq, Finset.coe_filter, hmem, isLocalMin_iff hF hsimple, hci,
        mul_pos_iff_of_pos_left Real.pi_pos]
      tauto
    rw [growingWaveCount_eq hF hk, hmax, hmin, ncard_coe_finset, ncard_coe_finset]
    exact h2

/-!

## C. The criterion for each wavenumber

-/

/-- The Penrose criterion for an arbitrary wavenumber. Let `F'` have finitely many zeros, all of
them simple. There is a growing wave with the wavenumber `k ≠ 0` if and only if the local minima `w`
of `F` with `P(w) > k²` outnumber the local maxima with `P(w) ≥ k²`. -/
lemma hasGrowingWave_iff_ncard_lt (hF : IsSmoothProfile F) (hfin : {w | deriv F w = 0}.Finite)
    (hsimple : ∀ w, deriv F w = 0 → deriv (deriv F) w ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    HasGrowingWave F k ↔ {w | IsLocalMax F w ∧ k ^ 2 ≤ penroseIntegral F w}.ncard <
      {w | IsLocalMin F w ∧ k ^ 2 < penroseIntegral F w}.ncard := by
  obtain ⟨h1, h2⟩ := growingWaveCount_add_ncard hF hfin hsimple hk
  have hset : {u : ℂ | 0 < u.im ∧ profileCauchy F u = ((k ^ 2 : ℝ) : ℂ)} ⊆
      {u : ℂ | 0 < u.im ∧ electrostaticDielectric F k u = 0} := fun u hu => by
    have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hk)
    refine ⟨hu.1, ?_⟩
    rw [electrostaticDielectric,
      integral_div_sub_eq_cauchyExtension hF.integrable_ofReal_deriv hu.1,
      ← profileCauchy, hu.2, ofReal_pow, div_self hk2, sub_self]
  have h3 := halfPlaneRootCount_eq_zero_iff (differentiableOn_profileCauchy hF) (h1.subset hset)
  rw [← growingWaveCount_eq hF hk] at h3
  have h4 : HasGrowingWave F k ↔ growingWaveCount F k ≠ 0 := by
    rw [hasGrowingWave_iff_profileCauchy hF hk, Ne, h3]
    push Not
    rfl
  rw [h4]
  omega

end Plasma
