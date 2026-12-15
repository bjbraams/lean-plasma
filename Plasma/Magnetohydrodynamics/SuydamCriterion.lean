/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The Suydam criterion

## i. Overview

In a cylindrical screw pinch with the fields `B_θ(r)` and `B_z(r)` and the pressure `p(r)` a
perturbation with the azimuthal mode number `m` and the axial wave number `k` has the radial
displacement `ξ(r)`. After minimization with respect to the other components of the displacement the
potential energy is, up to a positive factor, the integral `∫ (f ξ'² + g ξ²) dr` with the
coefficients of Newcomb. The function `F = k B_z + m B_θ / r` vanishes at a resonant radius `r_s`,
where the wave vector is perpendicular to the magnetic field. There

* `f = r³ F² / N` has a double zero, and
* `g = 2 k² r² μ₀ p' / N`, where `N = k² r² + m²`.

Trial functions `x^(-1/2) sin (ω log (x / x₀))` of the distance `x = r - r_s`, between two
successive zeros, make the energy negative if `-g > r_s³ F'² / (4 N)` at the resonant radius. In
terms of the safety factor `q = r B_z / (R₀ B_θ)` this is Suydam's condition for instability,

`p' + r B_z² (q' / q)² / (8 μ₀) < 0`.

The support of the trial function can be taken arbitrarily close to the resonant radius. The case of
equality is not decided. The formula of Newcomb for the energy is taken as given.

## ii. Key results

- `Plasma.exists_localized_trial` : Localized trial functions near a double zero of `f`.
- `Plasma.ScrewPinch.hasDerivAt_parallelWaveNumber` : The shear of the field at a resonance.
- `Plasma.ScrewPinch.suydam` : The criterion for instability.

## iii. Table of contents

- A. Localized trial functions
- B. The screw pinch
- C. The criterion

## iv. References

* W. A. Newcomb, Hydromagnetic stability of a diffuse linear pinch. [ref: newcomb_1960]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Real MeasureTheory intervalIntegral Filter Topology

/-!

## A. Localized trial functions

-/

/-- The energy `∫ (f ξ'² + g ξ²) dr` between the radii `a` and `b`. -/
noncomputable def radialEnergy (f g ξ ξ' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ r in a..b, (f r * ξ' r ^ 2 + g r * ξ r ^ 2)

/-- The trial function `sin (ω log (x / x₀)) / √x` of the distance `x = r - r_s`. -/
noncomputable def localizedTrial (ω x₀ rs r : ℝ) : ℝ := sin (ω * log ((r - rs) / x₀)) / √(r - rs)

/-- The derivative of the trial function. -/
noncomputable def localizedTrialDeriv (ω x₀ rs r : ℝ) : ℝ :=
  (ω * cos (ω * log ((r - rs) / x₀)) - sin (ω * log ((r - rs) / x₀)) / 2) /
    ((r - rs) * √(r - rs))

/-- The derivative of the phase of the trial function. -/
private lemma hasDerivAt_phase (ω : ℝ) {x₀ rs r : ℝ} (hx₀ : 0 < x₀) (hr : rs < r) :
    HasDerivAt (fun r => ω * log ((r - rs) / x₀)) (ω / (r - rs)) r := by
  have hx : r - rs ≠ 0 := (sub_pos.mpr hr).ne'
  refine ((((hasDerivAt_id' r).sub_const rs).div_const x₀).log
    (div_ne_zero hx hx₀.ne')).const_mul ω |>.congr_deriv ?_
  field_simp

/-- The function `localizedTrialDeriv` is the derivative of the trial function. -/
lemma hasDerivAt_localizedTrial (ω : ℝ) {x₀ rs r : ℝ} (hx₀ : 0 < x₀) (hr : rs < r) :
    HasDerivAt (localizedTrial ω x₀ rs) (localizedTrialDeriv ω x₀ rs r) r := by
  have hx : 0 < r - rs := sub_pos.mpr hr
  have hs : √(r - rs) ≠ 0 := (sqrt_pos.mpr hx).ne'
  have h1 := ((hasDerivAt_id' r).sub_const rs).sqrt hx.ne'
  refine ((hasDerivAt_phase ω hx₀ hr).sin.fun_div h1 hs).congr_deriv ?_
  have h2 : √(r - rs) ^ 2 = r - rs := sq_sqrt hx.le
  rw [localizedTrialDeriv, div_eq_div_iff (by positivity) (by positivity)]
  generalize sin (ω * log ((r - rs) / x₀)) = σ
  generalize cos (ω * log ((r - rs) / x₀)) = κ
  generalize √(r - rs) = y at *
  rw [← h2]
  field_simp

/-- The integral of `x² ξ'² - (1 / 4 + ω²) ξ²` between two successive zeros of the trial function
vanishes. -/
private lemma integral_localizedTrial {ω x₀ : ℝ} (rs : ℝ) (hω : 0 < ω) (hx₀ : 0 < x₀) :
    ∫ r in (rs + x₀)..(rs + x₀ * exp (π / ω)),
      ((r - rs) ^ 2 * localizedTrialDeriv ω x₀ rs r ^ 2 -
        (1 / 4 + ω ^ 2) * localizedTrial ω x₀ rs r ^ 2) = 0 := by
  have hx₁ : x₀ ≤ x₀ * exp (π / ω) := le_mul_of_one_le_right hx₀.le (one_le_exp (by positivity))
  have hu : Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω)) =
      Set.Icc (rs + x₀) (rs + x₀ * exp (π / ω)) := Set.uIcc_of_le (by linarith)
  have hpos {r : ℝ} (hr : r ∈ Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω))) : rs < r := by
    rw [hu] at hr
    linarith [hr.1]
  have hd : ∀ r ∈ Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω)), HasDerivAt
      (fun r => ω * (sin (ω * log ((r - rs) / x₀)) * cos (ω * log ((r - rs) / x₀))) -
        sin (ω * log ((r - rs) / x₀)) ^ 2 / 2)
      ((r - rs) ^ 2 * localizedTrialDeriv ω x₀ rs r ^ 2 -
        (1 / 4 + ω ^ 2) * localizedTrial ω x₀ rs r ^ 2) r := by
    intro r hr
    have hx : 0 < r - rs := sub_pos.mpr (hpos hr)
    have hθ := hasDerivAt_phase ω hx₀ (hpos hr)
    refine (((hθ.sin.fun_mul hθ.cos).const_mul ω).fun_sub
      ((hθ.sin.fun_pow 2).div_const 2)).congr_deriv ?_
    have h2 : √(r - rs) ^ 2 = r - rs := sq_sqrt hx.le
    simp only [localizedTrialDeriv, localizedTrial, div_pow, mul_pow, h2, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have hcont : ContinuousOn (fun r => (r - rs) ^ 2 * localizedTrialDeriv ω x₀ rs r ^ 2 -
      (1 / 4 + ω ^ 2) * localizedTrial ω x₀ rs r ^ 2)
      (Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω))) := by
    have h1 : ∀ r ∈ Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω)), (r - rs) / x₀ ≠ 0 := fun r hr =>
      (div_pos (sub_pos.mpr (hpos hr)) hx₀).ne'
    have h2 : ∀ r ∈ Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω)), √(r - rs) ≠ 0 := fun r hr =>
      (sqrt_pos.mpr (sub_pos.mpr (hpos hr))).ne'
    have h3 : ∀ r ∈ Set.uIcc (rs + x₀) (rs + x₀ * exp (π / ω)), (r - rs) * √(r - rs) ≠ 0 :=
      fun r hr => mul_ne_zero (sub_pos.mpr (hpos hr)).ne' (h2 r hr)
    unfold localizedTrialDeriv localizedTrial
    fun_prop (disch := assumption)
  rw [integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have h1 : ω * log ((rs + x₀ * exp (π / ω) - rs) / x₀) = π := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx₀.ne', log_exp]
    field_simp
  have h2 : ω * log ((rs + x₀ - rs) / x₀) = 0 := by
    rw [add_sub_cancel_left, div_self hx₀.ne', log_one, mul_zero]
  simp only [h1, h2, sin_pi, sin_zero]
  ring

/-- Let `f ≤ A (r - r_s)²` and `g ≤ -C` to the right of `r_s` with `4 C > A > 0`. Then arbitrarily
close to `r_s` there is an interval and a trial function that vanishes at its ends and has negative
energy. -/
theorem exists_localized_trial {f g : ℝ → ℝ} {A C rs δ : ℝ} (hA : 0 < A) (hAC : A < 4 * C)
    (hδ : 0 < δ) (hf : ContinuousOn f (Set.Ioo rs (rs + δ)))
    (hg : ContinuousOn g (Set.Ioo rs (rs + δ)))
    (hfA : ∀ r ∈ Set.Ioo rs (rs + δ), f r ≤ A * (r - rs) ^ 2)
    (hgC : ∀ r ∈ Set.Ioo rs (rs + δ), g r ≤ -C) :
    ∃ a b, rs < a ∧ a < b ∧ b < rs + δ ∧ ∃ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) ∧
      ContinuousOn ξ' (Set.Icc a b) ∧ ξ a = 0 ∧ ξ b = 0 ∧ radialEnergy f g ξ ξ' a b < 0 := by
  set ω := √((C / A - 1 / 4) / 2) with hωdef
  have hCA : 0 < C / A - 1 / 4 := by
    rw [sub_pos, lt_div_iff₀ hA]
    linarith
  have hω : 0 < ω := sqrt_pos.mpr (by linarith)
  have hω2 : A * (1 / 4 + ω ^ 2) < C := by
    rw [hωdef, sq_sqrt (by linarith)]
    have h1 : A * (C / A) = C := by field_simp
    nlinarith
  set e := exp (π / ω)
  have he : 1 < e := one_lt_exp_iff.mpr (by positivity)
  have he0 : 0 < e := exp_pos _
  set x₀ := δ / (2 * e) with hx₀def
  have hx₀ : 0 < x₀ := div_pos hδ (mul_pos two_pos he0)
  have hx₀e : x₀ * e = δ / 2 := by
    rw [hx₀def]
    field_simp
  have hlt : x₀ < x₀ * e := lt_mul_of_one_lt_right hx₀ he
  have hsub : Set.Icc (rs + x₀) (rs + x₀ * e) ⊆ Set.Ioo rs (rs + δ) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hder : ∀ r ∈ Set.Icc (rs + x₀) (rs + x₀ * e),
      HasDerivAt (localizedTrial ω x₀ rs) (localizedTrialDeriv ω x₀ rs r) r := fun r hr =>
    hasDerivAt_localizedTrial ω hx₀ (hsub hr).1
  have hξc : ContinuousOn (localizedTrial ω x₀ rs) (Set.Icc (rs + x₀) (rs + x₀ * e)) := fun r hr =>
    (hder r hr).continuousAt.continuousWithinAt
  have hξ'c : ContinuousOn (localizedTrialDeriv ω x₀ rs) (Set.Icc (rs + x₀) (rs + x₀ * e)) := by
    have h1 : ∀ r ∈ Set.Icc (rs + x₀) (rs + x₀ * e), (r - rs) / x₀ ≠ 0 := fun r hr =>
      (div_pos (sub_pos.mpr (hsub hr).1) hx₀).ne'
    have h3 : ∀ r ∈ Set.Icc (rs + x₀) (rs + x₀ * e), (r - rs) * √(r - rs) ≠ 0 := fun r hr =>
      mul_ne_zero (sub_pos.mpr (hsub hr).1).ne' (sqrt_pos.mpr (sub_pos.mpr (hsub hr).1)).ne'
    unfold localizedTrialDeriv
    fun_prop (disch := assumption)
  refine ⟨rs + x₀, rs + x₀ * e, by linarith, by linarith, by linarith, localizedTrial ω x₀ rs,
    localizedTrialDeriv ω x₀ rs, hder, hξ'c, ?_, ?_, ?_⟩
  · simp [localizedTrial, hx₀.ne']
  · have h1 : ω * log ((rs + x₀ * e - rs) / x₀) = π := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx₀.ne', log_exp]
      field_simp
    rw [localizedTrial, h1, sin_pi, zero_div]
  · have hle : rs + x₀ ≤ rs + x₀ * e := by linarith
    have hu := Set.uIcc_of_le hle
    have hc1 : ContinuousOn (fun r => (r - rs) ^ 2 * localizedTrialDeriv ω x₀ rs r ^ 2 -
        (1 / 4 + ω ^ 2) * localizedTrial ω x₀ rs r ^ 2) (Set.Icc (rs + x₀) (rs + x₀ * e)) := by
      fun_prop
    have hc2 : ContinuousOn (fun r => localizedTrial ω x₀ rs r ^ 2)
        (Set.Icc (rs + x₀) (rs + x₀ * e)) := by fun_prop
    have hc3 : ContinuousOn (fun r => f r * localizedTrialDeriv ω x₀ rs r ^ 2 +
        g r * localizedTrial ω x₀ rs r ^ 2) (Set.Icc (rs + x₀) (rs + x₀ * e)) :=
      ((hf.mono hsub).mul (hξ'c.pow 2)).add ((hg.mono hsub).mul hc2)
    rw [← hu] at hc1 hc2 hc3
    have hbound : radialEnergy f g (localizedTrial ω x₀ rs) (localizedTrialDeriv ω x₀ rs)
        (rs + x₀) (rs + x₀ * e) ≤ ∫ r in (rs + x₀)..(rs + x₀ * e),
          (A * ((r - rs) ^ 2 * localizedTrialDeriv ω x₀ rs r ^ 2 -
            (1 / 4 + ω ^ 2) * localizedTrial ω x₀ rs r ^ 2) -
              (C - A * (1 / 4 + ω ^ 2)) * localizedTrial ω x₀ rs r ^ 2) := by
      refine integral_mono_on hle hc3.intervalIntegrable
        ((hc1.intervalIntegrable.const_mul A).sub (hc2.intervalIntegrable.const_mul _))
        fun r hr => ?_
      have h1 := mul_le_mul_of_nonneg_right (hfA r (hsub hr))
        (sq_nonneg (localizedTrialDeriv ω x₀ rs r))
      have h2 := mul_le_mul_of_nonneg_right (hgC r (hsub hr)) (sq_nonneg (localizedTrial ω x₀ rs r))
      linarith
    refine hbound.trans_lt ?_
    rw [integral_sub (hc1.intervalIntegrable.const_mul A) (hc2.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_localizedTrial rs hω hx₀, mul_zero, zero_sub, neg_lt_zero]
    refine mul_pos (by linarith) (intervalIntegral_pos_of_pos_on hc2.intervalIntegrable ?_
      (by linarith))
    intro r hr
    have hx : x₀ < r - rs := by linarith [hr.1]
    have hlog : 0 < log ((r - rs) / x₀) := log_pos ((one_lt_div hx₀).mpr hx)
    have hlog2 : log ((r - rs) / x₀) < π / ω := by
      rw [log_lt_iff_lt_exp (div_pos (hx₀.trans hx) hx₀), div_lt_iff₀ hx₀]
      linarith [hr.2]
    have hs : 0 < sin (ω * log ((r - rs) / x₀)) := by
      refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [lt_div_iff₀ hω] at hlog2
      linarith
    have h3 : 0 < √(r - rs) := sqrt_pos.mpr (hx₀.trans hx)
    rw [localizedTrial]
    positivity

/-!

## B. The screw pinch

-/

/-- The profiles of a cylindrical screw pinch. -/
structure ScrewPinch where
  /-- The permeability of free space. -/
  μ₀ : ℝ
  /-- The azimuthal magnetic field. -/
  Bθ : ℝ → ℝ
  /-- The axial magnetic field. -/
  Bz : ℝ → ℝ
  /-- The derivative of the pressure. -/
  p' : ℝ → ℝ
  μ₀_pos : 0 < μ₀
  continuousOn_Bθ : ContinuousOn Bθ (Set.Ioi 0)
  continuousOn_Bz : ContinuousOn Bz (Set.Ioi 0)
  continuousOn_p' : ContinuousOn p' (Set.Ioi 0)

namespace ScrewPinch

variable (P : ScrewPinch) (k m : ℝ)

/-- The component `F = k B_z + m B_θ / r` of the magnetic field along the wave vector, multiplied by
the wave number. -/
noncomputable def parallelWaveNumber (r : ℝ) : ℝ := k * P.Bz r + m * P.Bθ r / r

/-- Newcomb's coefficient `f` of the square of the derivative of the displacement. -/
noncomputable def newcombF (r : ℝ) : ℝ :=
  r ^ 3 * P.parallelWaveNumber k m r ^ 2 / (k ^ 2 * r ^ 2 + m ^ 2)

/-- Newcomb's coefficient `g` of the square of the displacement. -/
noncomputable def newcombG (r : ℝ) : ℝ :=
  2 * k ^ 2 * r ^ 2 * P.μ₀ * P.p' r / (k ^ 2 * r ^ 2 + m ^ 2) +
    (k ^ 2 * r ^ 2 + m ^ 2 - 1) / (k ^ 2 * r ^ 2 + m ^ 2) * r * P.parallelWaveNumber k m r ^ 2 +
    2 * k ^ 2 * r ^ 3 / (k ^ 2 * r ^ 2 + m ^ 2) ^ 2 * (k * P.Bz r - m * P.Bθ r / r) *
      P.parallelWaveNumber k m r

/-- The safety factor `r B_z / (R₀ B_θ)` of a column of the length `2 π R₀`. -/
noncomputable def safetyFactor (R₀ r : ℝ) : ℝ := r * P.Bz r / (R₀ * P.Bθ r)

variable {P k m}

/-- At a resonant radius the derivative of `F` is `k B_z q' / q`. -/
lemma hasDerivAt_parallelWaveNumber {R₀ q' dBz rs : ℝ} (hR : R₀ ≠ 0) (hrs : 0 < rs)
    (hBθ : P.Bθ rs ≠ 0) (hBz : P.Bz rs ≠ 0) (hdBz : HasDerivAt P.Bz dBz rs)
    (hq : HasDerivAt (P.safetyFactor R₀) q' rs) (hres : P.parallelWaveNumber k m rs = 0) :
    HasDerivAt (P.parallelWaveNumber k m) (k * P.Bz rs * (q' / P.safetyFactor R₀ rs)) rs := by
  have hq0 : P.safetyFactor R₀ rs ≠ 0 :=
    div_ne_zero (mul_ne_zero hrs.ne' hBz) (mul_ne_zero hR hBθ)
  -- Near the resonant radius `F = B_z (k + m / (R₀ q))`.
  have hnear : P.parallelWaveNumber k m =ᶠ[𝓝 rs]
      fun r => P.Bz r * (k + m / (R₀ * P.safetyFactor R₀ r)) := by
    have h1 : ∀ᶠ r in 𝓝 rs, P.Bz r ≠ 0 := hdBz.continuousAt.eventually_ne hBz
    filter_upwards [h1, eventually_ne_nhds hrs.ne'] with r h1 h3
    rw [parallelWaveNumber, safetyFactor]
    rcases eq_or_ne (P.Bθ r) 0 with h0 | h0
    · rw [h0]
      simp [mul_comm]
    · field_simp
  have hres' : k + m / (R₀ * P.safetyFactor R₀ rs) = 0 := by
    have h1 := hnear.eq_of_nhds
    rw [hres] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hBz
  have h2 := hdBz.fun_mul ((((hq.const_mul R₀).fun_inv (mul_ne_zero hR hq0)).const_mul m).const_add
    k)
  simp only [← div_eq_mul_inv] at h2
  refine (h2.congr_of_eventuallyEq hnear).congr_deriv ?_
  rw [hres']
  have hk : k = -(m / (R₀ * P.safetyFactor R₀ rs)) := by linarith
  rw [hk]
  field_simp
  ring

/-!

## C. The criterion

-/

/-- Suydam's criterion. If `p' + r B_z² (q' / q)² / (8 μ₀) < 0` at a resonant radius then in every
neighbourhood of this radius there is a trial function with negative energy. -/
theorem suydam {R₀ q' dBz rs : ℝ} (hR : R₀ ≠ 0) (hrs : 0 < rs) (hk : k ≠ 0)
    (hBθ : P.Bθ rs ≠ 0) (hBz : P.Bz rs ≠ 0) (hdBz : HasDerivAt P.Bz dBz rs)
    (hq : HasDerivAt (P.safetyFactor R₀) q' rs) (hres : P.parallelWaveNumber k m rs = 0)
    (hcrit : P.p' rs + rs * P.Bz rs ^ 2 * (q' / P.safetyFactor R₀ rs) ^ 2 / (8 * P.μ₀) < 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b, rs < a ∧ a < b ∧ b < rs + δ ∧ ∃ ξ ξ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc a b, HasDerivAt ξ (ξ' r) r) ∧
      ContinuousOn ξ' (Set.Icc a b) ∧ ξ a = 0 ∧ ξ b = 0 ∧
        radialEnergy (P.newcombF k m) (P.newcombG k m) ξ ξ' a b < 0 := by
  have hμ := P.μ₀_pos
  have hF := hasDerivAt_parallelWaveNumber hR hrs hBθ hBz hdBz hq hres
  set φ := k * P.Bz rs * (q' / P.safetyFactor R₀ rs) with hφ
  set N := k ^ 2 * rs ^ 2 + m ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set A := rs ^ 3 * φ ^ 2 / N with hA
  set C := -(2 * k ^ 2 * rs ^ 2 * P.μ₀ * P.p' rs / N) with hC
  have hA0 : 0 ≤ A := by positivity
  have hAC : A < 4 * C := by
    have h1 : 4 * C - A = -(8 * k ^ 2 * rs ^ 2 * P.μ₀ / N * (P.p' rs +
        rs * P.Bz rs ^ 2 * (q' / P.safetyFactor R₀ rs) ^ 2 / (8 * P.μ₀))) := by
      rw [hA, hC, hφ]
      field_simp
      ring
    have h2 := mul_neg_of_pos_of_neg
      (by positivity : 0 < 8 * k ^ 2 * rs ^ 2 * P.μ₀ / N) hcrit
    linarith
  set ε := (4 * C - A) / 8 with hε
  have hε0 : 0 < ε := by linarith
  have hrs' : Set.Ioi (0 : ℝ) ∈ 𝓝 rs := Ioi_mem_nhds hrs
  have cθ : ContinuousAt P.Bθ rs := P.continuousOn_Bθ.continuousAt hrs'
  have cz : ContinuousAt P.Bz rs := P.continuousOn_Bz.continuousAt hrs'
  have cp : ContinuousAt P.p' rs := P.continuousOn_p'.continuousAt hrs'
  have cF : ContinuousAt (P.parallelWaveNumber k m) rs := hF.continuousAt
  -- The limits of the coefficients at the resonant radius.
  have hG : Tendsto (P.newcombG k m) (𝓝 rs) (𝓝 (-C)) := by
    have hval : P.newcombG k m rs = -C := by
      rw [newcombG, hres, hC, neg_neg]
      ring
    rw [← hval]
    have hne : k ^ 2 * rs ^ 2 + m ^ 2 ≠ 0 := hN0.ne'
    have hne2 : (k ^ 2 * rs ^ 2 + m ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hne3 : rs ≠ 0 := hrs.ne'
    have : ContinuousAt (P.newcombG k m) rs := by
      unfold newcombG
      fun_prop (disch := assumption)
    exact this
  have hf : Tendsto (fun r => P.newcombF k m r / (r - rs) ^ 2) (𝓝[≠] rs) (𝓝 A) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hF
    have h2 : Tendsto (fun r => r ^ 3 / (k ^ 2 * r ^ 2 + m ^ 2)) (𝓝[≠] rs) (𝓝 (rs ^ 3 / N)) := by
      have hne : k ^ 2 * rs ^ 2 + m ^ 2 ≠ 0 := hN0.ne'
      have : ContinuousAt (fun r => r ^ 3 / (k ^ 2 * r ^ 2 + m ^ 2)) rs := by
        fun_prop (disch := assumption)
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h2.mul (h1.pow 2)
    have h4 : rs ^ 3 / N * φ ^ 2 = A := by
      rw [hA]
      ring
    rw [h4] at h3
    refine h3.congr fun r => ?_
    rw [slope_def_field, hres, newcombF, sub_zero, div_pow]
    ring
  have e1 : ∀ᶠ r in 𝓝[≠] rs, P.newcombF k m r / (r - rs) ^ 2 < A + ε :=
    hf.eventually_lt_const (by linarith)
  have e2 : ∀ᶠ r in 𝓝[≠] rs, P.newcombG k m r < -C + ε :=
    (hG.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp (e1.and e2)
  have hmem {r : ℝ} (hr : r ∈ Set.Ioo rs (rs + min δ η)) :
      P.newcombF k m r / (r - rs) ^ 2 < A + ε ∧ P.newcombG k m r < -C + ε := by
    refine hball ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq, abs_of_pos (by linarith [hr.1])]
      linarith [hr.2, min_le_right δ η]
    · exact hr.1.ne'
  have hsub : Set.Ioo rs (rs + min δ η) ⊆ Set.Ioi 0 := fun r hr => hrs.trans hr.1
  have hne : ∀ r ∈ Set.Ioo rs (rs + min δ η), k ^ 2 * r ^ 2 + m ^ 2 ≠ 0 := fun r hr => by
    have : 0 < r := hsub hr
    positivity
  have hne2 : ∀ r ∈ Set.Ioo rs (rs + min δ η), (k ^ 2 * r ^ 2 + m ^ 2) ^ 2 ≠ 0 := fun r hr =>
    pow_ne_zero 2 (hne r hr)
  have hne3 : ∀ r ∈ Set.Ioo rs (rs + min δ η), r ≠ 0 := fun r hr => (hsub hr : 0 < r).ne'
  have c1 := P.continuousOn_Bθ.mono hsub
  have c2 := P.continuousOn_Bz.mono hsub
  have c3 := P.continuousOn_p'.mono hsub
  have cF' : ContinuousOn (P.parallelWaveNumber k m) (Set.Ioo rs (rs + min δ η)) := by
    unfold parallelWaveNumber
    fun_prop (disch := assumption)
  have cf : ContinuousOn (P.newcombF k m) (Set.Ioo rs (rs + min δ η)) := by
    unfold newcombF
    fun_prop (disch := assumption)
  have cg : ContinuousOn (P.newcombG k m) (Set.Ioo rs (rs + min δ η)) := by
    unfold newcombG
    fun_prop (disch := assumption)
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_localized_trial (A := A + ε) (C := C - ε)
    (by linarith) (by linarith) (lt_min hδ hη) cf cg
    (fun r hr => by
      have h := (hmem hr).1
      rw [div_lt_iff₀ (pow_pos (sub_pos.mpr hr.1) 2)] at h
      exact h.le)
    (fun r hr => by linarith [(hmem hr).2])
  exact ⟨a, b, h1, h2, h3.trans_le (by linarith [min_le_left δ η]), h4⟩

end ScrewPinch

end Plasma
