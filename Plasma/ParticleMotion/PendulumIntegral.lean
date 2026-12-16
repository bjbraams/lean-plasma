/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
/-!

# The period integral of the pendulum

The integral that gives the period of a pendulum and its limits.

## i. Overview

The motion of a particle in a potential well proportional to `sin² (θ / 2)` is that of a pendulum.
The time of the motion is proportional to the integral of `1 / √(k - sin² (θ / 2))` over the angles
at which the radicand is positive. The number `k` is the ratio of the energy to the height of the
well.

For `0 < k < 1` the motion is an oscillation between two turning points, and the integral is
`4 K(k)` with the complete elliptic integral `K` as a function of the parameter `k`. For `k > 1` the
angle increases without bound, and the integral over one turn is `4 K(1 / k) / √k`. Near `k = 1`
both diverge as a logarithm.

The same integral appears for trapped and passing particles in a tokamak and for the flux surfaces
inside and outside a magnetic island.

## ii. Key results

- `Plasma.pendulumIntegral` : The integral.
- `Plasma.integral_mul_inv_sqrt_pendulum` : The substitution for a trapped particle.
- `Plasma.pendulumIntegral_of_lt_one`, `Plasma.pendulumIntegral_of_one_lt` : The values in terms of
  complete elliptic integrals.
- `Plasma.tendsto_pendulumIntegral_zero` : The limit of small oscillations.
- `Plasma.tendsto_pendulumIntegral_sub_log_left`, `Plasma.tendsto_pendulumIntegral_sub_log_right` :
  The asymptotic form near `k = 1`.

## iii. Table of contents

- A. Oscillations
- B. Rotations
- C. Bounds
- D. Limits

## iv. References

* NIST Digital Library of Mathematical Functions, chapter 19. [ref: nist_dlmf]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set Filter Topology Real

/-- The integral of `1 / √(k - sin² (θ / 2))` over one turn. The square root of a negative number is
zero, so only the angles with `sin² (θ / 2) < k` contribute. -/
noncomputable def pendulumIntegral (k : ℝ) : ℝ :=
  ∫ θ in Ioc (-Real.pi) Real.pi, (√(k - Real.sin (θ / 2) ^ 2))⁻¹

/-- The integral over half of a period of an even function of `sin φ`. -/
private lemma integral_Ioo_inv_sqrt {k : ℝ} (hk : k < 1) :
    IntegrableOn (fun φ => (√(1 - k * Real.sin φ ^ 2))⁻¹) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), (√(1 - k * Real.sin φ ^ 2))⁻¹ =
        2 * completeEllipticK k := by
  have hπ := Real.pi_pos
  have hpos (φ : ℝ) : 0 < 1 - k * Real.sin φ ^ 2 := completeEllipticK_radicand_pos hk φ
  have hc : Continuous fun φ => (√(1 - k * Real.sin φ ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun φ => (Real.sqrt_pos.mpr (hpos φ)).ne'
  refine ⟨(hc.integrableOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)).mono_set
    Ioo_subset_Icc_self, ?_⟩
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), (√(1 - k * Real.sin φ ^ 2))⁻¹ = completeEllipticK k := by
    rw [completeEllipticK_def]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [Real.rpow_neg (hpos φ).le, ← Real.sqrt_eq_rpow]
  have h2 : ∫ φ in -(Real.pi / 2)..(0 : ℝ), (√(1 - k * Real.sin φ ^ 2))⁻¹ =
      completeEllipticK k := by
    rw [← h1, ← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable _ _), h1, h2, two_mul]

/-!

## A. Oscillations

-/

/-- For `0 < k < 1` the substitution `sin (θ / 2) = √k sin φ` transforms the weighted integral of a
function of `sin² (θ / 2)` into an integral over the angle `φ`. -/
private lemma pendulum_substitution_aux {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IntegrableOn (fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹) (Ioc (-Real.pi) Real.pi) ∧
      ∀ g : ℝ → ℝ, ∫ θ in Ioc (-Real.pi) Real.pi,
          g (Real.sin (θ / 2) ^ 2) * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
        2 * ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          g (k * Real.sin φ ^ 2) * (√(1 - k * Real.sin φ ^ 2))⁻¹ := by
  have hπ := Real.pi_pos
  set κ := √k with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr hk0
  have hκ2 : κ ^ 2 = k := Real.sq_sqrt hk0.le
  have hκ1 : κ < 1 := by
    rw [hκ, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hk0.le hk1
  set I := Ioo (-(Real.pi / 2)) (Real.pi / 2) with hI
  set f : ℝ → ℝ := fun φ => 2 * Real.arcsin (κ * Real.sin φ) with hf
  set θc := 2 * Real.arcsin κ with hθc
  have hbound (φ : ℝ) : |κ * Real.sin φ| ≤ κ := by
    rw [abs_mul, abs_of_pos hκ0]
    exact mul_le_of_le_one_right hκ0.le (Real.abs_sin_le_one φ)
  have hmem (φ : ℝ) : κ * Real.sin φ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.mp (hbound φ)).1], by linarith [(abs_le.mp (hbound φ)).2]⟩
  have hderiv (φ : ℝ) : HasDerivAt f
      (2 * (1 / √(1 - (κ * Real.sin φ) ^ 2) * (κ * Real.cos φ))) φ :=
    HasDerivAt.const_mul 2 (HasDerivAt.comp φ (h₂ := Real.arcsin)
      (Real.hasDerivAt_arcsin (hmem φ).1.ne' (hmem φ).2.ne) ((Real.hasDerivAt_sin φ).const_mul κ))
  have hmono : StrictMonoOn f I := by
    intro φ hφ φ' hφ' h
    refine mul_lt_mul_of_pos_left ?_ two_pos
    exact Real.strictMonoOn_arcsin (Ioo_subset_Icc_self (hmem φ)) (Ioo_subset_Icc_self (hmem φ'))
      (mul_lt_mul_of_pos_left (Real.strictMonoOn_sin (Ioo_subset_Icc_self hφ)
        (Ioo_subset_Icc_self hφ') h) hκ0)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun φ => (hderiv φ).continuousAt
  have hf1 : f (Real.pi / 2) = θc := by simp [hf, hθc]
  have hf0 : f (-(Real.pi / 2)) = -θc := by simp [hf, hθc]
  have himage : f '' I = Ioo (-θc) θc := by
    rw [← hf0, ← hf1]
    refine subset_antisymm ?_ (intermediate_value_Ioo (by linarith) hfc.continuousOn)
    have hmono' : StrictMonoOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
      intro φ hφ φ' hφ' h
      exact mul_lt_mul_of_pos_left (Real.strictMonoOn_arcsin (Ioo_subset_Icc_self (hmem φ))
        (Ioo_subset_Icc_self (hmem φ')) (mul_lt_mul_of_pos_left
          (Real.strictMonoOn_sin hφ hφ' h) hκ0)) two_pos
    rintro _ ⟨φ, h, rfl⟩
    have h' := Ioo_subset_Icc_self h
    exact ⟨hmono' (left_mem_Icc.mpr (by linarith)) h' h.1,
      hmono' h' (right_mem_Icc.mpr (by linarith)) h.2⟩
  have hsin (φ : ℝ) : Real.sin (f φ / 2) = κ * Real.sin φ := by
    rw [hf, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (hmem φ).1.le (hmem φ).2.le]
  have hint : ∀ φ ∈ I, |2 * (1 / √(1 - (κ * Real.sin φ) ^ 2) * (κ * Real.cos φ))| •
      (√(k - Real.sin (f φ / 2) ^ 2))⁻¹ = 2 * (√(1 - k * Real.sin φ ^ 2))⁻¹ := by
    intro φ hφ
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    have h1 : k - (κ * Real.sin φ) ^ 2 = (κ * Real.cos φ) ^ 2 := by
      rw [mul_pow, mul_pow, hκ2]
      linear_combination (-k) * Real.sin_sq_add_cos_sq φ
    have h2 : 0 < κ * Real.cos φ := mul_pos hκ0 hcos
    have h3 : 0 < √(1 - (κ * Real.sin φ) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      nlinarith [(hmem φ).1, (hmem φ).2]
    rw [hsin, h1, Real.sqrt_sq h2.le, abs_of_pos (by positivity), smul_eq_mul,
      show 1 - k * Real.sin φ ^ 2 = 1 - (κ * Real.sin φ) ^ 2 by rw [mul_pow, hκ2]]
    field_simp
  have hi := (integral_Ioo_inv_sqrt hk1).1
  have hsub : Ioo (-θc) θc ⊆ Ioc (-Real.pi) Real.pi := by
    have h1 : θc ≤ Real.pi := by
      have := Real.arcsin_le_pi_div_two κ
      rw [hθc]
      linarith
    exact fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hzero : ∀ θ ∈ Ioc (-Real.pi) Real.pi \ Ioo (-θc) θc,
      (√(k - Real.sin (θ / 2) ^ 2))⁻¹ = 0 := by
    intro θ hθ
    have h1 : k ≤ Real.sin (θ / 2) ^ 2 := by
      rw [← hκ2, sq_le_sq, abs_of_pos hκ0]
      by_contra hcon
      rw [not_le, abs_lt] at hcon
      have hr : θ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
      have h2 : Real.arcsin (Real.sin (θ / 2)) = θ / 2 := Real.arcsin_sin hr.1 hr.2
      have h3 : θ / 2 < Real.arcsin κ := by
        rw [← h2]
        exact Real.strictMonoOn_arcsin (Real.sin_mem_Icc _) ⟨by linarith, hκ1.le⟩ hcon.2
      have h4 : -Real.arcsin κ < θ / 2 := by
        rw [← h2, ← Real.arcsin_neg]
        exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ (Real.sin_mem_Icc _) hcon.1
      exact hθ.2 ⟨by rw [hθc]; linarith, by rw [hθc]; linarith⟩
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero]
  have hon : IntegrableOn (fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹) (Ioo (-θc) θc) := by
    rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun φ _ => (hderiv φ).hasDerivWithinAt) hmono.injOn]
    exact (integrableOn_congr_fun hint measurableSet_Ioo).mpr (hi.const_mul 2)
  constructor
  · exact hon.of_forall_sdiff_eq_zero measurableSet_Ioc hzero
  · intro g
    have hintg : ∀ φ ∈ I, |2 * (1 / √(1 - (κ * Real.sin φ) ^ 2) * (κ * Real.cos φ))| •
        (g (Real.sin (f φ / 2) ^ 2) * (√(k - Real.sin (f φ / 2) ^ 2))⁻¹) =
          2 * (g (k * Real.sin φ ^ 2) * (√(1 - k * Real.sin φ ^ 2))⁻¹) := by
      intro φ hφ
      have h := hint φ hφ
      rw [smul_eq_mul] at h
      rw [smul_eq_mul, mul_left_comm, h, hsin, mul_pow, hκ2]
      ring
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub
      (fun θ hθ => by rw [hzero θ hθ, mul_zero]), ← himage,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun φ _ => (hderiv φ).hasDerivWithinAt) hmono.injOn,
      setIntegral_congr_fun measurableSet_Ioo hintg, integral_const_mul]

/-- The substitution `sin (θ / 2) = √k sin φ` in the weighted integral of a function of
`sin² (θ / 2)` for `0 < k < 1`. -/
lemma integral_mul_inv_sqrt_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (g : ℝ → ℝ) :
    ∫ θ in Ioc (-Real.pi) Real.pi,
        g (Real.sin (θ / 2) ^ 2) * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
      2 * ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        g (k * Real.sin φ ^ 2) * (√(1 - k * Real.sin φ ^ 2))⁻¹ :=
  (pendulum_substitution_aux hk0 hk1).2 g

/-- For `0 < k < 1` the integral is `4 K(k)`. -/
lemma pendulumIntegral_of_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    pendulumIntegral k = 4 * completeEllipticK k := by
  have h := integral_mul_inv_sqrt_pendulum hk0 hk1 fun _ => 1
  simp only [one_mul] at h
  rw [pendulumIntegral, h, (integral_Ioo_inv_sqrt hk1).2]
  ring

/-!

## B. Rotations

-/

/-- The integral over one turn for `k > 1`. -/
private lemma pendulumIntegral_passing_aux {k : ℝ} (hk : 1 < k) :
    Continuous (fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹) ∧
      pendulumIntegral k = 4 / √k * completeEllipticK (1 / k) := by
  have hπ := Real.pi_pos
  have hk0 : 0 < k := by linarith
  have hk1 : 1 / k < 1 := by rwa [div_lt_one hk0]
  have hc : Continuous fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.mpr (by
      nlinarith [Real.sin_sq_le_one (θ / 2)])).ne'
  refine ⟨hc, ?_⟩
  have h1 (φ : ℝ) : (√(k - Real.sin φ ^ 2))⁻¹ =
      (√k)⁻¹ * (√(1 - 1 / k * Real.sin φ ^ 2))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul hk0.le]
    congr 2
    field_simp
  rw [pendulumIntegral, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_div (fun φ => (√(k - Real.sin φ ^ 2))⁻¹) two_ne_zero]
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, neg_div, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, (integral_Ioo_inv_sqrt hk1).2, smul_eq_mul]
  ring

/-- For `k > 1` the integral is `4 K(1 / k) / √k`. -/
lemma pendulumIntegral_of_one_lt {k : ℝ} (hk : 1 < k) :
    pendulumIntegral k = 4 / √k * completeEllipticK (1 / k) := (pendulumIntegral_passing_aux hk).2

/-- The integral converges for all `k > 0` other than `k = 1`. -/
lemma integrableOn_pendulumIntegral {k : ℝ} (hk0 : 0 < k) (hk1 : k ≠ 1) :
    IntegrableOn (fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹) (Ioc (-Real.pi) Real.pi) := by
  rcases hk1.lt_or_gt with h | h
  · exact (pendulum_substitution_aux hk0 h).1
  · exact (pendulumIntegral_passing_aux h).1.integrableOn_Ioc

/-!

## C. Bounds

-/

/-- For an oscillation the integral lies between `2 π` and `2 π / √(1 - k)`. -/
lemma pendulumIntegral_mem_Icc {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    pendulumIntegral k ∈ Icc (2 * Real.pi) (2 * Real.pi / √(1 - k)) := by
  have h1 := pi_div_two_le_completeEllipticK hk0.le hk1
  have h2 := completeEllipticK_le hk0.le hk1
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h2
  rw [pendulumIntegral_of_lt_one hk0 hk1]
  refine ⟨by linarith, ?_⟩
  calc 4 * completeEllipticK k ≤ 4 * (Real.pi / 2 / √(1 - k)) := by linarith
    _ = 2 * Real.pi / √(1 - k) := by ring

/-- For a rotation the integral lies between `2 π / √k` and `2 π / √(k - 1)`. -/
lemma pendulumIntegral_mem_Icc_of_one_lt {k : ℝ} (hk : 1 < k) :
    pendulumIntegral k ∈ Icc (2 * Real.pi / √k) (2 * Real.pi / √(k - 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 / k < 1 := by rwa [div_lt_one hk0]
  have hs : 0 < √k := Real.sqrt_pos.mpr hk0
  have h1 := pi_div_two_le_completeEllipticK (by positivity) hk1
  have h2 := completeEllipticK_le (by positivity) hk1
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h2
  rw [pendulumIntegral_of_one_lt hk]
  constructor
  · calc 2 * Real.pi / √k = 4 / √k * (Real.pi / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h3 : √(k - 1) = √k * √(1 - 1 / k) := by
      rw [← Real.sqrt_mul hk0.le]
      congr 1
      field_simp
    calc 4 / √k * completeEllipticK (1 / k) ≤ 4 / √k * (Real.pi / 2 / √(1 - 1 / k)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.pi / √(k - 1) := by
          rw [h3]
          ring

/-!

## D. Limits

-/

/-- In the limit of small oscillations the integral has the value `2 π`. -/
lemma tendsto_pendulumIntegral_zero :
    Tendsto pendulumIntegral (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun k => 4 * completeEllipticK k) (𝓝[>] 0) (𝓝 (4 * completeEllipticK 0)) :=
    ((continuousAt_completeEllipticK one_pos).tendsto.const_mul 4).mono_left nhdsWithin_le_nhds
  rw [completeEllipticK_zero, show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with k hk
  exact (pendulumIntegral_of_lt_one hk.1 hk.2).symm

/-- In the limit of fast rotations the integral is `2 π / √k`. -/
lemma tendsto_sqrt_mul_pendulumIntegral_atTop :
    Tendsto (fun k => √k * pendulumIntegral k) atTop (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun k : ℝ => 4 * completeEllipticK (1 / k)) atTop
      (𝓝 (4 * completeEllipticK 0)) := by
    refine ((continuousAt_completeEllipticK one_pos).tendsto.comp ?_).const_mul 4
    exact tendsto_const_nhds.div_atTop tendsto_id
  rw [completeEllipticK_zero, show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have : √k ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [pendulumIntegral_of_one_lt hk]
  field_simp

/-- The asymptotic form `log (4 / √(1 - m))` of the complete elliptic integral at `m = 1`. -/
private lemma tendsto_completeEllipticK_sub_log :
    Tendsto (fun m => completeEllipticK m - Real.log (4 / √(1 - m))) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun m : ℝ => √m) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := Real.continuous_sqrt.tendsto 1
      rw [Real.sqrt_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      rw [mem_Iio, Real.sqrt_lt' one_pos, one_pow]
      exact hm
  refine (TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  have h2 : √m ^ 2 = m := Real.sq_sqrt hm.1.le
  simp only [Function.comp_apply, h2]
  congr 1
  rw [completeEllipticK_def, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def, h2]
  simp only [neg_div]

/-- For oscillations with `k` close to `1` the integral is `4 log (4 / √(1 - k))` up to a term that
tends to zero. -/
lemma tendsto_pendulumIntegral_sub_log_left :
    Tendsto (fun k => pendulumIntegral k - 4 * Real.log (4 / √(1 - k))) (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_completeEllipticK_sub_log.const_mul 4
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
  rw [pendulumIntegral_of_lt_one hk.1 hk.2]
  ring

/-- For rotations with `k` close to `1` the integral multiplied by `√k` is
`4 log (4 / √(1 - 1 / k))` up to a term that tends to zero. -/
lemma tendsto_pendulumIntegral_sub_log_right :
    Tendsto (fun k => √k * pendulumIntegral k - 4 * Real.log (4 / √(1 - 1 / k))) (𝓝[>] 1)
      (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ => 1 / k) (𝓝[>] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt (fun k : ℝ => 1 / k) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      have h' := h.tendsto
      rw [div_one] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      rw [mem_Iio, div_lt_one (by linarith [mem_Ioi.mp hk])]
      exact hk
  have h := (tendsto_completeEllipticK_sub_log.comp h1).const_mul 4
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have : √k ≠ 0 := (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hk])).ne'
  rw [pendulumIntegral_of_one_lt hk, Function.comp_apply]
  field_simp

end Plasma
