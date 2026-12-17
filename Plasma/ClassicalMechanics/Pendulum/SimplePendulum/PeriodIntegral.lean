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

- `ClassicalMechanics.SimplePendulum.pendulumIntegral` : The integral.
- `ClassicalMechanics.SimplePendulum.integral_mul_inv_sqrt_pendulum` : The substitution for a
  trapped particle.
- `ClassicalMechanics.SimplePendulum.pendulumIntegral_of_lt_one`,
  `ClassicalMechanics.SimplePendulum.pendulumIntegral_of_one_lt` : The values in terms of
  complete elliptic integrals.
- `ClassicalMechanics.SimplePendulum.tendsto_pendulumIntegral_zero` : The limit of small
  oscillations.
- `ClassicalMechanics.SimplePendulum.tendsto_pendulumIntegral_sub_log_left`,
  `ClassicalMechanics.SimplePendulum.tendsto_pendulumIntegral_sub_log_right` :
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

namespace ClassicalMechanics

namespace SimplePendulum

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

/-- The angle `2 arcsin (κ sin φ)` of the pendulum as a function of the angle `φ` in the
substitution `sin (θ / 2) = κ sin φ`. -/
private noncomputable def librationAngle (κ φ : ℝ) : ℝ := 2 * Real.arcsin (κ * Real.sin φ)

/-- For `0 < κ < 1` the product `κ sin φ` is between `-1` and `1`. -/
private lemma mul_sin_mem_Ioo {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (φ : ℝ) :
    κ * Real.sin φ ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hκ0]
  exact (mul_le_of_le_one_right hκ0.le (Real.abs_sin_le_one φ)).trans_lt hκ1

/-- The sine of half of the angle of the pendulum. -/
private lemma sin_librationAngle_div_two {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (φ : ℝ) :
    Real.sin (librationAngle κ φ / 2) = κ * Real.sin φ := by
  have h := mul_sin_mem_Ioo hκ0 hκ1 φ
  rw [librationAngle, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin h.1.le h.2.le]

/-- The derivative of the angle of the pendulum with respect to `φ`. -/
private lemma hasDerivAt_librationAngle {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (φ : ℝ) :
    HasDerivAt (librationAngle κ)
      (2 * (1 / √(1 - (κ * Real.sin φ) ^ 2) * (κ * Real.cos φ))) φ :=
  have h := mul_sin_mem_Ioo hκ0 hκ1 φ
  HasDerivAt.const_mul 2 (HasDerivAt.comp φ (h₂ := Real.arcsin)
    (Real.hasDerivAt_arcsin h.1.ne' h.2.ne) ((Real.hasDerivAt_sin φ).const_mul κ))

/-- The angle of the pendulum increases with `φ` between `-π / 2` and `π / 2`. -/
private lemma strictMonoOn_librationAngle {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    StrictMonoOn (librationAngle κ) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro φ hφ φ' hφ' h
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_arcsin
    (Ioo_subset_Icc_self (mul_sin_mem_Ioo hκ0 hκ1 φ))
    (Ioo_subset_Icc_self (mul_sin_mem_Ioo hκ0 hκ1 φ'))
    (mul_lt_mul_of_pos_left (Real.strictMonoOn_sin hφ hφ' h) hκ0)) two_pos

/-- The angle of the pendulum takes all values between the turning points `±2 arcsin κ`. -/
private lemma image_librationAngle {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    librationAngle κ '' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
      Ioo (-(2 * Real.arcsin κ)) (2 * Real.arcsin κ) := by
  have hπ := Real.pi_pos
  have hc : Continuous (librationAngle κ) := continuous_iff_continuousAt.mpr fun φ =>
    (hasDerivAt_librationAngle hκ0 hκ1 φ).continuousAt
  have hmono := strictMonoOn_librationAngle hκ0 hκ1
  have h1 : librationAngle κ (Real.pi / 2) = 2 * Real.arcsin κ := by simp [librationAngle]
  have h0 : librationAngle κ (-(Real.pi / 2)) = -(2 * Real.arcsin κ) := by simp [librationAngle]
  rw [← h0, ← h1]
  refine subset_antisymm ?_ (intermediate_value_Ioo (by linarith) hc.continuousOn)
  rintro _ ⟨φ, h, rfl⟩
  have h' := Ioo_subset_Icc_self h
  exact ⟨hmono (left_mem_Icc.mpr (by linarith)) h' h.1,
    hmono h' (right_mem_Icc.mpr (by linarith)) h.2⟩

/-- The integrand of `pendulumIntegral` in terms of `φ`, with the derivative of the angle of the
pendulum. -/
private lemma abs_deriv_librationAngle_smul {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |2 * (1 / √(1 - (κ * Real.sin φ) ^ 2) * (κ * Real.cos φ))| •
      (√(κ ^ 2 - Real.sin (librationAngle κ φ / 2) ^ 2))⁻¹ =
        2 * (√(1 - κ ^ 2 * Real.sin φ ^ 2))⁻¹ := by
  have h := mul_sin_mem_Ioo hκ0 hκ1 φ
  have h1 : κ ^ 2 - (κ * Real.sin φ) ^ 2 = (κ * Real.cos φ) ^ 2 := by
    rw [mul_pow, mul_pow]
    linear_combination (-κ ^ 2) * Real.sin_sq_add_cos_sq φ
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have h2 : 0 < κ * Real.cos φ := mul_pos hκ0 hcos
  have h3 : 0 < √(1 - (κ * Real.sin φ) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith [h.1, h.2]
  rw [sin_librationAngle_div_two hκ0 hκ1, h1, Real.sqrt_sq h2.le, abs_of_pos (by positivity),
    smul_eq_mul, ← mul_pow]
  field_simp

/-- The integrand of `pendulumIntegral` vanishes beyond the turning points `±2 arcsin κ`. -/
private lemma inv_sqrt_eq_zero_of_notMem {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {θ : ℝ}
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi \ Ioo (-(2 * Real.arcsin κ)) (2 * Real.arcsin κ)) :
    (√(κ ^ 2 - Real.sin (θ / 2) ^ 2))⁻¹ = 0 := by
  have h1 : κ ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_pos hκ0]
    by_contra hcon
    rw [not_le, abs_lt] at hcon
    have h2 : Real.arcsin (Real.sin (θ / 2)) = θ / 2 :=
      Real.arcsin_sin (by linarith [hθ.1.1]) (by linarith [hθ.1.2])
    have h3 : θ / 2 < Real.arcsin κ := by
      rw [← h2]
      exact Real.strictMonoOn_arcsin (Real.sin_mem_Icc _) ⟨by linarith, hκ1.le⟩ hcon.2
    have h4 : -Real.arcsin κ < θ / 2 := by
      rw [← h2, ← Real.arcsin_neg]
      exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ (Real.sin_mem_Icc _) hcon.1
    exact hθ.2 ⟨by linarith, by linarith⟩
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero]

/-- For `0 < k < 1` the substitution `sin (θ / 2) = √k sin φ` transforms the weighted integral of a
function of `sin² (θ / 2)` into an integral over the angle `φ`. -/
private lemma pendulum_substitution_aux {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IntegrableOn (fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹) (Ioc (-Real.pi) Real.pi) ∧
      ∀ g : ℝ → ℝ, ∫ θ in Ioc (-Real.pi) Real.pi,
          g (Real.sin (θ / 2) ^ 2) * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
        2 * ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          g (k * Real.sin φ ^ 2) * (√(1 - k * Real.sin φ ^ 2))⁻¹ := by
  obtain ⟨κ, hκ0, hκ1, rfl⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ κ ^ 2 = k :=
    ⟨√k, Real.sqrt_pos.mpr hk0, by rwa [Real.sqrt_lt' one_pos, one_pow], Real.sq_sqrt hk0.le⟩
  have hder (φ : ℝ) := hasDerivAt_librationAngle hκ0 hκ1 φ
  have hinj : InjOn (librationAngle κ) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ((strictMonoOn_librationAngle hκ0 hκ1).mono Ioo_subset_Icc_self).injOn
  have hsub : Ioo (-(2 * Real.arcsin κ)) (2 * Real.arcsin κ) ⊆ Ioc (-Real.pi) Real.pi :=
    fun θ hθ => by
      have h1 := Real.arcsin_le_pi_div_two κ
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  constructor
  · refine IntegrableOn.of_forall_sdiff_eq_zero ?_ measurableSet_Ioc
      fun θ hθ => inv_sqrt_eq_zero_of_notMem hκ0 hκ1 hθ
    rw [← image_librationAngle hκ0 hκ1, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo (fun φ _ => (hder φ).hasDerivWithinAt) hinj]
    exact (integrableOn_congr_fun (fun φ hφ => abs_deriv_librationAngle_smul hκ0 hκ1 hφ)
      measurableSet_Ioo).mpr ((integral_Ioo_inv_sqrt hk1).1.const_mul 2)
  · intro g
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub
      (fun θ hθ => by rw [inv_sqrt_eq_zero_of_notMem hκ0 hκ1 hθ, mul_zero]),
      ← image_librationAngle hκ0 hκ1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun φ _ => (hder φ).hasDerivWithinAt) hinj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have h := abs_deriv_librationAngle_smul hκ0 hκ1 hφ
    rw [smul_eq_mul] at h
    rw [smul_eq_mul, mul_left_comm, h, sin_librationAngle_div_two hκ0 hκ1, mul_pow]
    ring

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

end SimplePendulum

end ClassicalMechanics
