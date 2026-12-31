/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Alpha.Mathematics.ForMathlib.InverseSqrtIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-!

# The bounce period and the bounce action

The period of a trapped particle as the derivative of its action.

## i. Overview

A guiding center that moves along a magnetic field line with the arclength `l` has the energy
`m v² / 2 + U(l)` with the effective potential `U = μ B + q φ`. A particle with the energy `E` is
trapped between two turning points at which `U = E`. The bounce period is the time of one
oscillation, `τ = ∮ dl / |v|`, and the bounce action is `J = ∮ m |v| dl`. Both are integrals with
the speed `√(2 (E - U) / m)`.

The integrals are taken here over a fixed interval that contains the well. The square root of a
negative number is zero, so the region with `U > E` does not contribute.

The integrand of the bounce period is infinite at the turning points. The period is finite if the
turning points are simple, that is, if the force `-dU/dl` does not vanish there. In this case the
derivative of the bounce action with respect to the energy is the bounce period.

If the energy approaches the height of a maximum of `U`, the particle spends a long time near the
maximum. The period then diverges as the logarithm of the distance in energy. A maximum at each end
of the well with the second derivative `-k` contributes `√(m / k) log (1 / (Umax - E))`.

## ii. Key results

- `ClassicalMechanics.effectivePotential` : The effective potential `μ B + q φ`.
- `ClassicalMechanics.bouncePeriod`, `ClassicalMechanics.bounceAction` : The bounce period and the
  bounce action.
- `ClassicalMechanics.sub_eq_setIntegral_inv_speed` : The time of the motion between the turning
  points.
- `ClassicalMechanics.integrableOn_inv_parallelSpeed` : The bounce period is finite.
- `ClassicalMechanics.hasDerivAt_bounceAction` : The derivative of the action is the period.
- `ClassicalMechanics.tendsto_bouncePeriod_div_log` : The divergence of the period at a separatrix.

## iii. Table of contents

- A. The period and the action
- B. The time between the turning points
- C. Simple turning points
- D. The separatrix

## iv. References

* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace ClassicalMechanics

open MeasureTheory Set Filter Topology

/-!

## A. The period and the action

-/

/-- The effective potential `μ B + q φ` for the motion along a field line of a guiding center with
magnetic moment `μ` and charge `q`. The field strength `B` and the electrostatic potential `φ` are
functions of the arclength. -/
def effectivePotential (μ q : ℝ) (B φ : ℝ → ℝ) (l : ℝ) : ℝ := μ * B l + q * φ l

/-- The speed `√(2 (E - U) / m)` along the field line of a particle with energy `E`. -/
noncomputable def parallelSpeed (m : ℝ) (U : ℝ → ℝ) (E l : ℝ) : ℝ := √(2 / m * (E - U l))

/-- The bounce period `2 ∫ dl / |v|` for a well in the interval from `c` to `d`. -/
noncomputable def bouncePeriod (m : ℝ) (U : ℝ → ℝ) (c d E : ℝ) : ℝ :=
  2 * ∫ l in Icc c d, (parallelSpeed m U E l)⁻¹

/-- The bounce action `2 ∫ √(2 m (E - U)) dl` for a well in the interval from `c` to `d`. -/
noncomputable def bounceAction (m : ℝ) (U : ℝ → ℝ) (c d E : ℝ) : ℝ :=
  2 * ∫ l in Icc c d, √(2 * m * (E - U l))

variable {m E c d : ℝ} {U : ℝ → ℝ}

/-- The integrand of the bounce action is the parallel momentum `m |v|`. -/
lemma mass_mul_parallelSpeed (hm : 0 < m) (l : ℝ) :
    m * parallelSpeed m U E l = √(2 * m * (E - U l)) := by
  have h1 : 2 * m * (E - U l) = m ^ 2 * (2 / m * (E - U l)) := by field_simp
  rw [h1, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, parallelSpeed]

/-- The parallel speed is `√(2 / m) √(E - U)`. -/
private lemma parallelSpeed_eq (hm : 0 < m) (l : ℝ) :
    parallelSpeed m U E l = √(2 / m) * √(E - U l) := Real.sqrt_mul (by positivity) _

/-!

## B. The time between the turning points

-/

/-- The time in which a particle moves from the turning point `a` to the turning point `b` is the
integral of the inverse speed. -/
lemma sub_eq_setIntegral_inv_speed {x v : ℝ → ℝ} {a b t₀ t₁ : ℝ} (hm : 0 < m) (ht : t₀ ≤ t₁)
    (hx : ∀ t, HasDerivAt x (v t) t) (hE : ∀ t, m * v t ^ 2 / 2 + U (x t) = E)
    (hv : ∀ t ∈ Ioo t₀ t₁, 0 < v t) (ha : x t₀ = a) (hb : x t₁ = b) :
    t₁ - t₀ = ∫ l in Ioo a b, (parallelSpeed m U E l)⁻¹ := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hmono : StrictMonoOn x (Icc t₀ t₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t₀ t₁) hxc.continuousOn
      (f' := v) (fun t _ => (hx t).hasDerivWithinAt) fun t h => hv t ?_
    rwa [interior_Icc] at h
  have himage : x '' Ioo t₀ t₁ = Ioo a b := by
    rw [← ha, ← hb]
    refine subset_antisymm ?_ (intermediate_value_Ioo ht hxc.continuousOn)
    rintro _ ⟨t, h, rfl⟩
    have h' := Ioo_subset_Icc_self h
    exact ⟨hmono (left_mem_Icc.mpr ht) h' h.1, hmono h' (right_mem_Icc.mpr ht) h.2⟩
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hx t).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self)]
  have h1 : ∀ t ∈ Ioo t₀ t₁, |v t| • (parallelSpeed m U E (x t))⁻¹ = 1 := by
    intro t h
    have hvt := hv t h
    have h2 : 2 / m * (E - U (x t)) = v t ^ 2 := by
      rw [← hE t]
      field_simp
      ring
    rw [parallelSpeed, h2, Real.sqrt_sq hvt.le, abs_of_pos hvt, smul_eq_mul,
      mul_inv_cancel₀ hvt.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le ht]

/-- The bounce period is twice the time in which the particle moves between the turning points. The
interval from `c` to `d` may extend beyond the turning points if the motion is not possible
there. -/
lemma bouncePeriod_eq_two_mul_sub {x v : ℝ → ℝ} {a b t₀ t₁ : ℝ} (hm : 0 < m) (ht : t₀ ≤ t₁)
    (hx : ∀ t, HasDerivAt x (v t) t) (hE : ∀ t, m * v t ^ 2 / 2 + U (x t) = E)
    (hv : ∀ t ∈ Ioo t₀ t₁, 0 < v t) (ha : x t₀ = a) (hb : x t₁ = b) (hca : c ≤ a) (hbd : b ≤ d)
    (hout : ∀ l ∈ Icc c d, l ∉ Ioo a b → E ≤ U l) :
    bouncePeriod m U c d E = 2 * (t₁ - t₀) := by
  rw [sub_eq_setIntegral_inv_speed hm ht hx hE hv ha hb, bouncePeriod]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hca hbd)) fun l hl => ?_
  rw [parallelSpeed, Real.sqrt_eq_zero_of_nonpos, inv_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hout l hl.1 hl.2))

/-!

## C. Simple turning points

-/

/-- The integral for the bounce period converges if the turning points are simple. -/
lemma integrableOn_inv_parallelSpeed (hm : 0 < m) (hU : ContinuousOn U (Icc c d))
    (hturn : ∀ l ∈ Icc c d, U l = E → ∃ U', U' ≠ 0 ∧ HasDerivAt U U' l) :
    IntegrableOn (fun l => (parallelSpeed m U E l)⁻¹) (Icc c d) := by
  refine Integrable.mono' ((integrableOn_inv_sqrt_abs_sub hU hturn).const_mul (√(2 / m))⁻¹)
    ((((continuousOn_const.mul (continuousOn_const.sub hU)).sqrt).aemeasurable
      measurableSet_Icc).inv).aestronglyMeasurable (.of_forall fun l => ?_)
  rw [parallelSpeed_eq hm, mul_inv, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt (E - U l) 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, inv_zero]
    positivity
  · rw [abs_of_pos h]

/-- The derivative of the bounce action with respect to the energy is the bounce period, if the
turning points are simple. -/
lemma hasDerivAt_bounceAction (hm : 0 < m) (hU : ContinuousOn U (Icc c d))
    (hturn : ∀ l ∈ Icc c d, U l = E → ∃ U', U' ≠ 0 ∧ HasDerivAt U U' l) :
    HasDerivAt (bounceAction m U c d) (bouncePeriod m U c d E) E := by
  have h := ((hasDerivAt_setIntegral_sqrt_sub hU hturn).const_mul √(2 * m)).const_mul 2
  have h1 : bounceAction m U c d = fun E => 2 * (√(2 * m) * ∫ l in Icc c d, √(E - U l)) := by
    funext E
    simp only [bounceAction, Real.sqrt_mul (by positivity : 0 ≤ 2 * m), integral_const_mul]
  rw [h1]
  refine h.congr_deriv ?_
  rw [bouncePeriod, ← integral_const_mul]
  congr 2
  funext l
  have h2 : √(2 * m) = m * √(2 / m) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    congr 1
    field_simp
  have h3 : √(2 / m) * √(2 / m) = 2 / m := Real.mul_self_sqrt (by positivity)
  rw [parallelSpeed_eq hm, h2, mul_inv, mul_inv]
  have h5 : m * √(2 / m) * 2⁻¹ = (√(2 / m))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    calc m * √(2 / m) * 2⁻¹ * √(2 / m) = m * 2⁻¹ * (√(2 / m) * √(2 / m)) := by ring
      _ = 1 := by rw [h3]; field_simp
  rw [← h5]
  ring

/-- The derivative of the bounce action is the bounce period for the motion in the effective
potential `μ B + q φ`, if the force `-(μ dB/dl + q dφ/dl)` does not vanish at the turning points. -/
lemma hasDerivAt_bounceAction_effectivePotential {μ q : ℝ} {B φ B' φ' : ℝ → ℝ} (hm : 0 < m)
    (hB : ∀ l, HasDerivAt B (B' l) l) (hφ : ∀ l, HasDerivAt φ (φ' l) l)
    (hturn : ∀ l ∈ Icc c d, effectivePotential μ q B φ l = E → μ * B' l + q * φ' l ≠ 0) :
    HasDerivAt (bounceAction m (effectivePotential μ q B φ) c d)
      (bouncePeriod m (effectivePotential μ q B φ) c d E) E := by
  have h (l : ℝ) : HasDerivAt (effectivePotential μ q B φ) (μ * B' l + q * φ' l) l :=
    ((hB l).const_mul μ).add ((hφ l).const_mul q)
  exact hasDerivAt_bounceAction hm (fun l _ => (h l).continuousAt.continuousWithinAt)
    fun l hl hE => ⟨_, hturn l hl hE, h l⟩

/-!

## D. The separatrix

-/

/-- The part of the integral on one side of the well for a potential `W` with a maximum at `0`. -/
private lemma tendsto_half {W : ℝ → ℝ} {k L Umax : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hW : ContDiff ℝ 2 W) (h0 : W 0 = Umax) (h1 : deriv W 0 = 0) (h2 : deriv (deriv W) 0 = -k)
    (hlt : ∀ y ∈ Ioc 0 L, W y < Umax) :
    Tendsto (fun E => (∫ y in Icc 0 L, (√(E - W y))⁻¹) / Real.log (1 / (Umax - E))) (𝓝[<] Umax)
      (𝓝 (√(2 * k))⁻¹) ∧
      (∀ᶠ E in 𝓝[<] Umax, IntegrableOn (fun y => (√(E - W y))⁻¹) (Icc 0 L)) ∧
      ¬IntegrableOn (fun y => (√(Umax - W y))⁻¹) (Icc 0 L) := by
  have hd (y : ℝ) : HasDerivAt (fun y => Umax - W y) (-deriv W y) y :=
    ((hW.differentiable two_ne_zero y).hasDerivAt).const_sub Umax
  have hslope : Tendsto (fun y => -deriv W y / y) (𝓝[>] 0) (𝓝 k) := by
    have h3 : HasDerivAt (deriv W) (-k) 0 := by
      rw [← h2]
      exact (hW.differentiable_deriv_two 0).hasDerivAt
    have h4 := h3.tendsto_slope_zero_right.neg
    simp only [zero_add, h1, sub_zero, smul_eq_mul, neg_neg] at h4
    refine h4.congr fun y => ?_
    ring
  have hc : ContinuousOn (fun y => Umax - W y) (Icc 0 L) :=
    (continuous_const.sub hW.continuous).continuousOn
  have h := tendsto_setIntegral_inv_sqrt_div_log hL hk hc (by rw [h0, sub_self])
    (fun y hy => sub_pos.mpr (hlt y hy)) (.of_forall hd) hslope
  have hE : Tendsto (fun E => Umax - E) (𝓝[<] Umax) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (continuous_sub_left Umax).tendsto Umax
      simp only [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with E hE
      exact sub_pos.mpr hE
  have hshift (E y : ℝ) : Umax - W y - (Umax - E) = E - W y := by ring
  refine ⟨?_, ?_, not_integrableOn_inv_sqrt hL hk hc (by rw [h0, sub_self])
    (fun y hy => sub_pos.mpr (hlt y hy)) (.of_forall hd) hslope⟩
  · refine (h.comp hE).congr fun E => ?_
    simp only [Function.comp_apply, hshift]
  · have h3 := hE.eventually (eventually_integrableOn_inv_sqrt_sub hL hk hc (by rw [h0, sub_self])
      (fun y hy => sub_pos.mpr (hlt y hy)) (.of_forall hd) hslope)
    simpa only [hshift] using h3

/-- The logarithmic divergence of the bounce period at a separatrix. The effective potential `U` has
maxima of the same height `Umax` at the ends `c` and `d` of the well with the second derivatives
`-k₁` and `-k₂`. For `E → Umax` from below the bounce period is
`(√(m / k₁) + √(m / k₂)) log (1 / (Umax - E))` to leading order. -/
lemma tendsto_bouncePeriod_div_log {Umax k₁ k₂ : ℝ} (hm : 0 < m) (hcd : c < d)
    (hU : ContDiff ℝ 2 U) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc0 : U c = Umax) (hd0 : U d = Umax)
    (hc1 : deriv U c = 0) (hd1 : deriv U d = 0) (hc2 : deriv (deriv U) c = -k₁)
    (hd2 : deriv (deriv U) d = -k₂) (hlt : ∀ l ∈ Ioo c d, U l < Umax) :
    Tendsto (fun E => bouncePeriod m U c d E / Real.log (1 / (Umax - E))) (𝓝[<] Umax)
      (𝓝 (√(m / k₁) + √(m / k₂))) := by
  set L := (d - c) / 2 with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  obtain ⟨h1, h1i, -⟩ := tendsto_half (W := fun y => U (c + y)) hL hk₁
    (hU.comp (contDiff_const.add contDiff_id)) (by rw [add_zero, hc0])
    (by rw [deriv_comp_const_add, add_zero, hc1])
    (by
      have h : (deriv fun y => U (c + y)) = fun y => deriv U (c + y) :=
        funext fun y => deriv_comp_const_add U c y
      rw [h, deriv_comp_const_add, add_zero, hc2])
    (fun y hy => hlt _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  obtain ⟨h2, h2i, -⟩ := tendsto_half (W := fun y => U (d - y)) hL hk₂
    (hU.comp (contDiff_const.sub contDiff_id)) (by rw [sub_zero, hd0])
    (by rw [deriv_comp_const_sub, sub_zero, hd1, neg_zero])
    (by
      have h : (deriv fun y => U (d - y)) = fun y => -deriv U (d - y) :=
        funext fun y => deriv_comp_const_sub U d y
      rw [h, deriv.fun_neg, deriv_comp_const_sub, sub_zero, hd2, neg_neg])
    (fun y hy => hlt _ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hlim := ((h1.add h2).const_mul (2 * (√(2 / m))⁻¹))
  have hcoef {k : ℝ} (hk : 0 < k) : 2 * (√(2 / m))⁻¹ * (√(2 * k))⁻¹ = √(m / k) := by
    have h3 : m / k = (2 : ℝ) ^ 2 * ((2 / m)⁻¹ * (2 * k)⁻¹) := by field_simp
    rw [h3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : 0 ≤ (2 / m)⁻¹), Real.sqrt_inv, Real.sqrt_inv, mul_assoc]
  rw [mul_add, hcoef hk₁, hcoef hk₂] at hlim
  refine hlim.congr' ?_
  filter_upwards [h1i, h2i] with E hi1 hi2
  have hmid : c + L = d - L := by rw [hLdef]; ring
  have hi1' := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi1
  have hi2' := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi2
  have hj1 : IntervalIntegrable (fun l => (√(E - U l))⁻¹) volume c (c + L) := by
    simpa [add_comm] using hi1'.comp_sub_right c
  have hj2 : IntervalIntegrable (fun l => (√(E - U l))⁻¹) volume (c + L) d := by
    rw [hmid]
    simpa using (hi2'.comp_sub_left d).symm
  have hsplit : ∫ l in Icc c d, (√(E - U l))⁻¹ =
      (∫ y in Icc 0 L, (√(E - U (c + y)))⁻¹) + ∫ y in Icc 0 L, (√(E - U (d - y)))⁻¹ := by
    simp only [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hcd.le, ← intervalIntegral.integral_of_le hL.le,
      ← intervalIntegral.integral_of_le hL.le,
      ← intervalIntegral.integral_add_adjacent_intervals hj1 hj2,
      intervalIntegral.integral_comp_add_left (fun l => (√(E - U l))⁻¹),
      intervalIntegral.integral_comp_sub_left (fun l => (√(E - U l))⁻¹), add_zero, sub_zero, hmid]
  have hper : bouncePeriod m U c d E = 2 * ((√(2 / m))⁻¹ * ∫ l in Icc c d, (√(E - U l))⁻¹) := by
    simp only [bouncePeriod, parallelSpeed_eq hm, mul_inv, integral_const_mul]
  rw [hper, hsplit]
  ring

/-- At the energy of the separatrix the integral for the bounce period diverges. This means
that the particle does not reach the maximum of the effective potential in a finite time, which is
not proved here. -/
lemma not_integrableOn_inv_parallelSpeed {Umax k : ℝ} (hm : 0 < m) (hcd : c < d)
    (hU : ContDiff ℝ 2 U) (hk : 0 < k) (hc0 : U c = Umax) (hc1 : deriv U c = 0)
    (hc2 : deriv (deriv U) c = -k) (hlt : ∀ l ∈ Ioo c d, U l < Umax) :
    ¬IntegrableOn (fun l => (parallelSpeed m U Umax l)⁻¹) (Icc c d) := by
  intro h
  set L := (d - c) / 2 with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  refine (tendsto_half (W := fun y => U (c + y)) hL hk
    (hU.comp (contDiff_const.add contDiff_id)) (by rw [add_zero, hc0])
    (by rw [deriv_comp_const_add, add_zero, hc1])
    (by
      have h : (deriv fun y => U (c + y)) = fun y => deriv U (c + y) :=
        funext fun y => deriv_comp_const_add U c y
      rw [h, deriv_comp_const_add, add_zero, hc2])
    (fun y hy => hlt _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2.2 ?_
  have h1 : IntegrableOn (fun l => (√(Umax - U l))⁻¹) (Icc c d) := by
    have h2 := h.const_mul √(2 / m)
    refine h2.congr (.of_forall fun l => ?_)
    have h3 : √(2 / m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [parallelSpeed_eq hm, mul_inv, mul_inv_cancel_left₀ h3]
  have h2 : IntervalIntegrable (fun l => (√(Umax - U l))⁻¹) volume c (c + L) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (h1.mono_set (Icc_subset_Icc_right (by linarith)))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp (by
    simpa [add_comm] using h2.comp_add_right c)

end ClassicalMechanics
