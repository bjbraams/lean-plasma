/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-!

# Averages over rotations of a plane and the action of a closed curve

Solution of the equation for a derivative along rotations with a parameter.

## i. Overview

The plane with the coordinates `z` and `p` is rotated about the origin, and `r` is a parameter. For
a continuously differentiable function `F (z, p, r)` whose averages over the circles about the
origin vanish, this file constructs a continuously differentiable function `g` whose derivative
along the rotation is `F`.

For a function `x (z, r)` with continuous second derivatives the integral
`J = ∮ p dx = ∫ (z cos s + p sin s) x (z cos s + p sin s, r) ds`
over the circle through `(z, p)` is the area enclosed by the curve with the coordinates `x` and
`p`. It is invariant under rotations. The combination
`(∂x/∂z) (∂J/∂r) - (∂J/∂z) (∂x/∂r)`
has average zero over each circle. It is therefore the derivative of a function along the rotation.
This is the first step of averaging for an oscillation in a potential well that changes slowly.

## ii. Key results

- `phaseRotation` : The rotation.
- `exists_fderiv_rotation_eq` : Solution of the equation for the derivative along the rotation.
- `circleAction` : The area enclosed by a closed curve.
- `fderiv_circleAction_rotation` : The area is invariant under rotations.
- `exists_circleAction_corrector` : The function that corrects the action to first order.
- `circleAction_eq_setIntegral` : The action as an integral over the position.

## iii. Table of contents

- A. Averages over rotations
- B. The action

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Set Real

/-!

## A. Averages over rotations

-/

/-- The rotation of the first two coordinates through the angle `s`. The third coordinate is a
parameter. -/
noncomputable def phaseRotation (q : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * cos s + q.2.1 * sin s, -(q.1 * sin s) + q.2.1 * cos s, q.2.2)

/-- The integral `∫ (z cos s + p sin s) x (z cos s + p sin s, r) ds` over a full turn. It is the
area `∮ p dx` enclosed by the curve with the coordinates `x (z, r)` and `p`, where `(z, p)` runs
through the circle about the origin. -/
noncomputable def circleAction (x : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..2 * π, (phaseRotation q s).1 * x ((phaseRotation q s).1, q.2.2)

/-- The rotation through the angle zero is the identity. -/
lemma phaseRotation_zero (q : ℝ × ℝ × ℝ) : phaseRotation q 0 = q := by
  simp [phaseRotation]

/-- Rotations compose by addition of the angles. -/
lemma phaseRotation_phaseRotation (q : ℝ × ℝ × ℝ) (s t : ℝ) :
    phaseRotation (phaseRotation q t) s = phaseRotation q (t + s) := by
  simp only [phaseRotation, cos_add, sin_add, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- The rotation has the period `2 π`. -/
lemma phaseRotation_add_two_pi (q : ℝ × ℝ × ℝ) (s : ℝ) :
    phaseRotation q (s + 2 * π) = phaseRotation q s := by
  simp [phaseRotation]

/-- The derivative of the rotation with respect to the angle. -/
lemma hasDerivAt_phaseRotation (q : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (phaseRotation q) ((phaseRotation q s).2.1, -(phaseRotation q s).1, 0) s := by
  have h1 := ((hasDerivAt_cos s).const_mul q.1).fun_add ((hasDerivAt_sin s).const_mul q.2.1)
  have h2 := ((hasDerivAt_sin s).const_mul q.1).fun_neg.fun_add
    ((hasDerivAt_cos s).const_mul q.2.1)
  refine (h1.prodMk (h2.prodMk (hasDerivAt_const s q.2.2))).congr_deriv ?_
  simp only [phaseRotation, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- The rotation is a smooth function of the point and the angle. -/
private lemma contDiff_phaseRotation {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (ℝ × ℝ × ℝ) × ℝ => phaseRotation p.1 p.2 := by
  unfold phaseRotation
  fun_prop

/-- The rotation of a fixed point is a continuous function of the angle. -/
private lemma continuous_phaseRotation (q : ℝ × ℝ × ℝ) : Continuous (phaseRotation q) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_phaseRotation q s).continuousAt

/-- The integral over a full turn does not depend on the starting point on the circle. -/
lemma integral_phaseRotation_phaseRotation (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) (t : ℝ) :
    ∫ s in (0 : ℝ)..2 * π, F (phaseRotation (phaseRotation q t) s) =
      ∫ s in (0 : ℝ)..2 * π, F (phaseRotation q s) := by
  simp only [phaseRotation_phaseRotation]
  rw [intervalIntegral.integral_comp_add_left (fun s => F (phaseRotation q s)) t]
  have hp : Function.Periodic (fun s => F (phaseRotation q s)) (2 * π) := fun s => by
    simp only [phaseRotation_add_two_pi]
  simpa using hp.intervalIntegral_add_eq t 0

/-- The derivative of an integral over a full turn with respect to a parameter. -/
private lemma fderiv_integral_apply {f : (ℝ × ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (q w : ℝ × ℝ × ℝ) : fderiv ℝ (fun q => ∫ s in (0 : ℝ)..2 * π, f (q, s)) q w =
      ∫ s in (0 : ℝ)..2 * π, fderiv ℝ f (q, s) (w, 0) := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc]
  rw [(hasFDerivAt_setIntegral_of_contDiff (μ := volume) hf isCompact_Icc q).fderiv,
    ContinuousLinearMap.integral_apply]
  · rfl
  · refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_comp continuous_const

/-- If the averages of `F` over the circles about the origin vanish, then `F` is the derivative
along the rotation of a continuously differentiable function. -/
lemma exists_fderiv_rotation_eq {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hmean : ∀ q, ∫ s in (0 : ℝ)..2 * π, F (phaseRotation q s) = 0) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ q, fderiv ℝ g q (q.2.1, -q.1, 0) = F q := by
  set G : ℝ × ℝ × ℝ → ℝ := fun q => ∫ s in (0 : ℝ)..2 * π, s * F (phaseRotation q s) with hG
  have hG1 : ContDiff ℝ 1 G := ContDiff.parametric_intervalIntegral (n := 1)
    (f := fun p : (ℝ × ℝ × ℝ) × ℝ => p.2 * F (phaseRotation p.1 p.2))
    (contDiff_snd.mul (hF.comp contDiff_phaseRotation))
  refine ⟨fun q => (2 * π)⁻¹ * G q, contDiff_const.mul hG1, fun q => ?_⟩
  have hGd := (hG1.differentiable one_ne_zero q).hasFDerivAt
  set φ : ℝ → ℝ := fun s => F (phaseRotation q s) with hφ
  have hφc : Continuous φ := hF.continuous.comp (continuous_phaseRotation q)
  have hφp (s : ℝ) : φ (s + 2 * π) = φ s := by simp only [hφ, phaseRotation_add_two_pi]
  have hi (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable a b
  have hshift (t : ℝ) : G (phaseRotation q t) =
      (∫ u in (0 : ℝ)..t + 2 * π, u * φ u) - ∫ u in (0 : ℝ)..t, u * φ u := by
    have h1 : G (phaseRotation q t) = ∫ s in (0 : ℝ)..2 * π, ((t + s) - t) * φ (t + s) := by
      simp only [hG, hφ, phaseRotation_phaseRotation, add_sub_cancel_left]
    have h2 : ∫ u in t..t + 2 * π, φ u = 0 := by
      have h3 := hmean (phaseRotation q t)
      simp only [phaseRotation_phaseRotation] at h3
      rw [intervalIntegral.integral_comp_add_left (fun u => F (phaseRotation q u)) t] at h3
      simpa using h3
    rw [h1, intervalIntegral.integral_comp_add_left (fun u => (u - t) * φ u) t, add_zero]
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (hi _ (by fun_prop) _ _) (hi _ (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, h2, mul_zero, sub_zero,
      intervalIntegral.integral_interval_sub_left (hi _ (by fun_prop) _ _) (hi _ (by fun_prop) _ _)]
  have hc : Continuous fun u => u * φ u := by fun_prop
  have hprim (a : ℝ) : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, u * φ u) (a * φ a) a :=
    intervalIntegral.integral_hasDerivAt_right (hi _ hc _ _) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt
  have hd1 : HasDerivAt (fun t => G (phaseRotation q t)) (2 * π * F q) 0 := by
    have h1 := (hprim (0 + 2 * π)).comp_add_const 0 (2 * π)
    have h2 := (h1.fun_sub (hprim 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hshift)
    refine h2.congr_deriv ?_
    rw [hφp]
    simp only [hφ, phaseRotation_zero]
    ring
  have hd2 : HasDerivAt (fun t => G (phaseRotation q t)) (fderiv ℝ G q (q.2.1, -q.1, 0)) 0 := by
    have h1 := hasDerivAt_phaseRotation q 0
    rw [phaseRotation_zero] at h1
    exact hGd.comp_hasDerivAt_of_eq 0 h1 (phaseRotation_zero q).symm
  have h3 := hd2.unique hd1
  rw [(hGd.const_mul (2 * π)⁻¹).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, h3]
  have := pi_pos.ne'
  field_simp

/-!

## B. The action

-/

variable {x : ℝ × ℝ → ℝ}

/-- The integrand of the action has the regularity of the function `x`. -/
private lemma contDiff_integrand {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n fun p : (ℝ × ℝ × ℝ) × ℝ =>
      (phaseRotation p.1 p.2).1 * x ((phaseRotation p.1 p.2).1, p.1.2.2) := by
  have h := (contDiff_phaseRotation (n := n)).fst
  exact h.mul (hx.comp (h.prodMk (by fun_prop)))

/-- The action has the regularity of the function `x`. -/
lemma contDiff_circleAction {n : ℕ∞} (hx : ContDiff ℝ n x) : ContDiff ℝ n (circleAction x) :=
  ContDiff.parametric_intervalIntegral (contDiff_integrand hx)

/-- The action is the same at all points of a circle. -/
lemma circleAction_phaseRotation (x : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) (t : ℝ) :
    circleAction x (phaseRotation q t) = circleAction x q :=
  integral_phaseRotation_phaseRotation (fun q => q.1 * x (q.1, q.2.2)) q t

/-- The derivative of the action along the rotation vanishes. -/
lemma fderiv_circleAction_rotation (hx : ContDiff ℝ 1 x) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (circleAction x) q (q.2.1, -q.1, 0) = 0 := by
  have h1 := hasDerivAt_phaseRotation q 0
  rw [phaseRotation_zero] at h1
  have h2 : HasDerivAt (fun t => circleAction x (phaseRotation q t))
      (fderiv ℝ (circleAction x) q (q.2.1, -q.1, 0)) 0 :=
    ((contDiff_circleAction (n := 1) hx).differentiable one_ne_zero q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 h1 (phaseRotation_zero q).symm
  simp only [circleAction_phaseRotation] at h2
  exact h2.unique (hasDerivAt_const 0 _)

/-- The derivative of the action with respect to the parameter. -/
lemma fderiv_circleAction_param (hx : ContDiff ℝ 1 x) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (circleAction x) q (0, 0, 1) =
      ∫ s in (0 : ℝ)..2 * π, (phaseRotation q s).1 *
        fderiv ℝ x ((phaseRotation q s).1, q.2.2) (0, 1) := by
  refine (fderiv_integral_apply (contDiff_integrand hx) q (0, 0, 1)).trans ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : HasDerivAt (fun r : ℝ => ((q.1, q.2.1, r), s)) (((0, 0, 1), 0) : (ℝ × ℝ × ℝ) × ℝ)
      q.2.2 := ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        (hasDerivAt_id _))).prodMk (hasDerivAt_const _ _)
  have h2 := (((contDiff_integrand hx).differentiable one_ne_zero (q, s)).hasFDerivAt
    |>.comp_hasDerivAt q.2.2 h1)
  have h3 : HasDerivAt (fun r : ℝ => (phaseRotation q s).1 * x ((phaseRotation q s).1, r))
      ((phaseRotation q s).1 * fderiv ℝ x ((phaseRotation q s).1, q.2.2) (0, 1)) q.2.2 :=
    ((hx.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt q.2.2
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).const_mul _
  exact h2.unique h3

/-- The derivative of the action with respect to `z` is `z` times the integral of `∂x/∂z` over a
full turn. -/
lemma fderiv_circleAction_fst (hx : ContDiff ℝ 1 x) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (circleAction x) q (1, 0, 0) =
      q.1 * ∫ s in (0 : ℝ)..2 * π, fderiv ℝ x ((phaseRotation q s).1, q.2.2) (1, 0) := by
  set Z : ℝ → ℝ := fun s => (phaseRotation q s).1 with hZ
  set P : ℝ → ℝ := fun s => (phaseRotation q s).2.1 with hP
  set D : ℝ → ℝ := fun s => fderiv ℝ x (Z s, q.2.2) (1, 0) with hD
  have hZd (s : ℝ) : HasDerivAt Z (P s) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := phaseRotation q s)).comp_hasDerivAt s
      (hasDerivAt_phaseRotation q s)
  have hZc : Continuous Z := (continuous_phaseRotation q).fst
  have hPc : Continuous P := (continuous_phaseRotation q).snd.fst
  have hDc : Continuous D :=
    ((hx.continuous_fderiv one_ne_zero).comp (hZc.prodMk continuous_const)).clm_apply
      continuous_const
  have hxc : Continuous fun s => x (Z s, q.2.2) := hx.continuous.comp (hZc.prodMk continuous_const)
  have hxz (z : ℝ) : HasDerivAt (fun z => x (z, q.2.2)) (fderiv ℝ x (z, q.2.2) (1, 0)) z :=
    (hx.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z _))
  have hstep : fderiv ℝ (circleAction x) q (1, 0, 0) =
      ∫ s in (0 : ℝ)..2 * π, (cos s * x (Z s, q.2.2) + Z s * (D s * cos s)) := by
    refine (fderiv_integral_apply (contDiff_integrand hx) q (1, 0, 0)).trans ?_
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : HasDerivAt (fun z : ℝ => ((z, q.2.1, q.2.2), s)) (((1, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)
        q.1 := ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk
          (hasDerivAt_const _ _))).prodMk (hasDerivAt_const _ _)
    have h2 := (((contDiff_integrand hx).differentiable one_ne_zero (q, s)).hasFDerivAt
      |>.comp_hasDerivAt q.1 h1)
    have h3 : HasDerivAt (fun z : ℝ => z * cos s + q.2.1 * sin s) (cos s) q.1 := by
      simpa using ((hasDerivAt_id q.1).mul_const (cos s)).add_const (q.2.1 * sin s)
    exact h2.unique (h3.fun_mul ((hxz _).comp q.1 h3))
  have hparts : ∫ s in (0 : ℝ)..2 * π, (cos s * x (Z s, q.2.2) + sin s * (D s * P s)) = 0 := by
    have h1 (s : ℝ) : HasDerivAt (fun s => sin s * x (Z s, q.2.2))
        (cos s * x (Z s, q.2.2) + sin s * (D s * P s)) s :=
      (hasDerivAt_sin s).fun_mul ((hxz _).comp s (hZd s))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  refine (hstep.trans (sub_zero _).symm).trans ((congrArg (_ - ·) hparts.symm).trans ?_)
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h4 : Z s * cos s - P s * sin s = q.1 := by
    simp only [hZ, hP, phaseRotation]
    linear_combination q.1 * cos_sq_add_sin_sq s
  change cos s * x (Z s, q.2.2) + Z s * (D s * cos s) -
    (cos s * x (Z s, q.2.2) + sin s * (D s * P s)) = q.1 * D s
  rw [← h4]
  ring

/-- The combination of derivatives that drives the slow change of the action is the derivative along
the rotation of a continuously differentiable function. -/
lemma exists_circleAction_corrector (hx : ContDiff ℝ 2 x) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ q, fderiv ℝ g q (q.2.1, -q.1, 0) =
      fderiv ℝ x (q.1, q.2.2) (1, 0) * fderiv ℝ (circleAction x) q (0, 0, 1) -
        fderiv ℝ (circleAction x) q (1, 0, 0) * fderiv ℝ x (q.1, q.2.2) (0, 1) := by
  have hx1 : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  have hdx (w : ℝ × ℝ) : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => fderiv ℝ x (q.1, q.2.2) w :=
    ((hx.fderiv_right (m := 1) (by norm_num)).comp (by fun_prop :
      ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))).clm_apply contDiff_const
  have hdJ (w : ℝ × ℝ × ℝ) : ContDiff ℝ 1 fun q => fderiv ℝ (circleAction x) q w :=
    ((contDiff_circleAction (n := 2) hx).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const
  refine exists_fderiv_rotation_eq (((hdx _).mul (hdJ _)).sub ((hdJ _).mul (hdx _))) fun q => ?_
  have hDc (w : ℝ × ℝ) :
      Continuous fun s => fderiv ℝ x ((phaseRotation q s).1, q.2.2) w :=
    ((hx1.continuous_fderiv one_ne_zero).comp
      ((continuous_phaseRotation q).fst.prodMk continuous_const)).clm_apply continuous_const
  have hparam (s : ℝ) : fderiv ℝ (circleAction x) (phaseRotation q s) (0, 0, 1) =
      fderiv ℝ (circleAction x) q (0, 0, 1) := by
    rw [fderiv_circleAction_param hx1, fderiv_circleAction_param hx1]
    exact integral_phaseRotation_phaseRotation
      (fun q => q.1 * fderiv ℝ x (q.1, q.2.2) (0, 1)) q s
  have hfst (s : ℝ) : fderiv ℝ (circleAction x) (phaseRotation q s) (1, 0, 0) =
      (phaseRotation q s).1 *
        ∫ s in (0 : ℝ)..2 * π, fderiv ℝ x ((phaseRotation q s).1, q.2.2) (1, 0) := by
    rw [fderiv_circleAction_fst hx1]
    congr 1
    exact integral_phaseRotation_phaseRotation (fun q => fderiv ℝ x (q.1, q.2.2) (1, 0)) q s
  set T := ∫ s in (0 : ℝ)..2 * π, fderiv ℝ x ((phaseRotation q s).1, q.2.2) (1, 0) with hT
  have h1 : ∀ s, fderiv ℝ x ((phaseRotation q s).1, (phaseRotation q s).2.2) (1, 0) *
      fderiv ℝ (circleAction x) (phaseRotation q s) (0, 0, 1) -
        fderiv ℝ (circleAction x) (phaseRotation q s) (1, 0, 0) *
          fderiv ℝ x ((phaseRotation q s).1, (phaseRotation q s).2.2) (0, 1) =
      fderiv ℝ (circleAction x) q (0, 0, 1) *
        fderiv ℝ x ((phaseRotation q s).1, q.2.2) (1, 0) -
      T * ((phaseRotation q s).1 * fderiv ℝ x ((phaseRotation q s).1, q.2.2) (0, 1)) := by
    intro s
    rw [hparam, hfst, show (phaseRotation q s).2.2 = q.2.2 from rfl]
    ring
  have hDc2 : Continuous fun s =>
      (phaseRotation q s).1 * fderiv ℝ x ((phaseRotation q s).1, q.2.2) (0, 1) :=
    (continuous_phaseRotation q).fst.mul (hDc _)
  simp only [h1]
  rw [intervalIntegral.integral_sub (((hDc _).intervalIntegrable _ _).const_mul _)
    ((hDc2.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hT,
    ← fderiv_circleAction_param hx1]
  ring

/-- The action at the point `(0, a, r)` as an integral over the square of the momentum. This is an
integration by parts over the full turn. -/
private lemma circleAction_zero_fst (hx : ContDiff ℝ 1 x) (a r : ℝ) :
    circleAction x (0, a, r) =
      ∫ s in (0 : ℝ)..2 * π, (a * cos s) ^ 2 * fderiv ℝ x (a * sin s, r) (1, 0) := by
  have hDc : Continuous fun u => fderiv ℝ x (u, r) (1, 0) :=
    ((hx.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun u : ℝ => (u, r)))
      |>.clm_apply continuous_const
  have hxc : Continuous fun u => x (u, r) := hx.continuous.comp (by fun_prop)
  have hxd (u : ℝ) : HasDerivAt (fun u => x (u, r)) (fderiv ℝ x (u, r) (1, 0)) u :=
    (hx.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u _))
  have hkc : Continuous fun s => (a * cos s) ^ 2 * fderiv ℝ x (a * sin s, r) (1, 0) :=
    (by fun_prop : Continuous fun s => (a * cos s) ^ 2).mul
      (hDc.comp (by fun_prop : Continuous fun s => a * sin s))
  have hfc : Continuous fun s =>
      (phaseRotation (0, a, r) s).1 * x ((phaseRotation (0, a, r) s).1, r) := by
    simp only [phaseRotation, zero_mul, zero_add]
    fun_prop
  rw [← sub_eq_zero, circleAction, ← intervalIntegral.integral_sub
    (hfc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _)]
  have h2 (s : ℝ) : HasDerivAt (fun s => -(a * cos s * x (a * sin s, r)))
      ((phaseRotation (0, a, r) s).1 * x ((phaseRotation (0, a, r) s).1, r) -
        (a * cos s) ^ 2 * fderiv ℝ x (a * sin s, r) (1, 0)) s := by
    refine (((hasDerivAt_cos s).const_mul a).fun_mul
      ((hxd _).comp s ((hasDerivAt_sin s).const_mul a))).fun_neg.congr_deriv ?_
    simp only [phaseRotation, Function.comp_apply, zero_mul, zero_add]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s)
    ((hfc.sub hkc).intervalIntegrable _ _)]
  simp

/-- If a function with the period `2 π` is symmetric about `π / 2`, the two halves of a full turn
contribute equally to its integral. -/
private lemma integral_full_turn_eq_two_mul {k : ℝ → ℝ} (hk : Continuous k)
    (hp : Function.Periodic k (2 * π)) (hsymm : ∀ s, k (π - s) = k s) :
    ∫ s in (0 : ℝ)..2 * π, k s = 2 * ∫ s in -(π / 2)..π / 2, k s := by
  have h3 := hp.intervalIntegral_add_eq (-(π / 2)) 0
  rw [zero_add] at h3
  have h4 : ∫ s in π / 2..-(π / 2) + 2 * π, k s = ∫ s in -(π / 2)..π / 2, k s := by
    have h5 := intervalIntegral.integral_comp_sub_left (a := -(π / 2)) (b := π / 2) k π
    rw [show π - π / 2 = π / 2 by ring, show π - -(π / 2) = -(π / 2) + 2 * π by ring] at h5
    rw [← h5]
    exact intervalIntegral.integral_congr fun s _ => hsymm s
  rw [← h3, ← intervalIntegral.integral_add_adjacent_intervals
    (hk.intervalIntegrable _ (π / 2)) (hk.intervalIntegrable _ _), h4]
  ring

/-- The substitution `u = a sin s` in an integral over a half turn. -/
private lemma integral_cos_sq_mul_comp_sin {D : ℝ → ℝ} (hD : Continuous D) {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in -(π / 2)..π / 2, (a * cos s) ^ 2 * D (a * sin s) =
      ∫ u in -a..a, √(a ^ 2 - u ^ 2) * D u := by
  have h4 := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := fun s => a * sin s) (f' := fun s => a * cos s) (g := fun u => √(a ^ 2 - u ^ 2) * D u)
    (fun s _ => (hasDerivAt_sin s).const_mul a) (by fun_prop) (by fun_prop)
  simp only [sin_neg, sin_pi_div_two, mul_neg, mul_one] at h4
  rw [← h4]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hs
  have hcos : 0 ≤ a * cos s := mul_nonneg ha (cos_nonneg_of_mem_Icc hs)
  have h5 : a ^ 2 - (a * sin s) ^ 2 = (a * cos s) ^ 2 := by
    linear_combination -a ^ 2 * sin_sq_add_cos_sq s
  simp only [Function.comp_apply, h5, sqrt_sq hcos]
  ring

/-- The action as an integral over the position. The circle through `(z, p)` has the radius
`√(z² + p²)`, and the momentum at the coordinate `u` is `√(z² + p² - u²)`. The interval may extend
beyond the circle, where the square root is zero. -/
lemma circleAction_eq_setIntegral (hx : ContDiff ℝ 1 x) (q : ℝ × ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hq : q.1 ^ 2 + q.2.1 ^ 2 ≤ R ^ 2) :
    circleAction x q =
      2 * ∫ u in Icc (-R) R, √(q.1 ^ 2 + q.2.1 ^ 2 - u ^ 2) * fderiv ℝ x (u, q.2.2) (1, 0) := by
  obtain ⟨z, p, r⟩ := q
  simp only at hq ⊢
  set w : ℂ := ⟨p, z⟩ with hw
  have hnorm : ‖w‖ ^ 2 = z ^ 2 + p ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  set a := ‖w‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg w
  have haR : a ≤ R := abs_le_of_sq_le_sq' (by rw [hnorm]; exact hq) hR |>.2
  have hrot : phaseRotation (0, a, r) w.arg = (z, p, r) := by
    have h1 : a * cos w.arg = p := Complex.norm_mul_cos_arg w
    have h2 : a * sin w.arg = z := Complex.norm_mul_sin_arg w
    simp [phaseRotation, h1, h2]
  have hDc : Continuous fun u => fderiv ℝ x (u, r) (1, 0) :=
    ((hx.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun u : ℝ => (u, r)))
      |>.clm_apply continuous_const
  have hkc : Continuous fun s => (a * cos s) ^ 2 * fderiv ℝ x (a * sin s, r) (1, 0) :=
    (by fun_prop : Continuous fun s => (a * cos s) ^ 2).mul
      (hDc.comp (by fun_prop : Continuous fun s => a * sin s))
  rw [← hrot, circleAction_phaseRotation, circleAction_zero_fst hx,
    integral_full_turn_eq_two_mul hkc (fun s => by simp)
      (fun s => by simp [sin_pi_sub, cos_pi_sub]),
    integral_cos_sq_mul_comp_sin hDc ha0, ← hnorm,
    intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc (by linarith) haR) fun u hu => ?_).symm
  have h6 : a ^ 2 - u ^ 2 ≤ 0 := by
    by_contra h
    exact hu.2 (abs_le.mp (abs_le_of_sq_le_sq (by linarith) ha0))
  rw [sqrt_eq_zero_of_nonpos h6, zero_mul]
