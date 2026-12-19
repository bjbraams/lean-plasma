/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.PeriodicPlane
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Averages over circles on the periodic plane

The circle mean is symmetric and commutes with the derivatives.

## i. Overview

The average of a smooth periodic function of `(t, x, y)` over the circle with radius `r` about
`(x, y)` is a smooth periodic function. The average commutes with the derivatives. It is a symmetric
operator for the integral over one period, because the integral is invariant under translations and
the points of a circle come in opposite pairs.

## ii. Key results

- `PeriodicPlane.shift` : The translation by a vector of the plane.
- `PeriodicPlane.circleAverage` : The average over circles.
- `PeriodicPlane.circleAverage_dt` : The average commutes with the time derivative.
- `PeriodicPlane.integral_mul_circleAverage` : The average is a symmetric operator.
- `PeriodicPlane.continuous_circleAverage` : Continuity in a parameter and in the radius.

## iii. Table of contents

- A. The average and its properties

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Function
open scoped ContDiff

namespace PeriodicPlane

/-!

## A. The average and its properties

-/

/-- The function `f (t, x + a, y + b)`. -/
def shift (a b : ℝ) (f : PeriodicPlane) : PeriodicPlane :=
  ⟨fun q => f (q.1, q.2.1 + a, q.2.2 + b), f.contDiff.comp (by fun_prop),
    fun t x y => by
      have h := f.periodic_x t (x + a) (y + b)
      rwa [add_right_comm] at h,
    fun t x y => by
      have h := f.periodic_y t (x + a) (y + b)
      rwa [add_right_comm] at h⟩

/-- The values of a shifted function. -/
@[simp] lemma shift_apply (a b : ℝ) (f : PeriodicPlane) (q : ℝ × ℝ × ℝ) :
    shift a b f q = f (q.1, q.2.1 + a, q.2.2 + b) := rfl

/-- The integral over one period does not change under a translation. -/
@[simp] lemma integral_shift (a b : ℝ) (f : PeriodicPlane) (t : ℝ) :
    integral t (shift a b f) = integral t f := by
  have hper {g : ℝ → ℝ} (hg : Periodic g (2 * Real.pi)) (c : ℝ) :
      ∫ x in (0 : ℝ)..2 * Real.pi, g (x + c) = ∫ x in (0 : ℝ)..2 * Real.pi, g x := by
    have h1 := hg.intervalIntegral_add_eq c 0
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) c, h1, zero_add]
  have h1 (x : ℝ) : ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x + a, y + b) =
      ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x + a, y) :=
    hper (g := fun y => f (t, x + a, y)) (fun y => f.periodic_y t (x + a) y) b
  simp only [integral_apply, shift_apply, h1]
  exact hper (g := fun x => ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y))
    (fun x => by simp only [periodic_x]) a

/-- The integral over a circle is a smooth function of its center. -/
lemma contDiff_integral_circle (r : ℝ) (f : PeriodicPlane) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ) :=
  ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
    (f := fun p : (ℝ × ℝ × ℝ) × ℝ =>
      f (p.1.1, p.1.2.1 + r * Real.cos p.2, p.1.2.2 + r * Real.sin p.2))
    (f.contDiff.comp (by fun_prop))

/-- The average over the circle with radius `r`. -/
noncomputable def circleAverage (r : ℝ) : PeriodicPlane →ₗ[ℝ] PeriodicPlane where
  toFun f := ⟨fun q => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      f (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ),
    contDiff_const.mul (contDiff_integral_circle r f),
    fun t x y => by
      have h (θ : ℝ) := f.periodic_x t (x + r * Real.cos θ) (y + r * Real.sin θ)
      simp only [add_right_comm x (2 * Real.pi), h],
    fun t x y => by
      have h (θ : ℝ) := f.periodic_y t (x + r * Real.cos θ) (y + r * Real.sin θ)
      simp only [add_right_comm y (2 * Real.pi), h]⟩
  map_add' f g := by
    ext q
    have hc (f : PeriodicPlane) : IntervalIntegrable (fun θ =>
        f (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ)) volume 0 (2 * Real.pi) :=
      (f.contDiff.continuous.comp (by fun_prop)).intervalIntegrable _ _
    change _ * ∫ θ in (0 : ℝ)..2 * Real.pi, (f _ + g _) = _ + _
    rw [intervalIntegral.integral_add (hc f) (hc g), mul_add]
  map_smul' c f := by
    ext q
    change _ * ∫ θ in (0 : ℝ)..2 * Real.pi, c * f _ = c * _
    rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- The values of the average of a function over circles. -/
lemma circleAverage_apply (r : ℝ) (f : PeriodicPlane) (t x y : ℝ) :
    circleAverage r f (t, x, y) = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      f (t, x + r * Real.cos θ, y + r * Real.sin θ) := rfl

/-- The average of a function with values in `[-C, C]` at a given time is in `[-C, C]`. -/
lemma abs_circleAverage_le {f : PeriodicPlane} {t C : ℝ} (h : ∀ x y, |f (t, x, y)| ≤ C)
    (r x y : ℝ) : |circleAverage r f (t, x, y)| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun θ => f (t, x + r * Real.cos θ, y + r * Real.sin θ)) (C := C) fun θ _ => h _ _
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at h1
  rw [circleAverage_apply, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ Real.two_pi_pos,
    mul_comm _ C]
  exact h1

/-- If a family of functions is continuous in a parameter and the coordinates, then so are the
averages, also if the radius depends continuously on the parameter. -/
lemma continuous_circleAverage {V : Type*} [TopologicalSpace V] {f : V → PeriodicPlane}
    (hf : Continuous fun p : V × ℝ × ℝ × ℝ => f p.1 p.2) {r : V → ℝ} (hr : Continuous r) :
    Continuous fun p : V × ℝ × ℝ × ℝ => circleAverage (r p.1) (f p.1) p.2 := by
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : V × ℝ × ℝ × ℝ) θ =>
      f p.1 (p.2.1, p.2.2.1 + r p.1 * Real.cos θ, p.2.2.2 + r p.1 * Real.sin θ)) ?_ _ _
  exact hf.comp (by fun_prop : Continuous fun z : (V × ℝ × ℝ × ℝ) × ℝ =>
    (z.1.1, z.1.2.1, z.1.2.2.1 + r z.1.1 * Real.cos z.2, z.1.2.2.2 + r z.1.1 * Real.sin z.2))

/-- The average over circles commutes with the derivative in a fixed direction. -/
lemma circleAverage_directional (r : ℝ) (v : ℝ × ℝ × ℝ) (f : PeriodicPlane) :
    circleAverage r (directional v f) = directional v (circleAverage r f) := by
  ext q
  have hF : ContDiff ℝ 1 fun p : (ℝ × ℝ × ℝ) × ℝ =>
      f (p.1.1, p.1.2.1 + r * Real.cos p.2, p.1.2.2 + r * Real.sin p.2) :=
    (f.contDiff.of_le (by exact_mod_cast le_top)).comp (by fun_prop)
  have h1 := hasFDerivAt_setIntegral_of_contDiff (μ := volume) hF
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) q
  have hd (θ : ℝ) : ((fderiv ℝ (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      f (p.1.1, p.1.2.1 + r * Real.cos p.2, p.1.2.2 + r * Real.sin p.2)) (q, θ)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) v =
      fderiv ℝ f (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ) v := by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q, θ)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)
        q := (hasFDerivAt_id q).prodMk (hasFDerivAt_const θ q)
    have h3 := ((hF.differentiable one_ne_zero (q, θ)).hasFDerivAt.comp q h2)
    have h4 : HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
        f (q + (0, r * Real.cos θ, r * Real.sin θ)))
          (fderiv ℝ f (q + (0, r * Real.cos θ, r * Real.sin θ))) q :=
      HasFDerivAt.comp (f := fun q : ℝ × ℝ × ℝ => q + (0, r * Real.cos θ, r * Real.sin θ)) q
        (f.differentiable _).hasFDerivAt ((hasFDerivAt_id q).add_const _)
    have h6 (q : ℝ × ℝ × ℝ) : q + (0, r * Real.cos θ, r * Real.sin θ) =
        (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    simp only [h6] at h4
    exact congrArg (fun L => L v) (h3.unique h4)
  have hint : Integrable (fun θ : ℝ => (fderiv ℝ (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      f (p.1.1, p.1.2.1 + r * Real.cos p.2, p.1.2.2 + r * Real.sin p.2)) (q, θ)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ))
          (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
    (((hF.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun θ : ℝ =>
      (q, θ))).clm_comp continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have h7 := congrArg (fun L => L v) (h1.const_mul (2 * Real.pi)⁻¹).fderiv
  have h8 : (circleAverage r f : ℝ × ℝ × ℝ → ℝ) = fun q => (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Icc 0 (2 * Real.pi),
        f (q.1, q.2.1 + r * Real.cos θ, q.2.2 + r * Real.sin θ) := by
    funext q
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  rw [directional_apply, h8, h7, _root_.smul_apply, ContinuousLinearMap.integral_apply hint]
  simp only [hd]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

/-- The average over circles commutes with the time derivative. -/
lemma circleAverage_dt (r : ℝ) (f : PeriodicPlane) :
    circleAverage r (dt f) = dt (circleAverage r f) := circleAverage_directional r _ f

/-- The average over circles is a symmetric operator. -/
lemma integral_mul_circleAverage (r : ℝ) (f g : PeriodicPlane) (t : ℝ) :
    integral t (f * circleAverage r g) = integral t (g * circleAverage r f) := by
  have hswap (f g : PeriodicPlane) : integral t (f * circleAverage r g) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        integral t (f * shift (r * Real.cos θ) (r * Real.sin θ) g) := by
    have hF : Continuous fun p : ℝ × ℝ × ℝ =>
        f (t, p.2.1, p.2.2) * g (t, p.2.1 + r * Real.cos p.1, p.2.2 + r * Real.sin p.1) :=
      (f.contDiff.continuous.comp (by fun_prop)).mul (g.contDiff.continuous.comp (by fun_prop))
    have hsw {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) :
        ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, F x y =
          ∫ y in (0 : ℝ)..2 * Real.pi, ∫ x in (0 : ℝ)..2 * Real.pi, F x y :=
      intervalIntegral_intervalIntegral_swap
        ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    simp only [integral_apply, mul_apply, shift_apply, circleAverage_apply]
    have h1 (x y : ℝ) : f (t, x, y) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        g (t, x + r * Real.cos θ, y + r * Real.sin θ)) = (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            f (t, x, y) * g (t, x + r * Real.cos θ, y + r * Real.sin θ) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    simp only [h1]
    simp only [intervalIntegral.integral_const_mul (2 * Real.pi)⁻¹]
    congr 1
    have h2 (x : ℝ) : ∫ y in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (t, x, y) * g (t, x + r * Real.cos θ, y + r * Real.sin θ) =
          ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
            f (t, x, y) * g (t, x + r * Real.cos θ, y + r * Real.sin θ) :=
      hsw (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, x, p.1)))
    simp only [h2]
    refine hsw (F := fun x θ => ∫ y in (0 : ℝ)..2 * Real.pi,
      f (t, x, y) * g (t, x + r * Real.cos θ, y + r * Real.sin θ)) ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) y =>
        f (t, p.1, y) * g (t, p.1 + r * Real.cos p.2, y + r * Real.sin p.2)) ?_ _ _
    exact hF.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1, p.2))
  have hshift (θ : ℝ) : integral t (f * shift (r * Real.cos θ) (r * Real.sin θ) g) =
      integral t (g * shift (r * Real.cos (θ + Real.pi)) (r * Real.sin (θ + Real.pi)) f) := by
    rw [← integral_shift (r * Real.cos (θ + Real.pi)) (r * Real.sin (θ + Real.pi)) (f * _)]
    congr 1
    ext q
    simp [Real.cos_add_pi, Real.sin_add_pi, mul_comm]
  rw [hswap, hswap]
  simp only [hshift]
  congr 1
  have hper : Periodic (fun θ => integral t (g * shift (r * Real.cos θ) (r * Real.sin θ) f))
      (2 * Real.pi) := fun θ => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq Real.pi 0
  rw [intervalIntegral.integral_comp_add_right (fun θ =>
    integral t (g * shift (r * Real.cos θ) (r * Real.sin θ) f)), zero_add,
    add_comm (2 * Real.pi) Real.pi, h1, zero_add]

end PeriodicPlane
