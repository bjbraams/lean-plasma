/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!

# Smooth functions of time on the periodic plane

An algebra of smooth periodic functions with commuting derivations and an integral.

## i. Overview

`PeriodicPlane` is the algebra of smooth real functions of `(t, x, y)` with the period `2 π` in `x`
and in `y`. The partial derivatives are commuting derivations of this algebra. The integral over one
period in `x` and `y` is a linear map to the functions of `t`, which commutes with the time
derivative and vanishes on the derivatives with respect to `x` and `y`.

With these rules an evolution equation in the periodic plane gives the rate of change of an integral
by algebra.

## ii. Key results

- `PeriodicPlane` : The algebra of smooth functions with the period `2 π` in `x` and `y`.
- `PeriodicPlane.dt`, `PeriodicPlane.dx`, `PeriodicPlane.dy` : The partial derivatives.
- `PeriodicPlane.bracket` : The bracket `∂ₓ f ∂_y g - ∂_y f ∂ₓ g`.
- `PeriodicPlane.integral` : The integral over one period in `x` and `y`.
- `PeriodicPlane.average` : The average over `y`.
- `PeriodicPlane.wave` : The function `cos (k x + l y - ν t)` with integers `k` and `l`.
- `PeriodicPlane.hasDerivAt_integral` : The time derivative of the integral.
- `PeriodicPlane.integral_dx`, `PeriodicPlane.integral_dy` : The integral of a derivative is zero.
- `PeriodicPlane.integral_mul_bracket` : The cyclic identity `∫ h [f, g] = ∫ f [g, h]`.

## iii. Table of contents

- A. Periodic functions
- B. Partial derivatives
- C. The integral over the plane
- D. The average over `y`
- E. Plane waves

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Function
open scoped ContDiff

/-!

## A. Periodic functions

-/

/-- The algebra of smooth functions of `(t, x, y)` with the period `2 π` in `x` and in `y`. -/
def periodicPlaneSubalgebra : Subalgebra ℝ (ℝ × ℝ × ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ (∀ t x y, f (t, x + 2 * Real.pi, y) = f (t, x, y)) ∧
    ∀ t x y, f (t, x, y + 2 * Real.pi) = f (t, x, y)}
  mul_mem' := fun ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩ =>
    ⟨h₁.mul k₁, fun t x y => by simp only [Pi.mul_apply, h₂, k₂],
      fun t x y => by simp only [Pi.mul_apply, h₃, k₃]⟩
  add_mem' := fun ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩ =>
    ⟨h₁.add k₁, fun t x y => by simp only [Pi.add_apply, h₂, k₂],
      fun t x y => by simp only [Pi.add_apply, h₃, k₃]⟩
  algebraMap_mem' := fun _ => ⟨contDiff_const, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The smooth functions of `(t, x, y)` with the period `2 π` in `x` and in `y`. -/
abbrev PeriodicPlane : Type := periodicPlaneSubalgebra

namespace PeriodicPlane

/-- An element of `PeriodicPlane` is used as a function of `(t, x, y)`. -/
instance : CoeFun PeriodicPlane fun _ => ℝ × ℝ × ℝ → ℝ := ⟨Subtype.val⟩

/-- Two elements with equal values are equal. -/
@[ext] lemma ext {f g : PeriodicPlane} (h : ∀ q, f q = g q) : f = g := Subtype.ext (funext h)

/-- The elements are smooth. -/
lemma contDiff (f : PeriodicPlane) : ContDiff ℝ ∞ f := f.2.1

/-- The elements are differentiable. -/
lemma differentiable (f : PeriodicPlane) : Differentiable ℝ f :=
  f.contDiff.differentiable (by simp)

/-- The elements have the period `2 π` in `x`. -/
lemma periodic_x (f : PeriodicPlane) (t x y : ℝ) : f (t, x + 2 * Real.pi, y) = f (t, x, y) :=
  f.2.2.1 t x y

/-- The elements have the period `2 π` in `y`. -/
lemma periodic_y (f : PeriodicPlane) (t x y : ℝ) : f (t, x, y + 2 * Real.pi) = f (t, x, y) :=
  f.2.2.2 t x y

/-- The values of a sum. -/
@[simp] lemma add_apply (f g : PeriodicPlane) (q : ℝ × ℝ × ℝ) : (f + g) q = f q + g q := rfl

/-- The values of a difference. -/
@[simp] lemma sub_apply (f g : PeriodicPlane) (q : ℝ × ℝ × ℝ) : (f - g) q = f q - g q := rfl

/-- The values of a product. -/
@[simp] lemma mul_apply (f g : PeriodicPlane) (q : ℝ × ℝ × ℝ) : (f * g) q = f q * g q := rfl

/-- The values of the negative of a function. -/
@[simp] lemma neg_apply (f : PeriodicPlane) (q : ℝ × ℝ × ℝ) : (-f) q = -f q := rfl

/-- The values of a multiple by a real number. -/
@[simp] lemma smul_apply (c : ℝ) (f : PeriodicPlane) (q : ℝ × ℝ × ℝ) : (c • f) q = c * f q := rfl

/-- The values of the zero function. -/
@[simp] lemma zero_apply (q : ℝ × ℝ × ℝ) : (0 : PeriodicPlane) q = 0 := rfl

/-!

## B. Partial derivatives

-/

/-- The derivative of a periodic function is periodic. -/
private lemma fderiv_periodic {f : ℝ × ℝ × ℝ → ℝ} {a : ℝ × ℝ × ℝ} (h : ∀ q, f (q + a) = f q)
    (q : ℝ × ℝ × ℝ) : fderiv ℝ f (q + a) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right, funext h]

/-- The derivative in the direction `v`. -/
noncomputable def directional (v : ℝ × ℝ × ℝ) : Derivation ℝ PeriodicPlane PeriodicPlane :=
  Derivation.mk'
    { toFun := fun f => ⟨fun q => fderiv ℝ f q v,
        (f.contDiff.fderiv_right (by simp)).clm_apply contDiff_const, fun t x y => by
          have h := fderiv_periodic (f := f) (a := (0, 2 * Real.pi, 0))
            (fun ⟨t, x, y⟩ => by simpa using f.periodic_x t x y) (t, x, y)
          simpa using congrArg (fun L => L v) h, fun t x y => by
          have h := fderiv_periodic (f := f) (a := (0, 0, 2 * Real.pi))
            (fun ⟨t, x, y⟩ => by simpa using f.periodic_y t x y) (t, x, y)
          simpa using congrArg (fun L => L v) h⟩
      map_add' := fun f g => by
        ext q
        exact congrArg (fun L => L v) (fderiv_add (f.differentiable q) (g.differentiable q))
      map_smul' := fun c f => by
        ext q
        exact congrArg (fun L => L v) (fderiv_const_smul (f.differentiable q) c) }
    fun f g => by
      ext q
      exact congrArg (fun L => L v) (fderiv_mul (f.differentiable q) (g.differentiable q))

/-- The directional derivative in terms of the Fréchet derivative. -/
lemma directional_apply (v : ℝ × ℝ × ℝ) (f : PeriodicPlane) (q : ℝ × ℝ × ℝ) :
    directional v f q = fderiv ℝ f q v := rfl

/-- Directional derivatives commute. -/
lemma directional_comm (v w : ℝ × ℝ × ℝ) (f : PeriodicPlane) :
    directional v (directional w f) = directional w (directional v f) := by
  have key (v w : ℝ × ℝ × ℝ) (q : ℝ × ℝ × ℝ) :
      directional v (directional w f) q = fderiv ℝ (fderiv ℝ f) q v w := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
      ((f.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) q
    have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const w q)).fderiv
    refine (congrArg (fun L => L v) h2).trans ?_
    simp
  ext q
  rw [key, key]
  exact (f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-- The derivative with respect to time. -/
noncomputable def dt : Derivation ℝ PeriodicPlane PeriodicPlane := directional (1, 0, 0)

/-- The derivative with respect to `x`. -/
noncomputable def dx : Derivation ℝ PeriodicPlane PeriodicPlane := directional (0, 1, 0)

/-- The derivative with respect to `y`. -/
noncomputable def dy : Derivation ℝ PeriodicPlane PeriodicPlane := directional (0, 0, 1)

variable (f g h : PeriodicPlane)

/-- The derivatives with respect to `x` and `t` commute. -/
lemma dx_dt : dx (dt f) = dt (dx f) := directional_comm _ _ f

/-- The derivatives with respect to `y` and `t` commute. -/
lemma dy_dt : dy (dt f) = dt (dy f) := directional_comm _ _ f

/-- The derivatives with respect to `y` and `x` commute. -/
lemma dy_dx : dy (dx f) = dx (dy f) := directional_comm _ _ f

/-- The product rule for the derivative with respect to `t`. -/
lemma dt_mul : dt (f * g) = f * dt g + g * dt f := dt.leibniz f g

/-- The product rule for the derivative with respect to `x`. -/
lemma dx_mul : dx (f * g) = f * dx g + g * dx f := dx.leibniz f g

/-- The product rule for the derivative with respect to `y`. -/
lemma dy_mul : dy (f * g) = f * dy g + g * dy f := dy.leibniz f g

/-- `dt f` is the derivative of `f` with respect to `t`. -/
lemma hasDerivAt_dt (t x y : ℝ) : HasDerivAt (fun t => f (t, x, y)) (dt f (t, x, y)) t :=
  (f.differentiable (t, x, y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y)))

/-- `dx f` is the derivative of `f` with respect to `x`. -/
lemma hasDerivAt_dx (t x y : ℝ) : HasDerivAt (fun x => f (t, x, y)) (dx f (t, x, y)) x :=
  (f.differentiable (t, x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

/-- `dy f` is the derivative of `f` with respect to `y`. -/
lemma hasDerivAt_dy (t x y : ℝ) : HasDerivAt (fun y => f (t, x, y)) (dy f (t, x, y)) y :=
  (f.differentiable (t, x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

/-- The Laplace operator in the plane. -/
noncomputable def laplacian : PeriodicPlane := dx (dx f) + dy (dy f)

/-- The bracket `∂ₓ f ∂_y g - ∂_y f ∂ₓ g`. -/
noncomputable def bracket : PeriodicPlane := dx f * dy g - dy f * dx g

/-!

## C. The integral over the plane

-/

/-- The elements are integrable in `y` over each bounded interval. -/
lemma intervalIntegrable_y (t x a b : ℝ) :
    IntervalIntegrable (fun y => f (t, x, y)) volume a b :=
  (f.contDiff.continuous.comp (by fun_prop : Continuous fun y : ℝ => (t, x, y))).intervalIntegrable
    a b

/-- The integral over `y` is a smooth function of `t` and `x`. -/
lemma contDiff_integral_y :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..2 * Real.pi, f (p.1, p.2, y) :=
  ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
    (f := fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2, q.2)) (f.contDiff.comp (by fun_prop))

/-- The average over `y`. -/
noncomputable def average : PeriodicPlane →ₗ[ℝ] PeriodicPlane where
  toFun f := ⟨fun q => (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..2 * Real.pi, f (q.1, q.2.1, y),
    contDiff_const.mul ((contDiff_integral_y f).comp
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))),
    fun t x y => by simp only [periodic_x], fun _ _ _ => rfl⟩
  map_add' f g := by
    ext q
    change _ * ∫ y in (0 : ℝ)..2 * Real.pi, (f (q.1, q.2.1, y) + g (q.1, q.2.1, y)) = _ + _
    rw [intervalIntegral.integral_add (f.intervalIntegrable_y _ _ _ _)
      (g.intervalIntegrable_y _ _ _ _), mul_add]
  map_smul' c f := by
    ext q
    change _ * ∫ y in (0 : ℝ)..2 * Real.pi, c * f (q.1, q.2.1, y) = c * _
    rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- The values of the average over `y`. -/
lemma average_apply (t x y : ℝ) :
    average f (t, x, y) = (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y) := rfl

/-- The integral over one period in `x` and `y` as a function of time. -/
noncomputable def integral (t : ℝ) : PeriodicPlane →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y)
  map_add' f g := by
    have hc (f : PeriodicPlane) : Continuous fun x => ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y) :=
      (contDiff_integral_y f).continuous.comp (by fun_prop : Continuous fun x : ℝ => (t, x))
    simp only [add_apply, intervalIntegral.integral_add (f.intervalIntegrable_y _ _ _ _)
      (g.intervalIntegrable_y _ _ _ _)]
    exact intervalIntegral.integral_add ((hc f).intervalIntegrable _ _)
      ((hc g).intervalIntegrable _ _)
  map_smul' c f := by
    simp only [smul_apply, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- The integral over one period as an iterated integral. -/
lemma integral_apply (t : ℝ) : integral t f =
    ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y) := rfl

/-- The integral in the opposite order. -/
lemma integral_eq_swap (t : ℝ) : integral t f =
    ∫ y in (0 : ℝ)..2 * Real.pi, ∫ x in (0 : ℝ)..2 * Real.pi, f (t, x, y) := by
  refine intervalIntegral_intervalIntegral_swap (F := fun x y => f (t, x, y)) ?_
  have hc : Continuous (uncurry fun x y => f (t, x, y)) :=
    f.contDiff.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (t, q.1, q.2))
  exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The integral of the derivative with respect to `y` over a period in `y` is zero. -/
private lemma integral_dy_line (t x : ℝ) :
    ∫ y in (0 : ℝ)..2 * Real.pi, dy f (t, x, y) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_dy f t x y)
    ((dy f).intervalIntegrable_y t x _ _)]
  have h := f.periodic_y t x 0
  rw [zero_add] at h
  rw [h, sub_self]

/-- The integral of a derivative with respect to `y` is zero. -/
@[simp] lemma integral_dy (t : ℝ) : integral t (dy f) = 0 := by
  simp only [integral_apply, integral_dy_line, intervalIntegral.integral_zero]

/-- The integral of a derivative with respect to `x` is zero. -/
@[simp] lemma integral_dx (t : ℝ) : integral t (dx f) = 0 := by
  have h1 (y : ℝ) : ∫ x in (0 : ℝ)..2 * Real.pi, dx f (t, x, y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dx f t x y)
      (((dx f).contDiff.continuous.comp
        (by fun_prop : Continuous fun x : ℝ => (t, x, y))).intervalIntegrable _ _)]
    have h := f.periodic_x t 0 y
    rw [zero_add] at h
    rw [h, sub_self]
  simp only [integral_eq_swap, h1, intervalIntegral.integral_zero]

/-- The derivative with respect to a parameter of an integral over a compact interval is the
integral of the derivative, if the function and its derivative are continuous. -/
private lemma hasDerivAt_parametric {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ → ℝ}
    (hF : Continuous (uncurry F)) (hF' : Continuous (uncurry F'))
    (hd : ∀ t x, HasDerivAt (fun t => F t x) (F' t x) t) (a b t : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' t x) t := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => (hF.comp (by fun_prop : Continuous fun x : ℝ =>
      (s, x))).aestronglyMeasurable)
    ((hF.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).intervalIntegrable _ _)
    (hF'.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).aestronglyMeasurable
    (.of_forall fun x hx s hs => hC (s, x) ⟨Metric.ball_subset_closedBall hs,
      Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (.of_forall fun x _ s _ => hd s x)).2

/-- The time derivative of the integral is the integral of the time derivative. -/
lemma hasDerivAt_integral (t : ℝ) :
    HasDerivAt (fun t => integral t f) (integral t (dt f)) t := by
  have hc (f : PeriodicPlane) :
      Continuous (uncurry fun t x => ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y)) :=
    (contDiff_integral_y f).continuous
  refine hasDerivAt_parametric (hc f) (hc (dt f)) (fun t x => ?_) _ _ t
  have hl (f : PeriodicPlane) : Continuous (uncurry fun t y => f (t, x, y)) :=
    f.contDiff.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, x, q.2))
  exact hasDerivAt_parametric (hl f) (hl (dt f)) (fun t y => hasDerivAt_dt f t x y) _ _ t

/-- Functions with equal time derivative up to `x` and `y` derivatives have the same rate of change
of the integral. -/
lemma hasDerivAt_integral_of_eq {f p q r : PeriodicPlane} (h : dt f = r + dx p + dy q) (t : ℝ) :
    HasDerivAt (fun t => integral t f) (integral t r) t := by
  have h1 := hasDerivAt_integral f t
  rwa [h, map_add, map_add, integral_dx, integral_dy, add_zero, add_zero] at h1

/-- The integral of a bracket is zero. -/
lemma integral_bracket (t : ℝ) : integral t (bracket f g) = 0 := by
  have h : bracket f g = dx (f * dy g) - dy (f * dx g) := by
    rw [bracket, dx_mul, dy_mul, dy_dx]
    ring
  rw [h, map_sub, integral_dx, integral_dy, sub_zero]

/-- The cyclic identity `∫ h [f, g] = ∫ f [g, h]`. -/
lemma integral_mul_bracket (t : ℝ) :
    integral t (h * bracket f g) = integral t (f * bracket g h) := by
  have h1 : h * bracket f g = f * bracket g h + dx (h * f * dy g) - dy (h * f * dx g) := by
    simp only [bracket, dx_mul, dy_mul, dy_dx]
    ring
  rw [h1, map_sub, map_add, integral_dx, integral_dy, add_zero, sub_zero]

/-- The integral of `f [f, g]` is zero. -/
@[simp] lemma integral_mul_bracket_self_left (t : ℝ) : integral t (f * bracket f g) = 0 := by
  rw [integral_mul_bracket, integral_mul_bracket]
  simp [bracket, mul_comm]

/-- The integral of `g [f, g]` is zero. -/
@[simp] lemma integral_mul_bracket_self_right (t : ℝ) : integral t (g * bracket f g) = 0 := by
  rw [integral_mul_bracket]
  simp [bracket, mul_comm]

/-- The integral of a nonnegative function is nonnegative. -/
lemma integral_nonneg (hf : ∀ q, 0 ≤ f q) (t : ℝ) : 0 ≤ integral t f :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ =>
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => hf _

/-- An integral with zero rate of change is constant. -/
lemma integral_eq_of_hasDerivAt_zero {f : PeriodicPlane}
    (h : ∀ t, HasDerivAt (fun t => integral t f) 0 t) (t t' : ℝ) :
    integral t f = integral t' f :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t'

/-!

## D. The average over `y`

-/

/-- A function that does not depend on `y` is its average. -/
lemma average_of_dy_eq_zero (hf : dy f = 0) : average f = f := by
  have hc (t x y y' : ℝ) : f (t, x, y) = f (t, x, y') :=
    is_const_of_deriv_eq_zero (fun y => (hasDerivAt_dy f t x y).differentiableAt)
      (fun y => by rw [(hasDerivAt_dy f t x y).deriv, hf, zero_apply]) y y'
  ext ⟨t, x, y⟩
  rw [average_apply, intervalIntegral.integral_congr (g := fun _ => f (t, x, y))
    (fun y' _ => hc t x y' y), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- The average does not depend on `y`. -/
@[simp] lemma dy_average : dy (average f) = 0 := by
  ext ⟨t, x, y⟩
  exact (hasDerivAt_dy (average f) t x y).unique
    (hasDerivAt_const y (average f (t, x, y)))

/-- The average is a projection. -/
@[simp] lemma average_average : average (average f) = average f :=
  average_of_dy_eq_zero _ (dy_average f)

/-- The average of a derivative with respect to `y` is zero. -/
@[simp] lemma average_dy : average (dy f) = 0 := by
  ext ⟨t, x, y⟩
  rw [average_apply, integral_dy_line, mul_zero, zero_apply]

/-- The average commutes with the time derivative. -/
lemma average_dt : average (dt f) = dt (average f) := by
  ext ⟨t, x, y⟩
  have hl (f : PeriodicPlane) : Continuous (uncurry fun t y => f (t, x, y)) :=
    f.contDiff.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, x, q.2))
  exact ((hasDerivAt_parametric (hl f) (hl (dt f)) (fun t y => hasDerivAt_dt f t x y) _ _
    t).const_mul _).unique (hasDerivAt_dt (average f) t x y)

/-- The average commutes with the derivative with respect to `x`. -/
lemma average_dx : average (dx f) = dx (average f) := by
  ext ⟨t, x, y⟩
  have hl (f : PeriodicPlane) : Continuous (uncurry fun x y => f (t, x, y)) :=
    f.contDiff.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (t, q.1, q.2))
  exact ((hasDerivAt_parametric (hl f) (hl (dx f)) (fun x y => hasDerivAt_dx f t x y) _ _
    x).const_mul _).unique (hasDerivAt_dx (average f) t x y)

/-- An average moves out of the average of a product. -/
lemma average_average_mul : average (average f * g) = average f * average g := by
  ext ⟨t, x, y⟩
  change (2 * Real.pi)⁻¹ * ∫ y' in (0 : ℝ)..2 * Real.pi, average f (t, x, y) * g (t, x, y') =
    average f (t, x, y) * ((2 * Real.pi)⁻¹ * ∫ y' in (0 : ℝ)..2 * Real.pi, g (t, x, y'))
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- The integral of the average is the integral. -/
@[simp] lemma integral_average (t : ℝ) : integral t (average f) = integral t f := by
  simp only [integral_apply, average_apply]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- The integral of the product of an average and a function with zero average is zero. -/
lemma integral_average_mul_eq_zero (f : PeriodicPlane) {g : PeriodicPlane} (hg : average g = 0)
    (t : ℝ) : integral t (average f * g) = 0 := by
  rw [← integral_average, average_average_mul, hg, mul_zero, map_zero]

/-- If the second derivative with respect to `x` is zero, then the first is zero. -/
lemma dx_eq_zero_of_dx_dx_eq_zero (hf : dx (dx f) = 0) : dx f = 0 := by
  ext ⟨t, x, y⟩
  have hc (x' : ℝ) : dx f (t, x', y) = dx f (t, x, y) :=
    is_const_of_deriv_eq_zero (fun x => (hasDerivAt_dx (dx f) t x y).differentiableAt)
      (fun x => by rw [(hasDerivAt_dx (dx f) t x y).deriv, hf, zero_apply]) x' x
  have h1 : ∫ x' in (0 : ℝ)..2 * Real.pi, dx f (t, x', y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dx f t x y)
      (((dx f).contDiff.continuous.comp
        (by fun_prop : Continuous fun x : ℝ => (t, x, y))).intervalIntegrable _ _)]
    have h := f.periodic_x t 0 y
    rw [zero_add] at h
    rw [h, sub_self]
  simp only [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left Real.two_pi_pos.ne'

/-!

## E. Plane waves

-/

/-- The plane wave `cos (k x + l y - ν t)`. -/
noncomputable def wave (k l : ℤ) (ν : ℝ) : PeriodicPlane :=
  ⟨fun q => Real.cos (k * q.2.1 + l * q.2.2 - ν * q.1), by fun_prop, fun t x y => by
    dsimp only
    rw [← Real.cos_add_int_mul_two_pi (k * x + l * y - ν * t) k]
    congr 1
    ring, fun t x y => by
    dsimp only
    rw [← Real.cos_add_int_mul_two_pi (k * x + l * y - ν * t) l]
    congr 1
    ring⟩

/-- The values of a plane wave. -/
lemma wave_apply (k l : ℤ) (ν t x y : ℝ) :
    wave k l ν (t, x, y) = Real.cos (k * x + l * y - ν * t) := rfl

/-- The derivative of a plane wave with respect to `t`. -/
lemma dt_wave_apply (k l : ℤ) (ν t x y : ℝ) :
    dt (wave k l ν) (t, x, y) = ν * Real.sin (k * x + l * y - ν * t) := by
  refine (hasDerivAt_dt _ t x y).unique ?_
  refine (((hasDerivAt_id t).const_mul ν).const_sub (k * x + l * y)).cos.congr_deriv ?_
  simp [mul_comm]

/-- The derivative of a plane wave with respect to `x`. -/
lemma dx_wave_apply (k l : ℤ) (ν t x y : ℝ) :
    dx (wave k l ν) (t, x, y) = -k * Real.sin (k * x + l * y - ν * t) := by
  refine (hasDerivAt_dx _ t x y).unique ?_
  refine ((((hasDerivAt_id x).const_mul (k : ℝ)).add_const (l * y)).sub_const
    (ν * t)).cos.congr_deriv ?_
  simp [mul_comm]

/-- The derivative of a plane wave with respect to `y`. -/
lemma dy_wave_apply (k l : ℤ) (ν t x y : ℝ) :
    dy (wave k l ν) (t, x, y) = -l * Real.sin (k * x + l * y - ν * t) := by
  refine (hasDerivAt_dy _ t x y).unique ?_
  refine ((((hasDerivAt_id y).const_mul (l : ℝ)).const_add (k * x)).sub_const
    (ν * t)).cos.congr_deriv ?_
  simp [mul_comm]

/-- A plane wave is an eigenfunction of the Laplace operator. -/
lemma laplacian_wave (k l : ℤ) (ν : ℝ) :
    laplacian (wave k l ν) = -((k : ℝ) ^ 2 + (l : ℝ) ^ 2) • wave k l ν := by
  have hx : dx (dx (wave k l ν)) = -((k : ℝ) ^ 2) • wave k l ν := by
    ext ⟨t, x, y⟩
    refine (hasDerivAt_dx _ t x y).unique ?_
    simp only [dx_wave_apply]
    refine (((((hasDerivAt_id x).const_mul (k : ℝ)).add_const (l * y)).sub_const
      (ν * t)).sin.const_mul (-(k : ℝ))).congr_deriv ?_
    simp only [smul_apply, wave_apply, id]
    ring
  have hy : dy (dy (wave k l ν)) = -((l : ℝ) ^ 2) • wave k l ν := by
    ext ⟨t, x, y⟩
    refine (hasDerivAt_dy _ t x y).unique ?_
    simp only [dy_wave_apply]
    refine (((((hasDerivAt_id y).const_mul (l : ℝ)).const_add (k * x)).sub_const
      (ν * t)).sin.const_mul (-(l : ℝ))).congr_deriv ?_
    simp only [smul_apply, wave_apply, id]
    ring
  rw [laplacian, hx, hy, ← add_smul]
  congr 1
  ring

end PeriodicPlane
