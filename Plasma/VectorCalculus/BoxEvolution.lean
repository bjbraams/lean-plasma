/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.VectorCalculus.BoxIntegral
public import Plasma.VectorCalculus.CrossProduct
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import ForMathlib.ParametricIntegral
/-!

# Time-dependent fields in a box

The rate of change of integrals over a box.

## i. Overview

This module contains rules for the rate of change of integrals over a box. For a continuously
differentiable function of time and position the time derivative of the integral is the integral of
the time derivative. If the time derivative is a divergence plus a source, the rate of change of the
integral is the flux through the faces plus the integral of the source.

For periodic functions with the sides of the box as periods the flux through opposite faces cancels.

## ii. Key results

- `Plasma.deriv_integral_box` : The time derivative of an integral over a box.
- `Plasma.deriv_integral_box_of_balance` : The integral form of a local balance.
- `Plasma.IsBoxPeriodic` : Periodic functions.
- `Plasma.integral_box_div_eq_zero_of_periodic` : The integral of the divergence of a periodic
  field.

## iii. Table of contents

- A. Partial derivatives of functions of time and position
- B. Integrals over a box
- C. Periodic functions

## iv. References

The results are standard calculus.
-/

@[expose] public section

open MeasureTheory

/-!

## A. Partial derivatives of functions of time and position

-/

/-- The derivative of a function of time with respect to the real coordinate of time. -/
lemma Time.hasDerivAt_comp_mk {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    {r : ℝ} (hf : DifferentiableAt ℝ f ⟨r⟩) :
    HasDerivAt (fun r : ℝ => f ⟨r⟩) (Time.deriv f ⟨r⟩) r := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt r (Time.toRealCLE.symm : ℝ →L[ℝ] Time).hasDerivAt
  refine h1.congr_deriv ?_
  rw [Time.deriv_eq]
  have h2 : Time.toRealCLE.symm (1 : ℝ) = 1 := Time.ext (Time.one_val).symm
  exact congrArg _ h2

namespace Plasma

open Time Space Matrix

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A partial derivative with respect to position of a function of time and position. -/
lemma contDiff_uncurry_space_deriv {n : ℕ} {f : Time → Space → M}
    (hf : ContDiff ℝ (n + 1 : ℕ) ↿f) (i : Fin 3) :
    ContDiff ℝ n ↿(fun t x => ∂[i] (f t) x) := by
  have hd : Differentiable ℝ ↿f := hf.differentiable (by simp)
  have h1 : ↿(fun t x => ∂[i] (f t) x) = fun p : Time × Space => fderiv ℝ ↿f p (0, basis i) := by
    funext p
    exact fderiv_space_eq_fderiv_curry f p.1 p.2 (basis i) hd
  rw [h1]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- The partial derivative with respect to time of a function of time and position. -/
lemma contDiff_uncurry_time_deriv {n : ℕ} {f : Time → Space → M}
    (hf : ContDiff ℝ (n + 1 : ℕ) ↿f) : ContDiff ℝ n ↿(fun t x => ∂ₜ (fun t => f t x) t) := by
  have hd : Differentiable ℝ ↿f := hf.differentiable (by simp)
  have h1 : ↿(fun t x => ∂ₜ (fun t => f t x) t) =
      fun p : Time × Space => fderiv ℝ ↿f p (1, 0) := by
    funext p
    exact fderiv_time_eq_fderiv_curry f p.1 1 p.2 hd
  rw [h1]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- A function of time and position at a fixed time. -/
lemma contDiff_at_time {n : WithTop ℕ∞} {f : Time → Space → M} (hf : ContDiff ℝ n ↿f) (t : Time) :
    ContDiff ℝ n (f t) := hf.comp (contDiff_const.prodMk contDiff_id)

/-- The gradient of a scalar field has one derivative less. -/
lemma contDiff_space_grad {n : ℕ} {f : Space → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (∇ f) := by
  refine contDiff_euclidean.mpr fun i => ?_
  have h1 : ContDiff ℝ n fun x => fderiv ℝ f x (basis i) :=
    (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const
  exact (funext fun x => Space.grad_apply f x i : (fun x => ∇ f x i) = _) ▸ h1

/-- The curl of a vector field has one derivative less. -/
lemma contDiff_space_curl {n : ℕ} {f : Space → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (∇ ⨯ f) := by
  have h1 (i j : Fin 3) : ContDiff ℝ n (∂[i] fun x => f x j) :=
    ((contDiff_euclidean.mp hf j).fderiv_right (by norm_cast)).clm_apply contDiff_const
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h1 1 2).sub (h1 2 1)
  · exact (h1 2 0).sub (h1 0 2)
  · exact (h1 0 1).sub (h1 1 0)

/-- The curl of a vector field that depends on time. -/
lemma contDiff_uncurry_space_curl {n : ℕ} {f : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ (n + 1 : ℕ) ↿f) : ContDiff ℝ n ↿(fun t x => (∇ ⨯ f t) x) := by
  have h1 (i j : Fin 3) : ContDiff ℝ n ↿(fun t x => ∂[i] (fun x => f t x j) x) :=
    contDiff_uncurry_space_deriv (f := fun t x => f t x j) (contDiff_euclidean.mp hf j) i
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h1 1 2).sub (h1 2 1)
  · exact (h1 2 0).sub (h1 0 2)
  · exact (h1 0 1).sub (h1 1 0)

/-- The cross product of two continuously differentiable functions. -/
lemma contDiff_fun_cross {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => f x ⨯ₑ₃ g x := by
  have hfi (i : Fin 3) : ContDiff ℝ n fun x => f x i := contDiff_euclidean.mp hf i
  have hgi (i : Fin 3) : ContDiff ℝ n fun x => g x i := contDiff_euclidean.mp hg i
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · simpa only [Fin.zero_eta, cross_apply_zero] using
      ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa only [Fin.mk_one, cross_apply_one] using
      ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa only [Fin.reduceFinMk, cross_apply_two] using
      ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-!

## B. Integrals over a box

-/

/-- A continuous function is integrable over a box. -/
lemma integrableOn_box {f : Space → ℝ} (hf : Continuous f) (a b : Fin 3 → ℝ) :
    IntegrableOn (fun y => f (pointOfCoord y)) (Set.Icc a b) :=
  (hf.comp (contDiff_pointOfCoord (k := 0)).continuous).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The integral over a box of a continuously differentiable function is a differentiable function
of time. Its derivative is the integral of the time derivative. -/
lemma deriv_integral_box {w : Time → Space → ℝ} (hw : ContDiff ℝ 1 ↿w) (a b : Fin 3 → ℝ) :
    Differentiable ℝ (fun t => ∫ y in Set.Icc a b, w t (pointOfCoord y)) ∧
      ∀ t, ∂ₜ (fun t => ∫ y in Set.Icc a b, w t (pointOfCoord y)) t =
        ∫ y in Set.Icc a b, ∂ₜ (fun t => w t (pointOfCoord y)) t := by
  have hF : ContDiff ℝ 1 fun p : Time × (Fin 3 → ℝ) => w p.1 (pointOfCoord p.2) :=
    hw.comp (contDiff_fst.prodMk (contDiff_pointOfCoord.comp contDiff_snd))
  have h1 (t : Time) := hasFDerivAt_setIntegral_of_contDiff (μ := volume) hF
    (isCompact_Icc (a := a) (b := b)) t
  refine ⟨fun t => (h1 t).differentiableAt, fun t => ?_⟩
  have hint : Integrable (fun y : Fin 3 → ℝ => (fderiv ℝ (fun p : Time × (Fin 3 → ℝ) =>
      w p.1 (pointOfCoord p.2)) (t, y)).comp (ContinuousLinearMap.inl ℝ Time (Fin 3 → ℝ)))
        (volume.restrict (Set.Icc a b)) :=
    (((hF.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun y : Fin 3 → ℝ =>
      (t, y))).clm_comp continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  rw [Time.deriv_eq, (h1 t).fderiv, ContinuousLinearMap.integral_apply hint]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  have h2 : HasFDerivAt (fun t : Time => (t, y)) (ContinuousLinearMap.inl ℝ Time (Fin 3 → ℝ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have h3 := (hF.differentiable one_ne_zero (t, y)).hasFDerivAt.comp t h2
  rw [Time.deriv_eq]
  exact congrArg (fun L => L (1 : Time)) h3.fderiv.symm

/-- The integral form of a balance `∂w/∂t = ∇ ⬝ v + s`. The rate of change of the integral over a
box is the flux of `v` through the faces plus the integral of the source `s`. -/
lemma deriv_integral_box_of_balance {w : Time → Space → ℝ} (hw : ContDiff ℝ 1 ↿w) {t : Time}
    {v : Space → EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, ContDiff ℝ 1 fun x => v x i) {s : Space → ℝ}
    (hs : Continuous s) (h : ∀ x, ∂ₜ (fun t => w t x) t = (∇ ⬝ v) x + s x) {a b : Fin 3 → ℝ}
    (hab : a ≤ b) :
    ∂ₜ (fun t => ∫ y in Set.Icc a b, w t (pointOfCoord y)) t =
      boxFlux v a b + ∫ y in Set.Icc a b, s (pointOfCoord y) := by
  have hdiv : Continuous (∇ ⬝ v) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hv i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [(deriv_integral_box hw a b).2 t, ← integral_box_div_eq_boxFlux hv hab,
    ← integral_add (integrableOn_box hdiv a b) (integrableOn_box hs a b)]
  simp only [h]

/-!

## C. Periodic functions

-/

/-- The function `f` has the sides of the box with the corners `a` and `b` as periods. -/
def IsBoxPeriodic {β : Type*} (a b : Fin 3 → ℝ) (f : Space → β) : Prop :=
  ∀ i x, f (x + (b i - a i) • basis i) = f x

variable {a b : Fin 3 → ℝ}

/-- The partial derivatives of a periodic function are periodic. -/
lemma IsBoxPeriodic.space_deriv {f : Space → M} (hf : IsBoxPeriodic a b f) (j : Fin 3) :
    IsBoxPeriodic a b (∂[j] f) := fun i x => by
  simp only [Space.deriv_eq]
  rw [← fderiv_comp_add_right, funext (hf i)]

/-- The time derivative of a periodic function is periodic. -/
lemma IsBoxPeriodic.time_deriv {f : Time → Space → M} (hf : ∀ t, IsBoxPeriodic a b (f t))
    (t : Time) : IsBoxPeriodic a b fun x => ∂ₜ (fun t => f t x) t := fun i x => by
  simp only [fun t => hf t i x]

/-- The flux of a periodic field through the faces of the box is zero. -/
lemma integral_box_div_eq_zero_of_periodic {v : Space → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, ContDiff ℝ 1 fun x => v x i) (hab : a ≤ b) (hp : IsBoxPeriodic a b v) :
    ∫ y in Set.Icc a b, (∇ ⬝ v) (pointOfCoord y) = 0 := by
  refine integral_box_div_eq_zero hv hab fun i y _ => ?_
  rw [pointOfCoord_update y i (a i) (b i), hp i]

end Plasma
