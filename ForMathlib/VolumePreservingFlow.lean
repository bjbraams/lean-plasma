/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.Matrix
/-!

# Liouville's theorem on flows without divergence

The Jacobian of a flow and the divergence of its vector field.

## i. Overview

The flow of a vector field without divergence preserves volume. The determinant of a matrix that
satisfies `M' = A M` satisfies `(det M)' = (tr A) det M`. The derivative of a flow with respect to
the initial point satisfies such an equation, where `A` is the derivative of the vector field. If
the trace of `A` is zero, the determinant keeps its initial value one.

## ii. Key results

- `Matrix.hasDerivAt_det_of_hasDerivAt_mul` : The derivative of the determinant.
- `hasDerivAt_fderiv_flow` : The differential equation of the derivative of a flow.
- `det_fderiv_flow_eq_one` : The determinant of the derivative of the flow.
- `measurePreserving_flow` : The flow preserves Haar measure.

## iii. Table of contents

- A. The determinant and the volume

## iv. References

* None.
-/

public section

open MeasureTheory

/-!

## A. The determinant and the volume

-/

/-- If the entries of a matrix satisfy `M' = A M`, the determinant satisfies
`(det M)' = (tr A) det M`. -/
lemma Matrix.hasDerivAt_det_of_hasDerivAt_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => M t i j) ((A * M t) i j) t) :
    HasDerivAt (fun t => (M t).det) (A.trace * (M t).det) t := by
  refine (Matrix.hasDerivAt_det_of_entries_adjugate h).congr_deriv ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Φ : ℝ → V → V} {b : ℝ → V → V}

/-- The derivative of a flow with respect to the initial point satisfies the linearized
equation. -/
lemma hasDerivAt_fderiv_flow (hΦ : ContDiff ℝ 2 ↿Φ)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t)
    (hb : ∀ t, Differentiable ℝ (b t)) (t : ℝ) (x w : V) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) x w) (fderiv ℝ (b t) (Φ t x) (fderiv ℝ (Φ t) x w)) t := by
  have hd := hΦ.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ ↿Φ) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hx (t : ℝ) (x : V) : HasFDerivAt (Φ t) ((fderiv ℝ ↿Φ (t, x)).comp (.inr ℝ ℝ V)) x :=
    HasFDerivAt.comp (f := fun x => (t, x)) x (hd (t, x)).hasFDerivAt
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have ht (t : ℝ) (x : V) : fderiv ℝ ↿Φ (t, x) (1, 0) = b t (Φ t x) := by
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, x)) t (hd (t, x)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))
    exact h1.unique (hflow t x)
  have hsymm := (hΦ.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) (1, 0) (0, w)
  have h1 : HasDerivAt (fun t => fderiv ℝ ↿Φ (t, x) (0, w))
      (fderiv ℝ (fderiv ℝ ↿Φ) (t, x) (1, 0) (0, w)) t := by
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, x)) t (hd2 (t, x)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))
    exact (ContinuousLinearMap.apply ℝ V ((0 : ℝ), w)).hasFDerivAt.comp_hasDerivAt t h3
  have h2 : fderiv ℝ (fderiv ℝ ↿Φ) (t, x) (0, w) (1, 0) =
      fderiv ℝ (b t) (Φ t x) (fderiv ℝ (Φ t) x w) := by
    have h3 : HasFDerivAt (fun x => fderiv ℝ ↿Φ (t, x) (1, 0))
        (((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : V))).comp
          (fderiv ℝ (fderiv ℝ ↿Φ) (t, x))).comp (.inr ℝ ℝ V)) x :=
      ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : V))).hasFDerivAt.comp (t, x)
        (hd2 (t, x)).hasFDerivAt).comp (f := fun x => (t, x)) x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have h4 : HasFDerivAt (fun x => b t (Φ t x))
        ((fderiv ℝ (b t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) x :=
      (hb t _).hasFDerivAt.comp x (hx t x).differentiableAt.hasFDerivAt
    simp only [ht] at h3
    exact congrArg (fun L => L w) (h3.unique h4)
  have hfun : (fun t => fderiv ℝ (Φ t) x w) = fun t => fderiv ℝ ↿Φ (t, x) (0, w) := by
    funext t
    rw [(hx t x).fderiv]
    rfl
  rw [hfun, ← h2, ← hsymm]
  exact h1

variable [FiniteDimensional ℝ V]

/-- The derivative of the flow of a vector field without divergence has determinant one. -/
lemma det_fderiv_flow_eq_one (hΦ : ContDiff ℝ 2 ↿Φ) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t)
    (hb : ∀ t, Differentiable ℝ (b t))
    (hdiv : ∀ t x, LinearMap.trace ℝ V (fderiv ℝ (b t) x : V →ₗ[ℝ] V) = 0) (t : ℝ) (x : V) :
    (fderiv ℝ (Φ t) x).det = 1 := by
  classical
  let e := Module.finBasis ℝ V
  let M (t : ℝ) := LinearMap.toMatrix e e (fderiv ℝ (Φ t) x : V →ₗ[ℝ] V)
  have hM (t : ℝ) : HasDerivAt (fun t => (M t).det) 0 t := by
    have h := Matrix.hasDerivAt_det_of_hasDerivAt_mul (M := M) (t := t)
      (A := LinearMap.toMatrix e e (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V)) fun i j => by
        rw [← LinearMap.toMatrix_comp]
        simp only [M, LinearMap.toMatrix_apply]
        exact (LinearMap.toContinuousLinearMap (e.coord i)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_fderiv_flow hΦ hflow hb t x (e j))
    refine h.congr_deriv ?_
    rw [← LinearMap.trace_eq_matrix_trace ℝ e, hdiv, zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hM t).differentiableAt)
    (fun t => (hM t).deriv) t 0
  have hid : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ V := by
    rw [show Φ 0 = id from funext h0, fderiv_id]
  have hdet (t : ℝ) : (M t).det = (fderiv ℝ (Φ t) x).det := LinearMap.det_toMatrix e _
  rw [hdet, hdet, hid] at hconst
  rw [hconst]
  exact LinearMap.det_id

/-- Liouville's theorem. The flow of a vector field without divergence preserves Haar measure. -/
lemma measurePreserving_flow [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (hΦ : ContDiff ℝ 2 ↿Φ) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t)
    (hb : ∀ t, Differentiable ℝ (b t))
    (hdiv : ∀ t x, LinearMap.trace ℝ V (fderiv ℝ (b t) x : V →ₗ[ℝ] V) = 0) (t : ℝ)
    (hbij : Function.Bijective (Φ t)) : MeasurePreserving (Φ t) μ μ := by
  have hc : ContDiff ℝ 2 (Φ t) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hc.continuous.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar μ (s := Set.univ) (f := Φ t)
    (f' := fderiv ℝ (Φ t)) nullMeasurableSet_univ
      (fun x _ => (hc.differentiable two_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        hbij.injective.injOn
  have hdet (x : V) : ENNReal.ofReal |(fderiv ℝ (Φ t) x).det| = 1 := by
    rw [det_fderiv_flow_eq_one hΦ h0 hflow hb hdiv t x, abs_one, ENNReal.ofReal_one]
  simp only [hdet] at h
  rwa [← Pi.one_def, withDensity_one, Measure.restrict_univ, Set.image_univ,
    hbij.surjective.range_eq, Measure.restrict_univ] at h
