/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.VolumePreservingFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!

# Vector fields that are carried by a flow

Transport of a vector field as a density of line elements.

## i. Overview

Let `Φ` be the flow of the time-dependent vector field `b`. A vector field `F` that satisfies
`∂F/∂t + DF b = Db F - (tr Db) F` is carried by the flow as a density of line elements: its value at
the moving point is the image of the initial value under the derivative of the flow, divided by the
determinant of this derivative. For the magnetic field of an ideal fluid this is Cauchy's formula.

The proof uses that a solution of a linear differential equation that vanishes once vanishes always.
The same fact shows that the determinant of the derivative of the flow stays positive.

## ii. Key results

- `eq_zero_of_hasDerivAt_clm` : Uniqueness of the zero solution of a linear equation.
- `hasDerivAt_det_fderiv_flow` : The rate of change of the determinant of the derivative of a flow.
- `det_fderiv_flow_pos` : This determinant is positive.
- `det_smul_eq_fderiv_flow_apply` : The formula for a carried vector field.

## iii. Table of contents

- A. Fields that commute with a flow

## iv. References

* None.
-/

public section

open Set

/-!

## A. Fields that commute with a flow

-/

/-- A solution of the linear equation `f' = A f` with continuous coefficients that vanishes at one
time is zero. -/
lemma eq_zero_of_hasDerivAt_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {f : ℝ → E}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t) {t₀ : ℝ} (h₀ : f t₀ = 0) (t : ℝ) : f t = 0 := by
  set a := min t t₀ - 1
  set b := max t t₀ + 1
  have hmem (s : ℝ) (h1 : min t t₀ ≤ s) (h2 : s ≤ max t t₀) : s ∈ Ioo a b :=
    ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hA.continuousOn
  have hLip (s : ℝ) (hs : s ∈ Ioo a b) : LipschitzOnWith C.toNNReal (A s) univ := by
    refine ((A s).lipschitzWith.weaken ?_).lipschitzOnWith
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC s (Ioo_subset_Icc_self hs)).trans (Real.le_coe_toNNReal C)
  exact ODE_solution_unique_of_mem_Ioo (v := fun s => A s) (s := fun _ => univ) (g := fun _ => 0)
    hLip (hmem t₀ (min_le_right _ _) (le_max_right _ _)) (fun s _ => ⟨hf s, mem_univ _⟩)
    (fun s _ => ⟨by simpa using hasDerivAt_const s (0 : E), mem_univ _⟩) h₀
    (hmem t (min_le_left _ _) (le_max_left _ _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Φ : ℝ → V → V} {b F : ℝ → V → V}

/-- The determinant of the derivative of a flow changes at the rate given by the trace of the
derivative of the vector field. -/
lemma hasDerivAt_det_fderiv_flow (hΦ : ContDiff ℝ 2 ↿Φ)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t)
    (hb : ∀ t, Differentiable ℝ (b t)) (t : ℝ) (x : V) :
    HasDerivAt (fun t => (fderiv ℝ (Φ t) x).det)
      (LinearMap.trace ℝ V (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V) * (fderiv ℝ (Φ t) x).det) t := by
  classical
  let e := Module.finBasis ℝ V
  let M (t : ℝ) := LinearMap.toMatrix e e (fderiv ℝ (Φ t) x : V →ₗ[ℝ] V)
  have h := Matrix.hasDerivAt_det_of_hasDerivAt_mul (M := M) (t := t)
    (A := LinearMap.toMatrix e e (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V)) fun i j => by
      rw [← LinearMap.toMatrix_comp]
      simp only [M, LinearMap.toMatrix_apply]
      exact (LinearMap.toContinuousLinearMap (e.coord i)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fderiv_flow hΦ hflow hb t x (e j))
  have hdet (t : ℝ) : (M t).det = (fderiv ℝ (Φ t) x).det := LinearMap.det_toMatrix e _
  simp only [hdet, ← LinearMap.trace_eq_matrix_trace ℝ e] at h
  exact h

omit [FiniteDimensional ℝ V] in
/-- The derivative of the vector field, evaluated along a path of the flow, is continuous in time.
-/
private lemma continuous_fderiv_along (hΦ : ContDiff ℝ 2 ↿Φ) (hb : ContDiff ℝ 1 ↿b) (x : V) :
    Continuous fun t => fderiv ℝ (b t) (Φ t x) := by
  have h1 : (fun t => fderiv ℝ (b t) (Φ t x)) =
      fun t => (fderiv ℝ ↿b (t, Φ t x)).comp (.inr ℝ ℝ V) := by
    funext t
    exact (HasFDerivAt.comp (f := fun x => (t, x)) _
      (hb.differentiable one_ne_zero (t, Φ t x)).hasFDerivAt
        ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).fderiv
  rw [h1]
  have h2 : Continuous fun t => Φ t x := hΦ.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
    (t, x))
  exact ((hb.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk h2)).clm_comp
    continuous_const

omit [FiniteDimensional ℝ V] in
/-- The vector field at a fixed time is differentiable in position. -/
private lemma differentiable_slice (hb : ContDiff ℝ 1 ↿b) (t : ℝ) : Differentiable ℝ (b t) :=
  (hb.differentiable one_ne_zero).comp ((differentiable_const t).prodMk differentiable_id)

omit [FiniteDimensional ℝ V] in
/-- The derivative of the flow at time zero is the identity. -/
private lemma fderiv_flow_zero (h0 : ∀ x, Φ 0 x = x) (x : V) :
    fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ V := by
  rw [show Φ 0 = id from funext h0, fderiv_id]

/-- The determinant of the derivative of a flow is positive. -/
lemma det_fderiv_flow_pos (hΦ : ContDiff ℝ 2 ↿Φ) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t) (hb : ContDiff ℝ 1 ↿b) (t : ℝ)
    (x : V) : 0 < (fderiv ℝ (Φ t) x).det := by
  have hd := fun t => hasDerivAt_det_fderiv_flow hΦ hflow (differentiable_slice hb) t x
  have hone : (fderiv ℝ (Φ 0) x).det = 1 := by
    rw [fderiv_flow_zero h0]
    exact LinearMap.det_id
  have htr : Continuous fun t => LinearMap.trace ℝ V (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V) := by
    have h1 : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V (L : V →ₗ[ℝ] V) :=
      (LinearMap.trace ℝ V ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
    exact h1.comp (continuous_fderiv_along hΦ hb x)
  have hne (t : ℝ) : (fderiv ℝ (Φ t) x).det ≠ 0 := by
    intro h
    have h2 := eq_zero_of_hasDerivAt_clm (A := fun t =>
      LinearMap.trace ℝ V (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V) • ContinuousLinearMap.id ℝ ℝ)
      (htr.smul continuous_const) (f := fun t => (fderiv ℝ (Φ t) x).det)
      (fun s => by simpa using hd s) h 0
    rw [hone] at h2
    exact one_ne_zero h2
  by_contra hneg
  have hc : Continuous fun t => (fderiv ℝ (Φ t) x).det :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.mp hneg⟩
    ⟨0, by rw [hone]; exact zero_le_one⟩
  exact hne s hs

/-- Cauchy's formula. A vector field with `∂F/∂t + DF b = Db F - (tr Db) F`, multiplied by the
determinant of the derivative of the flow, is the image of its initial value under this
derivative. -/
lemma det_smul_eq_fderiv_flow_apply (hΦ : ContDiff ℝ 2 ↿Φ) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun t => Φ t x) (b t (Φ t x)) t) (hb : ContDiff ℝ 1 ↿b)
    {x : V} (hF : ∀ t, HasDerivAt (fun t => F t (Φ t x)) (fderiv ℝ (b t) (Φ t x) (F t (Φ t x)) -
      LinearMap.trace ℝ V (fderiv ℝ (b t) (Φ t x) : V →ₗ[ℝ] V) • F t (Φ t x)) t) (t : ℝ) :
    (fderiv ℝ (Φ t) x).det • F t (Φ t x) = fderiv ℝ (Φ t) x (F 0 x) := by
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_clm (A := fun t => fderiv ℝ (b t) (Φ t x))
    (continuous_fderiv_along hΦ hb x) (f := fun t =>
      (fderiv ℝ (Φ t) x).det • F t (Φ t x) - fderiv ℝ (Φ t) x (F 0 x)) (fun s => ?_) (t₀ := 0) ?_ t)
  · refine (((hasDerivAt_det_fderiv_flow hΦ hflow (differentiable_slice hb) s x).fun_smul
      (hF s)).fun_sub (hasDerivAt_fderiv_flow hΦ hflow (differentiable_slice hb) s x
        (F 0 x))).congr_deriv ?_
    rw [map_sub, map_smul]
    module
  · rw [fderiv_flow_zero h0, h0]
    have h1 : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
    rw [h1, one_smul, ContinuousLinearMap.id_apply, sub_self]
