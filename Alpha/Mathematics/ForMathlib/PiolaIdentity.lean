/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.VolumePreservingFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
/-!

# The Piola identity

The divergence of a vector field that is pulled back as a density.

## i. Overview

Let `ψ` be a twice differentiable map of a finite-dimensional vector space with invertible
derivative. For a vector field `Y` along `ψ` let `(det Dψ) (Dψ)⁻¹ Y` be the field that is pulled
back with the weight of a density. The divergence of the pulled back field is
`(det Dψ) tr ((Dψ)⁻¹ DY)`. In this formula the second derivative of `ψ` does not appear. For
`Y = X ∘ ψ` the right side is `(det Dψ) (div X) ∘ ψ`.

The divergence of a vector field is written as the trace of its derivative.

## ii. Key results

- `hasDerivAt_det_clm` : The derivative of the determinant of a path of invertible linear maps.
- `hasDerivAt_inverse_clm` : The derivative of the inverse along such a path.
- `trace_fderiv_piola` : The Piola identity.
- `trace_fderiv_piola_comp` : The case of a composition.

## iii. Table of contents

- A. The determinant and the identity

## iv. References

* None.
-/

public section

open ContinuousLinearMap

/-!

## A. The determinant and the identity

-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The derivative of the determinant of a path of linear maps at an invertible map is
`(det M) tr (M⁻¹ M')`. -/
lemma hasDerivAt_det_clm {M : ℝ → V →L[ℝ] V} {M' : V →L[ℝ] V} {t : ℝ} (hM : HasDerivAt M M' t)
    (hinv : (M t).IsInvertible) : HasDerivAt (fun t => (M t).det)
      ((M t).det * LinearMap.trace ℝ V ((M t).inverse.comp M' : V →ₗ[ℝ] V)) t := by
  classical
  let e := Module.finBasis ℝ V
  let N (t : ℝ) := LinearMap.toMatrix e e (M t : V →ₗ[ℝ] V)
  have hcomp : M' = (M'.comp (M t).inverse).comp (M t) := by
    rw [ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self, ContinuousLinearMap.comp_id]
  have h := Matrix.hasDerivAt_det_of_hasDerivAt_mul (M := N) (t := t)
    (A := LinearMap.toMatrix e e (M'.comp (M t).inverse : V →ₗ[ℝ] V)) fun i j => by
      rw [← LinearMap.toMatrix_comp]
      simp only [N, LinearMap.toMatrix_apply]
      have h1 : HasDerivAt (fun t => M t (e j)) (M' (e j)) t :=
        hM.clm_apply (hasDerivAt_const t (e j)) |>.congr_deriv (by simp)
      refine ((LinearMap.toContinuousLinearMap (e.coord i)).hasFDerivAt.comp_hasDerivAt t
        h1).congr_deriv ?_
      nth_rewrite 1 [hcomp]
      rfl
  have hdet (t : ℝ) : (N t).det = (M t).det := LinearMap.det_toMatrix e _
  simp only [hdet, ← LinearMap.trace_eq_matrix_trace ℝ e] at h
  rw [mul_comm]
  refine h.congr_deriv (congrArg (· * _) ?_)
  exact LinearMap.trace_comp_comm' _ _

/-- The derivative of the inverse along a path of linear maps at an invertible map is
`-M⁻¹ M' M⁻¹`. -/
lemma hasDerivAt_inverse_clm {M : ℝ → V →L[ℝ] V} {M' : V →L[ℝ] V} {t : ℝ}
    (hM : HasDerivAt M M' t) (hinv : (M t).IsInvertible) :
    HasDerivAt (fun t => (M t).inverse) (-((M t).inverse.comp (M'.comp (M t).inverse))) t := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨e, he⟩ := hinv
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm e)
  have h2 : (((ContinuousLinearEquiv.unitsEquiv ℝ V).symm e : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) = M t := he
  rw [h2] at h1
  have h3 := h1.comp_hasDerivAt t hM
  rw [ringInverse_eq_inverse] at h3
  refine h3.congr_deriv ?_
  rw [← he, inverse_equiv]
  rfl

/-- The derivative of the determinant of a family of linear maps in the direction `w` is
`(det M) tr (M⁻¹ DM(w))`. -/
private lemma fderiv_det_clm_apply {M : V → V →L[ℝ] V} {z : V} (hM : DifferentiableAt ℝ M z)
    (hinv : (M z).IsInvertible) (w : V) : fderiv ℝ (fun z => (M z).det) z w =
      (M z).det * LinearMap.trace ℝ V ((M z).inverse.comp (fderiv ℝ M z w) : V →ₗ[ℝ] V) := by
  have hdet : DifferentiableAt ℝ (fun z => (M z).det) z :=
    ((ContinuousLinearMap.contDiff_det (r := 1)).differentiable one_ne_zero _).comp z hM
  have hpt : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h1 := hasDerivAt_det_clm (hM.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpt (by simp))
    (by simpa using hinv)
  simp only [Function.comp_apply, zero_smul, add_zero] at h1
  exact (hdet.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpt (by simp)).unique h1

/-- The derivative of the inverse of a family of linear maps in the direction `w` is
`-M⁻¹ DM(w) M⁻¹`. -/
private lemma fderiv_inverse_clm_apply {M : V → V →L[ℝ] V} {z : V}
    (hM : DifferentiableAt ℝ M z) (hinv : (M z).IsInvertible) :
    DifferentiableAt ℝ (fun z => (M z).inverse) z ∧ ∀ w, fderiv ℝ (fun z => (M z).inverse) z w =
      -((M z).inverse.comp ((fderiv ℝ M z w).comp (M z).inverse)) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hinvd : DifferentiableAt ℝ (fun z => (M z).inverse) z := by
    obtain ⟨e, he⟩ := hinv
    have h1 : DifferentiableAt ℝ (inverse : (V →L[ℝ] V) → V →L[ℝ] V) (M z) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 1) e).differentiableAt one_ne_zero
    exact h1.comp z hM
  refine ⟨hinvd, fun w => ?_⟩
  have hpt : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h1 := hasDerivAt_inverse_clm
    (hM.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpt (by simp)) (by simpa using hinv)
  simp only [Function.comp_apply, zero_smul, add_zero] at h1
  exact (hinvd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpt (by simp)).unique h1

/-- The Piola identity. The divergence of the field `(det Dψ) (Dψ)⁻¹ Y` is
`(det Dψ) tr ((Dψ)⁻¹ DY)`. -/
lemma trace_fderiv_piola {ψ : V → V} {Y : V → V} (hψ : ContDiff ℝ 2 ψ) {z : V}
    (hinv : (fderiv ℝ ψ z).IsInvertible) (hY : DifferentiableAt ℝ Y z) :
    LinearMap.trace ℝ V (fderiv ℝ (fun z => (fderiv ℝ ψ z).det • (fderiv ℝ ψ z).inverse (Y z)) z :
      V →ₗ[ℝ] V) = (fderiv ℝ ψ z).det *
        LinearMap.trace ℝ V ((fderiv ℝ ψ z).inverse.comp (fderiv ℝ Y z) : V →ₗ[ℝ] V) := by
  have hM : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  set M := fderiv ℝ ψ z with hMdef
  set S := fderiv ℝ (fderiv ℝ ψ) z
  set u := M.inverse (Y z)
  have hdet : DifferentiableAt ℝ (fun z => (fderiv ℝ ψ z).det) z :=
    ((ContinuousLinearMap.contDiff_det (r := 1)).differentiable one_ne_zero _).comp z hM
  obtain ⟨hinvd, hd2⟩ := fderiv_inverse_clm_apply hM hinv
  have hd1 := fderiv_det_clm_apply hM hinv
  have hsymm (w : V) : S w u = S u w :=
    (hψ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) w u
  have hfd : (fderiv ℝ (fun z => (fderiv ℝ ψ z).det • (fderiv ℝ ψ z).inverse (Y z)) z :
      V →ₗ[ℝ] V) = (fderiv ℝ (fun z => (fderiv ℝ ψ z).det) z : V →ₗ[ℝ] ℝ).smulRight u +
        M.det • ((M.inverse.comp (fderiv ℝ Y z) : V →ₗ[ℝ] V) -
          (M.inverse.comp (S u) : V →ₗ[ℝ] V)) := by
    ext w
    have h1 := (hdet.hasFDerivAt.smul (hinvd.hasFDerivAt.clm_apply hY.hasFDerivAt)).fderiv
    refine (congrArg (fun L => L w) h1).trans ?_
    simp only [_root_.add_apply, _root_.smul_apply, smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hd2, _root_.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, ← hMdef]
    rw [hsymm w, add_comm, sub_eq_add_neg]
  rw [hfd, map_add, map_smul, map_sub, LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, hd1, smul_eq_mul]
  ring

/-- The Piola identity for a composition. The divergence of `(det Dψ) (Dψ)⁻¹ (X ∘ ψ)` is
`(det Dψ) (div X) ∘ ψ`. -/
lemma trace_fderiv_piola_comp {ψ X : V → V} (hψ : ContDiff ℝ 2 ψ) {z : V}
    (hinv : (fderiv ℝ ψ z).IsInvertible) (hX : DifferentiableAt ℝ X (ψ z)) :
    LinearMap.trace ℝ V (fderiv ℝ (fun z =>
      (fderiv ℝ ψ z).det • (fderiv ℝ ψ z).inverse (X (ψ z))) z : V →ₗ[ℝ] V) =
        (fderiv ℝ ψ z).det * LinearMap.trace ℝ V (fderiv ℝ X (ψ z) : V →ₗ[ℝ] V) := by
  have hd := (hψ.differentiable two_ne_zero) z
  refine (trace_fderiv_piola hψ hinv (hX.comp z hd)).trans ?_
  rw [fderiv_comp z hX hd]
  congr 1
  refine (LinearMap.trace_comp_comm' ((fderiv ℝ X (ψ z)).comp (fderiv ℝ ψ z) : V →ₗ[ℝ] V)
    ((fderiv ℝ ψ z).inverse : V →ₗ[ℝ] V)).trans ?_
  congr 1
  ext w
  exact congrArg (fderiv ℝ X (ψ z)) (congrArg (fun L => L w) hinv.self_comp_inverse)
