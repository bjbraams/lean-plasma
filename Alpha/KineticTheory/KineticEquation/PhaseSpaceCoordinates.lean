/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Algebra.Module.Determinant
import Alpha.Mathematics.ForMathlib.PiolaIdentity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-!

# Kinetic equations in moving coordinates on phase space

The form of the kinetic equation in coordinates that depend on time.

## i. Overview

Kinetic theory uses coordinates on phase space that depend on time, for example the position, the
parallel velocity, the magnetic moment and the gyrophase of the guiding center in a changing
magnetic field. Let `Z = ψ t z` be the position and velocity of the particle with the coordinates
`z`. The distribution function `F` with respect to `Z` satisfies the conservation law
`∂F/∂t + div (F W) = S`, where `W` is the velocity on phase space and `S` is the density of sources
and collisions.

With respect to the coordinates `z` the density is `f = (det Dψ) F`, and a particle moves with
the velocity `w = (Dψ)⁻¹ (W - ∂ψ/∂t)`. The density satisfies the conservation law
`∂f/∂t + div (f w) = (det Dψ) S`. It has the same form, and the number of particles in a region
of phase space does not depend on the coordinates. The determinant `det Dψ` is the Jacobian of the
coordinates.

The phase space is a finite-dimensional real vector space `V`, and the divergence is the trace of
the derivative.

## ii. Key results

- `KineticTheory.coordinateDensity` : The density with respect to the coordinates.
- `KineticTheory.coordinateVelocity` : The velocity with respect to the coordinates.
- `KineticTheory.coordinateDensity_conservation` : The transformation of the conservation law.
- `KineticTheory.conservationLaw_iff` : The two conservation laws are equivalent.
- `KineticTheory.setIntegral_coordinateDensity` : The number of particles in a region.

## iii. Table of contents

- A. The density and the velocity
- B. The conservation law
- C. The number of particles

## iv. References

* R. D. Hazeltine, Recursive derivation of drift-kinetic equation. [ref: hazeltine_1973]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-!

## A. The density and the velocity

-/

/-- The Jacobian `det Dψ` of the coordinates `ψ` at time `t`. -/
noncomputable def phaseSpaceJacobian (ψ : ℝ → V → V) (t : ℝ) (z : V) : ℝ := (fderiv ℝ (ψ t) z).det

/-- The density `(det Dψ) F(ψ)` with respect to the coordinates of particles with the density `F` on
phase space. -/
noncomputable def coordinateDensity (ψ : ℝ → V → V) (F : ℝ → V → ℝ) (t : ℝ) (z : V) : ℝ :=
  phaseSpaceJacobian ψ t z * F t (ψ t z)

/-- The velocity `(Dψ)⁻¹ (W(ψ) - ∂ψ/∂t)` with respect to the coordinates of particles with the
velocity `W` on phase space. -/
noncomputable def coordinateVelocity (ψ : ℝ → V → V) (W : ℝ → V → V) (t : ℝ) (z : V) : V :=
  (fderiv ℝ (ψ t) z).inverse (W t (ψ t z) - deriv (fun t => ψ t z) t)

/-- The expression `∂F/∂t + div (F W)` of a conservation law. -/
noncomputable def conservationOperator (F : ℝ → V → ℝ) (W : ℝ → V → V) (t : ℝ) (z : V) : ℝ :=
  deriv (fun t => F t z) t +
    LinearMap.trace ℝ V (fderiv ℝ (fun z => F t z • W t z) z : V →ₗ[ℝ] V)

variable {ψ : ℝ → V → V} {F : ℝ → V → ℝ} {W : ℝ → V → V} {t : ℝ} {z : V}

/-- The velocity with respect to the coordinates satisfies `(Dψ) w + ∂ψ/∂t = W`. -/
lemma fderiv_coordinateVelocity (hinv : (fderiv ℝ (ψ t) z).IsInvertible) (W : ℝ → V → V) :
    fderiv ℝ (ψ t) z (coordinateVelocity ψ W t z) + deriv (fun t => ψ t z) t = W t (ψ t z) := by
  have h := congrArg (fun L => L (W t (ψ t z) - deriv (fun t => ψ t z) t)) hinv.self_comp_inverse
  rw [coordinateVelocity]
  exact eq_sub_iff_add_eq.mp h

/-!

## B. The conservation law

-/

/-- The derivative of the coordinates with respect to the point at a fixed time. -/
private lemma slice (hψ : ContDiff ℝ 2 ↿ψ) (t : ℝ) (z : V) :
    HasFDerivAt (ψ t) ((fderiv ℝ ↿ψ (t, z)).comp (.inr ℝ ℝ V)) z :=
  HasFDerivAt.comp (f := fun z => (t, z)) z (hψ.differentiable two_ne_zero (t, z)).hasFDerivAt
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))

/-- The derivative of the coordinates with respect to time at a fixed point. -/
private lemma slice_time (hψ : ContDiff ℝ 2 ↿ψ) (t : ℝ) (z : V) :
    HasDerivAt (fun t => ψ t z) (fderiv ℝ ↿ψ (t, z) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, z)) t
    (hψ.differentiable two_ne_zero (t, z)).hasFDerivAt
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))

/-- The derivative of the coordinates with respect to time and point is differentiable. -/
private lemma differentiable_fderiv_uncurry (hψ : ContDiff ℝ 2 ↿ψ) :
    Differentiable ℝ (fderiv ℝ ↿ψ) :=
  (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

/-- The derivative with respect to the coordinates of the velocity of the coordinate system. -/
private lemma hasFDerivAt_frameVelocity (hψ : ContDiff ℝ 2 ↿ψ) (t : ℝ) (z : V) :
    HasFDerivAt (fun z => deriv (fun t => ψ t z) t)
      ((fderiv ℝ (fderiv ℝ ↿ψ) (t, z) (1, 0)).comp (.inr ℝ ℝ V)) z := by
  have h1 : (fun z => deriv (fun t => ψ t z) t) = fun z => fderiv ℝ ↿ψ (t, z) (1, 0) :=
    funext fun z => (slice_time hψ t z).deriv
  have h2 := (differentiable_fderiv_uncurry hψ (t, z)).hasFDerivAt.comp (f := fun z => (t, z)) z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  rw [h1]
  refine (h2.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : V)) z)).congr_fderiv ?_
  ext w
  have hs := (hψ.contDiffAt (x := (t, z))).isSymmSndFDerivAt (by simp) (0, w) (1, 0)
  simpa using hs

/-- The derivative with respect to time of the derivative with respect to the coordinates. -/
private lemma hasDerivAt_fderiv_coordinates (hψ : ContDiff ℝ 2 ↿ψ) (t : ℝ) (z : V) :
    HasDerivAt (fun t => fderiv ℝ (ψ t) z)
      ((fderiv ℝ (fderiv ℝ ↿ψ) (t, z) (1, 0)).comp (.inr ℝ ℝ V)) t := by
  have h1 : (fun t => fderiv ℝ (ψ t) z) = fun t => (fderiv ℝ ↿ψ (t, z)).comp (.inr ℝ ℝ V) :=
    funext fun t => (slice hψ t z).fderiv
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, z)) t
    (differentiable_fderiv_uncurry hψ (t, z)).hasFDerivAt
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  rw [h1]
  exact (h2.clm_comp (hasDerivAt_const t _)).congr_deriv (by simp)

/-- The derivative with respect to time of a function on phase space along a path. -/
private lemma hasDerivAt_along_path {y : ℝ → V} {y' : V} (hF : DifferentiableAt ℝ ↿F (t, y t))
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => F t (y t)) (deriv (fun t' => F t' (y t)) t + fderiv ℝ (F t) (y t) y')
      t := by
  have hFx : HasFDerivAt (F t) ((fderiv ℝ ↿F (t, y t)).comp (.inr ℝ ℝ V)) (y t) :=
    HasFDerivAt.comp (f := fun z => (t, z)) _ hF.hasFDerivAt
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))
  have hFt : HasDerivAt (fun t' => F t' (y t)) (fderiv ℝ ↿F (t, y t) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ => (t', y t)) t hF.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
  have h := HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ => (t', y t')) t hF.hasFDerivAt
    ((hasDerivAt_id t).prodMk hy)
  refine h.congr_deriv ?_
  rw [hFt.deriv, hFx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ← map_add]
  simp

variable [FiniteDimensional ℝ V]

/-- The trace of a linear map does not change under the conjugation with an invertible map. -/
private lemma trace_inverse_comp_comp {M : V →L[ℝ] V} (hinv : M.IsInvertible) (A : V →L[ℝ] V) :
    LinearMap.trace ℝ V (M.inverse.comp (A.comp M) : V →ₗ[ℝ] V) =
      LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) := by
  refine (LinearMap.trace_comp_comm' (A.comp M : V →ₗ[ℝ] V) (M.inverse : V →ₗ[ℝ] V)).trans
    (congrArg _ ?_)
  ext w
  exact congrArg A (congrArg (fun L => L w) hinv.self_comp_inverse)

/-- The trace of the map `w ↦ l (M w) M⁻¹ c` is `l c`. -/
private lemma trace_inverse_comp_smulRight {M : V →L[ℝ] V} (hinv : M.IsInvertible) (l : V →L[ℝ] ℝ)
    (c : V) :
    LinearMap.trace ℝ V (M.inverse.comp ((l.comp M).smulRight c) : V →ₗ[ℝ] V) = l c := by
  have h1 : (M.inverse.comp ((l.comp M).smulRight c) : V →ₗ[ℝ] V) =
      ((l.comp M : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ).smulRight (M.inverse c) := by
    ext w
    simp
  rw [h1, LinearMap.trace_smulRight]
  exact congrArg l (congrArg (fun L => L c) hinv.self_comp_inverse)

/-- The transformation of a conservation law. The expression `∂f/∂t + div (f w)` for the density
and the velocity with respect to the coordinates is the Jacobian times the expression
`∂F/∂t + div (F W)` at the corresponding point of phase space. -/
lemma coordinateDensity_conservation (hψ : ContDiff ℝ 2 ↿ψ)
    (hinv : (fderiv ℝ (ψ t) z).IsInvertible) (hF : DifferentiableAt ℝ ↿F (t, ψ t z))
    (hW : DifferentiableAt ℝ (W t) (ψ t z)) :
    conservationOperator (coordinateDensity ψ F) (coordinateVelocity ψ W) t z =
      phaseSpaceJacobian ψ t z * conservationOperator F W t (ψ t z) := by
  set M := fderiv ℝ (ψ t) z with hMdef
  set D := (fderiv ℝ (fderiv ℝ ↿ψ) (t, z) (1, 0)).comp (.inr ℝ ℝ V)
  set c := fun z => deriv (fun t => ψ t z) t with hcdef
  have hψt : ContDiff ℝ 2 (ψ t) := hψ.comp (by fun_prop : ContDiff ℝ 2 fun z : V => (t, z))
  have hψd : HasFDerivAt (ψ t) M z := (slice hψ t z).differentiableAt.hasFDerivAt
  have hc : HasFDerivAt c D z := hasFDerivAt_frameVelocity hψ t z
  have hctime : HasDerivAt (fun t => ψ t z) (c z) t := by
    have h := slice_time hψ t z
    rwa [← h.deriv] at h
  have hFx : DifferentiableAt ℝ (F t) (ψ t z) :=
    hF.comp (f := fun z => (t, z)) _ (by fun_prop)
  have hFpath : HasDerivAt (fun t => F t (ψ t z)) (deriv (fun t' => F t' (ψ t z)) t +
      fderiv ℝ (F t) (ψ t z) (c z)) t := hasDerivAt_along_path hF hctime
  -- The rate of change of the density with respect to the coordinates.
  have hJ := hasDerivAt_det_clm (hasDerivAt_fderiv_coordinates hψ t z) hinv
  have htime : deriv (fun t => coordinateDensity ψ F t z) t =
      M.det * LinearMap.trace ℝ V (M.inverse.comp D : V →ₗ[ℝ] V) * F t (ψ t z) +
        M.det * (deriv (fun t' => F t' (ψ t z)) t + fderiv ℝ (F t) (ψ t z) (c z)) :=
    (hJ.fun_mul hFpath).deriv
  -- The divergence of the flux with respect to the coordinates.
  have hY : HasFDerivAt (fun z => F t (ψ t z) • (W t (ψ t z) - c z))
      ((fderiv ℝ (fun z => F t z • W t z) (ψ t z)).comp M -
        (F t (ψ t z) • D + ((fderiv ℝ (F t) (ψ t z)).comp M).smulRight (c z))) z := by
    have h1 := (hFx.fun_smul hW).hasFDerivAt.comp z hψd
    have h2 := (hFx.hasFDerivAt.comp z hψd).smul hc
    refine (h1.sub h2).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [smul_sub]
  have hflux : (fun z => coordinateDensity ψ F t z • coordinateVelocity ψ W t z) = fun z =>
      (fderiv ℝ (ψ t) z).det • (fderiv ℝ (ψ t) z).inverse (F t (ψ t z) • (W t (ψ t z) - c z)) := by
    funext z
    rw [coordinateDensity, coordinateVelocity, phaseSpaceJacobian, mul_smul, map_smul]
  have hdivergence := trace_fderiv_piola hψt hinv hY.differentiableAt
  rw [hY.fderiv, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, trace_inverse_comp_comp hinv,
    trace_inverse_comp_smulRight hinv, smul_eq_mul] at hdivergence
  rw [conservationOperator, htime, hflux, hdivergence, conservationOperator, phaseSpaceJacobian,
    ← hMdef]
  ring

/-- The density on phase space satisfies a conservation law with the source `S` if and only if the
density with respect to the coordinates satisfies the conservation law with the velocity of the
coordinates and the source times the Jacobian. -/
lemma conservationLaw_iff (hψ : ContDiff ℝ 2 ↿ψ) (hinv : (fderiv ℝ (ψ t) z).IsInvertible)
    (hF : DifferentiableAt ℝ ↿F (t, ψ t z)) (hW : DifferentiableAt ℝ (W t) (ψ t z))
    (S : ℝ → V → ℝ) :
    conservationOperator F W t (ψ t z) = S t (ψ t z) ↔
      conservationOperator (coordinateDensity ψ F) (coordinateVelocity ψ W) t z =
        coordinateDensity ψ S t z := by
  have hJ : phaseSpaceJacobian ψ t z ≠ 0 := by
    have h1 := congrArg ContinuousLinearMap.det hinv.self_comp_inverse
    have h2 : ((fderiv ℝ (ψ t) z).comp (fderiv ℝ (ψ t) z).inverse).det =
        (fderiv ℝ (ψ t) z).det * (fderiv ℝ (ψ t) z).inverse.det := LinearMap.det_comp _ _
    have h3 : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
    rw [h2, h3] at h1
    exact left_ne_zero_of_mul_eq_one h1
  rw [coordinateDensity_conservation hψ hinv hF hW, coordinateDensity, mul_right_inj' hJ]

/-!

## C. The number of particles

-/

/-- The number of particles with coordinates in `K`, for coordinates that preserve orientation, is
the number of particles in the corresponding region of phase space. -/
lemma setIntegral_coordinateDensity [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (hψ : ContDiff ℝ 2 ↿ψ) {K : Set V} (hK : MeasurableSet K)
    (hinj : Set.InjOn (ψ t) K) (hpos : ∀ z ∈ K, 0 < phaseSpaceJacobian ψ t z) (F : ℝ → V → ℝ) :
    ∫ z in K, coordinateDensity ψ F t z ∂μ = ∫ Z in ψ t '' K, F t Z ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hK
    (fun z _ => (slice hψ t z).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hK fun z hz => ?_
  rw [← phaseSpaceJacobian, abs_of_pos (hpos z hz), coordinateDensity, smul_eq_mul]

end KineticTheory
