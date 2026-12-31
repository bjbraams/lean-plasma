/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
import Alpha.Mathematics.ForMathlib.FlowCarriedField
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The magnetic field carried by a perfectly conducting fluid

The magnetic flux through a surface that moves with the fluid is constant.

## i. Overview

Let `X t a` be the position at time `t` of the element of fluid that starts at `a`. In a perfectly
conducting fluid the magnetic field at the moving element is determined by its initial value and
the deformation of the fluid, `B(t, X) = (DX) B₀ / det DX`. This is Cauchy's formula for the field.
It contains no derivative of the field. The motion `X` is assumed to exist for all times and to be
twice continuously differentiable. The equation of motion of the fluid is not used.

A surface that moves with the fluid keeps its magnetic flux. The element of area of the moving
surface is the image of the initial one under the cofactor matrix of `DX`, and the product with
the field does not change at any point of the surface. The flux through every part of the surface
for which the integral converges is therefore constant.

## ii. Key results

- `FluidDynamics.IsFluidMotion` : The motion of the elements of a fluid.
- `FluidDynamics.IsFluidMotion.det_pos` : The motion preserves orientation.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting.cauchy_formula` : The magnetic field
  at a moving element of fluid.
- `FluidDynamics.surfaceFlux` : The flux through a surface with parameters.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting.integrableOn_parametricNormal_iff` :
  The flux integral converges at all times if it converges initially.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting.surfaceFlux_eq` : The flux through a
  surface that moves with the fluid is constant.

## iii. Table of contents

- A. The motion of the fluid
- B. The magnetic field at a moving element
- C. The flux through a moving surface

## iv. References

* H. Alfvén, Existence of electromagnetic-hydrodynamic waves. [ref: alfven_1942]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory

/-!

## A. The motion of the fluid

-/

/-- The point `X t a` is the position at time `t` of the element of fluid that is at `a` at time
zero, for a fluid with the velocity `u`. -/
structure IsFluidMotion (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (X : Time → Space → Space) :
    Prop where
  /-- The position is twice continuously differentiable in time and in the initial point. -/
  contDiff : ContDiff ℝ 2 ↿X
  /-- The position at time zero. -/
  initial : ∀ a, X 0 a = a
  /-- The element moves with the velocity of the fluid. -/
  velocity : ∀ t a, ∂ₜᵥ (fun t => X t a) t = u t (X t a)

/-- The vector with the components of `w` as an element of the vector space of points. -/
private noncomputable def vecToSpace : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space :=
  ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basis j : Space)

/-- The point that belongs to a vector has the same components. -/
private lemma vecToSpace_apply (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    vecToSpace w i = w i := by
  simp [vecToSpace, basis_apply]

/-- The components of the derivative of a map of space in the direction `y` in terms of partial
derivatives. -/
private lemma fderiv_component {f : Space → Space} (hf : Differentiable ℝ f) (x y : Space)
    (i : Fin 3) : fderiv ℝ f x y i = ∑ j, y j * ∂[j] (fun x => f x i) x := by
  rw [fderiv_space_components i f hf]
  have h : Differentiable ℝ fun x => f x i := by fun_prop
  rw [Space.fderiv_eq_sum_deriv]
  rfl

/-- The trace of the derivative of a map of space is the sum of the partial derivatives of its
components. -/
private lemma trace_fderiv_space {f : Space → Space} (hf : Differentiable ℝ f) (x : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ f x : Space →ₗ[ℝ] Space) =
      ∑ i, ∂[i] (fun x => f x i) x := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (basis (d := 3)).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, basis_repr_apply, ContinuousLinearMap.coe_coe,
    fderiv_component hf]
  simp [basis_apply]

namespace IsFluidMotion

variable {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {X : Time → Space → Space}

/-- A function of time and position is equally often differentiable as a function of a real time
parameter and the position. -/
private lemma contDiff_line {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {n : ℕ}
    {f : Time → Space → M} (hf : ContDiff ℝ n ↿f) :
    ContDiff ℝ n ↿(fun r : ℝ => f (r • (1 : Time))) :=
  hf.comp (by fun_prop : ContDiff ℝ n fun p : ℝ × Space => (p.1 • (1 : Time), p.2))

/-- The derivative of a path with respect to a real time parameter is its velocity. -/
private lemma hasDerivAt_line {f : Time → Space} (hf : Differentiable ℝ f) (r : ℝ) :
    HasDerivAt (fun r : ℝ => f (r • (1 : Time))) (vecToSpace (∂ₜᵥ f (r • (1 : Time)))) r := by
  have hline : HasDerivAt (fun r : ℝ => r • (1 : Time)) (1 : Time) r := by
    simpa using (hasDerivAt_id r).smul_const (1 : Time)
  refine ((hf (r • (1 : Time))).hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℝ => r • (1 : Time)) r hline).congr_deriv ?_
  ext i
  rw [vecToSpace_apply, derivVec_space hf, deriv_space hf, Time.deriv_eq]

/-- The path of each element of fluid is differentiable in time. -/
private lemma differentiable_path (h : IsFluidMotion u X) (a : Space) :
    Differentiable ℝ fun t => X t a :=
  (h.contDiff.differentiable two_ne_zero).comp
    (differentiable_id.prodMk (differentiable_const a))

/-- The position of an element of fluid as a function of a real time parameter satisfies the
equation of motion with the velocity field. -/
private lemma flow (h : IsFluidMotion u X) (r : ℝ) (a : Space) :
    HasDerivAt (fun r : ℝ => X (r • (1 : Time)) a)
      (vecToSpace (u (r • (1 : Time)) (X (r • (1 : Time)) a))) r := by
  rw [← h.velocity]
  exact hasDerivAt_line (h.differentiable_path a) r

/-- A time is its numerical value times the unit of time. -/
private lemma smul_one (t : Time) : t.val • (1 : Time) = t := by
  ext
  simp

/-- The motion of the fluid preserves orientation, and it does not compress an element of fluid to
zero volume. -/
lemma det_pos (h : IsFluidMotion u X) (hu : ContDiff ℝ 1 ↿u) (t : Time) (a : Space) :
    0 < (fderiv ℝ (X t) a).det := by
  have h1 := det_fderiv_flow_pos (Φ := fun r : ℝ => X (r • (1 : Time)))
    (b := fun r x => vecToSpace (u (r • (1 : Time)) x)) (contDiff_line (n := 2) h.contDiff)
    (fun x => by simp only [zero_smul, h.initial]) h.flow
    (vecToSpace.contDiff.comp (contDiff_line (n := 1) hu)) t.val a
  rwa [smul_one] at h1

end IsFluidMotion

/-!

## B. The magnetic field at a moving element

-/

variable {M : MagnetohydrodynamicFlow} {X : Time → Space → Space}

/-- Cauchy's formula `M.magneticField(t, X) det DX = (DX) B₀` for the magnetic field at a moving
element of fluid. -/
lemma MagnetohydrodynamicFlow.IsPerfectlyConducting.cauchy_formula (h : M.IsPerfectlyConducting)
    (hX : IsFluidMotion M.velocity X)
    (hu : ContDiff ℝ 1 ↿M.velocity) (t : Time) (a : Space) (i : Fin 3) :
    (fderiv ℝ (X t) a).det * M.magneticField t (X t a) i = ∑ j, M.magneticField 0 a j *
      ∂[j] (fun a => X t a i) a := by
  have hB := h.differentiable_magneticField
  have hud := hu.differentiable one_ne_zero
  have hslice (r : ℝ) : Differentiable ℝ fun x => vecToSpace (M.velocity (r • (1 : Time)) x) :=
    vecToSpace.differentiable.comp (differentiable_fixedTime hud _)
  have hF (r : ℝ) : HasDerivAt (fun r : ℝ => vecToSpace (M.magneticField (r • (1 : Time))
      (X (r • (1 : Time)) a)))
      (fderiv ℝ (fun x => vecToSpace (M.velocity (r • (1 : Time)) x)) (X (r • (1 : Time)) a)
        (vecToSpace (M.magneticField (r • (1 : Time)) (X (r • (1 : Time)) a))) -
        LinearMap.trace ℝ Space (fderiv ℝ (fun x => vecToSpace (M.velocity (r • (1 : Time)) x))
          (X (r • (1 : Time)) a) : Space →ₗ[ℝ] Space) •
            vecToSpace (M.magneticField (r • (1 : Time)) (X (r • (1 : Time)) a))) r := by
    have hBX : Differentiable ℝ fun t => vecToSpace (M.magneticField t (X t a)) :=
      vecToSpace.differentiable.comp
        (hB.comp (differentiable_id.prodMk (hX.differentiable_path a)))
    refine (IsFluidMotion.hasDerivAt_line hBX r).congr_deriv ?_
    ext i
    have hBi : Differentiable ℝ ↿(fun t x => M.magneticField t x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hB
    have h1 := TimeAndSpace.deriv_field_path (hX.differentiable_path a) hBi
      (r • (1 : Time))
    have h2 := h.materialDerivative_magneticField (r • (1 : Time)) (X (r • (1 : Time)) a) i
    rw [FluidFlow.materialDerivative_apply] at h2
    rw [hX.velocity] at h1
    rw [vecToSpace_apply, derivVec_space hBX, trace_fderiv_space (hslice r)]
    simp only [sub_apply, smul_apply, fderiv_component (hslice r), vecToSpace_apply]
    refine h1.trans (h2.trans ?_)
    rw [Space.div, mul_comm (M.magneticField _ _ i)]
  have h1 := det_smul_eq_fderiv_flow_apply (Φ := fun r : ℝ => X (r • (1 : Time)))
    (b := fun r x => vecToSpace (M.velocity (r • (1 : Time)) x))
    (F := fun r x => vecToSpace (M.magneticField (r • (1 : Time)) x))
    (IsFluidMotion.contDiff_line (n := 2) hX.contDiff)
    (fun x => by simp only [zero_smul, hX.initial]) hX.flow
    (vecToSpace.contDiff.comp (IsFluidMotion.contDiff_line (n := 1) hu)) hF t.val
  have h2 := congrArg (fun y : Space => y i) h1
  have hXt : Differentiable ℝ (X t) := (hX.contDiff.differentiable two_ne_zero).comp
    ((differentiable_const t).prodMk differentiable_id)
  simpa only [IsFluidMotion.smul_one, zero_smul, Space.smul_apply, fderiv_component hXt,
    vecToSpace_apply, smul_eq_mul] using h2

/-!

## C. The flux through a moving surface

-/

/-- The element of area of the surface `σ` with two parameters, the cross product of the two tangent
vectors. -/
noncomputable def parametricNormal (σ : ℝ × ℝ → Space) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (fderiv ℝ σ q (1, 0) -ᵥ (0 : Space)) ⨯ₑ₃ (fderiv ℝ σ q (0, 1) -ᵥ (0 : Space))

/-- The flux of the field `B` through the part of the surface `σ` with parameters in `K`. -/
noncomputable def surfaceFlux (B : Space → EuclideanSpace ℝ (Fin 3)) (σ : ℝ × ℝ → Space)
    (K : Set (ℝ × ℝ)) : ℝ := ∫ q in K, ⟪B (σ q), parametricNormal σ q⟫_ℝ

/-- The determinant of the derivative of a map of space is the determinant of the matrix of partial
derivatives. -/
private lemma det_fderiv_space {f : Space → Space} (hf : Differentiable ℝ f) (x : Space) :
    (fderiv ℝ f x).det = (Matrix.of fun i j => ∂[j] (fun x => f x i) x).det := by
  classical
  have h := LinearMap.det_toMatrix (basis (d := 3)).toBasis
    (fderiv ℝ f x : Space →ₗ[ℝ] Space)
  refine h.symm.trans (congrArg Matrix.det ?_)
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, basis_repr_apply, ContinuousLinearMap.coe_coe,
    fderiv_component hf]
  simp [basis_apply]

/-- The flux through an element of a surface that moves with the fluid does not change. -/
lemma MagnetohydrodynamicFlow.IsPerfectlyConducting.inner_parametricNormal_eq
    (h : M.IsPerfectlyConducting)
    (hX : IsFluidMotion M.velocity X) (hu : ContDiff ℝ 1 ↿M.velocity) {σ : ℝ × ℝ → Space}
      (hσ : Differentiable ℝ σ)
    (t : Time) (q : ℝ × ℝ) :
    ⟪M.magneticField t (X t (σ q)), parametricNormal (fun q => X t (σ q)) q⟫_ℝ =
      ⟪M.magneticField 0 (σ q), parametricNormal σ q⟫_ℝ := by
  have hXt : Differentiable ℝ (X t) := (hX.contDiff.differentiable two_ne_zero).comp
    ((differentiable_const t).prodMk differentiable_id)
  have hd := (hX.det_pos hu t (σ q)).ne'
  have hC := h.cauchy_formula hX hu t (σ q)
  have hcomp (w : ℝ × ℝ) (i : Fin 3) : fderiv ℝ (fun q => X t (σ q)) q w i =
      ∑ j, fderiv ℝ σ q w j * ∂[j] (fun x => X t x i) (σ q) := by
    have h1 := ((hXt (σ q)).hasFDerivAt.comp q (hσ q).hasFDerivAt).fderiv
    rw [← fderiv_component hXt]
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] Space => L w i) h1
  refine mul_left_cancel₀ hd ?_
  rw [det_fderiv_space hXt, Matrix.det_fin_three] at hC ⊢
  simp only [Matrix.of_apply, Fin.sum_univ_three] at hC hcomp ⊢
  simp only [parametricNormal, inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two,
    Space.vsub_apply, Space.zero_apply, sub_zero, hcomp, mul_add, ← mul_assoc, hC]
  ring

/-- If the flux through the initial surface is given by a convergent integral, then so is the flux
through the surface at every other time. -/
lemma MagnetohydrodynamicFlow.IsPerfectlyConducting.integrableOn_parametricNormal_iff
    (h : M.IsPerfectlyConducting)
    (hX : IsFluidMotion M.velocity X) (hu : ContDiff ℝ 1 ↿M.velocity) {σ : ℝ × ℝ → Space}
      (hσ : Differentiable ℝ σ)
    (K : Set (ℝ × ℝ)) (t : Time) :
    IntegrableOn (fun q => ⟪M.magneticField t (X t (σ q)), parametricNormal (fun q => X t (σ q))
      q⟫_ℝ) K ↔
      IntegrableOn (fun q => ⟪M.magneticField 0 (σ q), parametricNormal σ q⟫_ℝ) K := by
  simp only [h.inner_parametricNormal_eq hX hu hσ]

/-- The flux of the magnetic field through a surface that moves with a perfectly conducting fluid is
constant. The surface is given by its initial position `σ` and may have self-intersections. The
integral converges at all times if it converges initially, by
`MagnetohydrodynamicFlow.IsPerfectlyConducting.integrableOn_parametricNormal_iff`. If it does not
    converge, then both sides are zero by
convention. -/
theorem MagnetohydrodynamicFlow.IsPerfectlyConducting.surfaceFlux_eq (h : M.IsPerfectlyConducting)
    (hX : IsFluidMotion M.velocity X)
    (hu : ContDiff ℝ 1 ↿M.velocity) {σ : ℝ × ℝ → Space} (hσ : Differentiable ℝ σ) (K : Set (ℝ × ℝ))
    (t : Time) :
    surfaceFlux (M.magneticField t) (fun q => X t (σ q)) K = surfaceFlux (M.magneticField 0) σ K :=
      by
  simp only [surfaceFlux, h.inner_parametricNormal_eq hX hu hσ]

end FluidDynamics
