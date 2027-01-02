/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.SurfaceAverage
public import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-!

# The surface average of a divergence

The averaged divergence of a flux as the derivative of the total flux.

## i. Overview

A family of nested toroidal surfaces is described by the position `X(Φ, θ, ζ)` as a function of the
label `Φ` and two angles. The tangent vectors `X_Φ`, `X_θ`, `X_ζ` are the derivatives of the
position, and `J = X_Φ ⬝ (X_θ ⨯ X_ζ)` is the Jacobian. If `Φ` is also the function of position with
the value `Φ` on the surface then `X_θ ⨯ X_ζ = J ∇Φ`. The element of area is `|X_θ ⨯ X_ζ| dθ dζ`, so
that `J dθ dζ = dS / |∇Φ|` for positive `J`.

The flux of a vector field `a` through a surface is the integral of `a ⬝ (X_θ ⨯ X_ζ)` over the
angles. Its derivative with respect to the label is the integral of `J ∇ ⬝ a`, that is

`⟨∇ ⬝ a⟩ = (1 / V') d/dΦ (V' ⟨a ⬝ ∇Φ⟩)`, `V' = ∫ J dθ dζ`.

If the surfaces move then `X` depends on time also, and the grid velocity `u = ∂_t X` is the
velocity of a point with fixed label and angles. The conservation law `∂_t n + ∇ ⬝ Γ = S` gives

`∂_t (V' ⟨n⟩) + ∂_Φ (V' ⟨(Γ - n u) ⬝ ∇Φ⟩) = V' ⟨S⟩`.

## ii. Key results

- `Plasma.tangentVector` : The derivative of the position in a direction of the labels.
- `Plasma.surfaceNormal_eq` : The relation `X_θ ⨯ X_ζ = J ∇Φ`.
- `Plasma.sum_fderiv_flux` : The divergence in general coordinates.
- `Plasma.hasDerivAt_surfaceFlux` : The derivative of the flux through a surface.
- `Plasma.surfaceAverage_div` : The surface average of a divergence.
- `Plasma.movingSurface_balance` : The conservation law for moving surfaces.

## iii. Table of contents

- A. Tangent vectors
- B. The divergence in general coordinates
- C. Moving coordinates
- D. Integrals over the angles
- E. The surface average of a divergence
- F. Moving surfaces

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
* S. Jardin, Computational Methods in Plasma Physics. [ref: jardin_2010]
-/

@[expose] public section

namespace Plasma

open Space MeasureTheory InnerProductSpace Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-!

## A. Tangent vectors

-/

/-- The derivative of the position `X`, a function of the labels `z`, in the direction `u`. -/
noncomputable def tangentVector (X : V → Space) (z u : V) : EuclideanSpace ℝ (Fin 3) :=
  Space.basis.repr (fderiv ℝ X z u)

/-- The triple product of the tangent vectors in three directions. -/
noncomputable def coordinateJacobian (X : V → Space) (z u v w : V) : ℝ :=
  ⟪tangentVector X z u, tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ

variable {X : V → Space}

/-- The tangent vectors have continuous derivatives. -/
lemma contDiff_tangentVector (hX : ContDiff ℝ 2 X) (u : V) :
    ContDiff ℝ 1 fun z => tangentVector X z u :=
  Space.basis.repr.toContinuousLinearEquiv.contDiff.comp
    ((hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

/-- The second derivatives of the position are symmetric. -/
private lemma fderiv_tangentVector_comm (hX : ContDiff ℝ 2 X) (z u v : V) :
    fderiv ℝ (fun z => tangentVector X z u) z v = fderiv ℝ (fun z => tangentVector X z v) z u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) z :=
    ((hX.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  have key (u v : V) : fderiv ℝ (fun z => tangentVector X z u) z v =
      Space.basis.repr (fderiv ℝ (fderiv ℝ X) z v u) := by
    have h1 : HasFDerivAt (fun z => fderiv ℝ X z u) _ z := hd.hasFDerivAt.clm_apply
      (hasFDerivAt_const u z)
    have h2 := (Space.basis.repr.toContinuousLinearEquiv : Space ≃L[ℝ] _).hasFDerivAt.comp z h1
    refine (congrArg (fun L => L v) h2.fderiv).trans ?_
    simp
  rw [key, key, (hX.contDiffAt.isSymmSndFDerivAt (by simp)).eq]

/-- The derivative of a function of position along a direction of the labels. -/
lemma fderiv_comp_position {φ : Space → ℝ} {z : V} (hX : DifferentiableAt ℝ X z)
    (hφ : DifferentiableAt ℝ φ (X z)) (u : V) :
    fderiv ℝ (fun z => φ (X z)) z u = ⟪∇ φ (X z), tangentVector X z u⟫_ℝ := by
  rw [tangentVector, grad_inner_repr_eq]
  exact congrArg (fun L => L u) (hφ.hasFDerivAt.comp z hX.hasFDerivAt).fderiv

/-- The derivative of a component of a vector field. -/
private lemma fderiv_component {p : V → EuclideanSpace ℝ (Fin 3)} {z : V}
    (hp : DifferentiableAt ℝ p z) (u : V) (i : Fin 3) :
    HasFDerivAt (fun z => p z i) (fderiv ℝ (fun z => p z i) z) z ∧
      fderiv ℝ (fun z => p z i) z u = fderiv ℝ p z u i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hp.hasFDerivAt
  refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
  exact congrArg (fun L => L u) h.fderiv

/-- The product rule for a triple product. -/
private lemma fderiv_triple {p q r : V → EuclideanSpace ℝ (Fin 3)} {z : V}
    (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z) (hr : DifferentiableAt ℝ r z)
    (u : V) : fderiv ℝ (fun z => ⟪p z, q z ⨯ₑ₃ r z⟫_ℝ) z u = ⟪fderiv ℝ p z u, q z ⨯ₑ₃ r z⟫_ℝ +
      ⟪p z, fderiv ℝ q z u ⨯ₑ₃ r z⟫_ℝ + ⟪p z, q z ⨯ₑ₃ fderiv ℝ r z u⟫_ℝ := by
  have hp' := fderiv_component hp u
  have hq' := fderiv_component hq u
  have hr' := fderiv_component hr u
  have h := (((hp' 0).1.fun_mul (((hq' 1).1.fun_mul (hr' 2).1).fun_sub
    ((hq' 2).1.fun_mul (hr' 1).1))).fun_add ((hp' 1).1.fun_mul
    (((hq' 2).1.fun_mul (hr' 0).1).fun_sub ((hq' 0).1.fun_mul (hr' 2).1)))).fun_add
    ((hp' 2).1.fun_mul (((hq' 0).1.fun_mul (hr' 1).1).fun_sub ((hq' 1).1.fun_mul (hr' 0).1)))
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, (hp' _).2,
    (hq' _).2, (hr' _).2]
  ring

/-!

## B. The divergence in general coordinates

-/

/-- The derivatives of the tangent vectors cancel in the sum of the derivatives of the three
components of a flux. -/
private lemma sum_fderiv_triple (hX : ContDiff ℝ 2 X) {b : V → EuclideanSpace ℝ (Fin 3)} {z : V}
    (hb : DifferentiableAt ℝ b z) (u v w : V) :
    fderiv ℝ (fun z => ⟪b z, tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ) z u +
      fderiv ℝ (fun z => ⟪b z, tangentVector X z w ⨯ₑ₃ tangentVector X z u⟫_ℝ) z v +
      fderiv ℝ (fun z => ⟪b z, tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ) z w =
    ⟪fderiv ℝ b z u, tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ +
      ⟪fderiv ℝ b z v, tangentVector X z w ⨯ₑ₃ tangentVector X z u⟫_ℝ +
      ⟪fderiv ℝ b z w, tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ := by
  have hT (u : V) : DifferentiableAt ℝ (fun z => tangentVector X z u) z :=
    (contDiff_tangentVector hX u).differentiable one_ne_zero z
  rw [fderiv_triple hb (hT v) (hT w), fderiv_triple hb (hT w) (hT u),
    fderiv_triple hb (hT u) (hT v), fderiv_tangentVector_comm hX z u v,
    fderiv_tangentVector_comm hX z w u, fderiv_tangentVector_comm hX z w v]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The divergence of a vector field `a` in general coordinates, multiplied by the Jacobian, is the
sum of the derivatives of the fluxes `a ⬝ (X_v ⨯ X_w)` through the coordinate surfaces. -/
lemma sum_fderiv_flux (hX : ContDiff ℝ 2 X) {a : Space → EuclideanSpace ℝ (Fin 3)} {z : V}
    (ha : DifferentiableAt ℝ a (X z)) (u v w : V) :
    fderiv ℝ (fun z => ⟪a (X z), tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ) z u +
      fderiv ℝ (fun z => ⟪a (X z), tangentVector X z w ⨯ₑ₃ tangentVector X z u⟫_ℝ) z v +
      fderiv ℝ (fun z => ⟪a (X z), tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ) z w =
    (∇ ⬝ a) (X z) * coordinateJacobian X z u v w := by
  have hXd : DifferentiableAt ℝ X z := hX.differentiable two_ne_zero z
  have hb : DifferentiableAt ℝ (fun z => a (X z)) z := ha.comp z hXd
  rw [sum_fderiv_triple hX hb]
  have hc (u : V) (i : Fin 3) : fderiv ℝ (fun z => a (X z)) z u i =
      ⟪∇ (fun x => a x i) (X z), tangentVector X z u⟫_ℝ := by
    rw [← (fderiv_component hb u i).2]
    exact fderiv_comp_position hXd (fderiv_component (V := Space) ha 0 i).1.differentiableAt u
  simp only [coordinateJacobian, inner_eq_three, cross_apply_zero, cross_apply_one,
    cross_apply_two, hc, grad_apply, Space.div, Fin.sum_univ_three]
  ring

/-!

## C. Moving coordinates

-/

/-- The rate of change of the Jacobian is the sum of the derivatives of the fluxes of the grid
velocity, the tangent vector in the direction `e` of the time. -/
lemma fderiv_coordinateJacobian (hX : ContDiff ℝ 2 X) (z e u v w : V) :
    fderiv ℝ (fun z => coordinateJacobian X z u v w) z e =
      fderiv ℝ (fun z => ⟪tangentVector X z e, tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ) z u +
      fderiv ℝ (fun z => ⟪tangentVector X z e, tangentVector X z w ⨯ₑ₃ tangentVector X z u⟫_ℝ) z v +
      fderiv ℝ (fun z => ⟪tangentVector X z e, tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ) z
        w := by
  have hT (u : V) : DifferentiableAt ℝ (fun z => tangentVector X z u) z :=
    (contDiff_tangentVector hX u).differentiable one_ne_zero z
  rw [sum_fderiv_triple hX (hT e)]
  unfold coordinateJacobian
  rw [fderiv_triple (hT u) (hT v) (hT w), fderiv_tangentVector_comm hX z e u,
    fderiv_tangentVector_comm hX z e v, fderiv_tangentVector_comm hX z e w]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The derivative of a function of the time `τ(z)` and the position `X(z)` with respect to the
labels is the sum of the contributions of the time derivative and of the gradient. -/
private lemma fderiv_comp_time_position {τ : V →L[ℝ] ℝ} {z : V} (hX : DifferentiableAt ℝ X z)
    {φ : ℝ × Space → ℝ} (hφ : Differentiable ℝ φ) (y : V) :
    fderiv ℝ (fun z => φ (τ z, X z)) z y = τ y * deriv (fun t => φ (t, X z)) (τ z) +
      ⟪∇ (fun x => φ (τ z, x)) (X z), tangentVector X z y⟫_ℝ := by
  have h1 := (hφ (τ z, X z)).hasFDerivAt.comp z (τ.hasFDerivAt.prodMk hX.hasFDerivAt)
  have h2 : HasDerivAt (fun t => φ (t, X z)) (fderiv ℝ φ (τ z, X z) (1, 0)) (τ z) :=
    (hφ (τ z, X z)).hasFDerivAt.comp_hasDerivAt (τ z)
      ((hasDerivAt_id' (τ z)).prodMk (hasDerivAt_const _ _))
  have h3 : HasFDerivAt (fun x => φ (τ z, x)) _ (X z) :=
    (hφ (τ z, X z)).hasFDerivAt.comp (X z)
      ((hasFDerivAt_const (τ z) (X z)).prodMk (hasFDerivAt_id (X z)))
  rw [tangentVector, grad_inner_repr_eq, h3.fderiv, h2.deriv]
  refine (congrArg (fun L => L y) h1.fderiv).trans ?_
  have h4 : ((τ y, fderiv ℝ X z y) : ℝ × Space) = τ y • (1, 0) + (0, fderiv ℝ X z y) := by
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  rw [h4, map_add, map_smul, smul_eq_mul]
  simp

/-- A conservation law in moving coordinates. Here `n` is the density and `Γ` the flux at the time
`τ(z)`, where `τ` is a linear function of the labels with `τ(e) = 1` that does not depend on the
other labels. The derivative at fixed labels of `n J` and the derivatives of the fluxes of
`Γ - n ∂_t X` add up to `(∂_t n + ∇ ⬝ Γ) J`. -/
lemma conservation_movingCoordinates (hX : ContDiff ℝ 2 X) {τ : V →L[ℝ] ℝ} {e u v w : V}
    (he : τ e = 1) (hu : τ u = 0) (hv : τ v = 0) (hw : τ w = 0) {n : ℝ × Space → ℝ}
    {Γ : ℝ × Space → EuclideanSpace ℝ (Fin 3)} (hn : Differentiable ℝ n) (hΓ : Differentiable ℝ Γ)
    (z : V) :
    fderiv ℝ (fun z => n (τ z, X z) * coordinateJacobian X z u v w) z e +
      (fderiv ℝ (fun z => ⟪Γ (τ z, X z) - n (τ z, X z) • tangentVector X z e,
        tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ) z u +
      fderiv ℝ (fun z => ⟪Γ (τ z, X z) - n (τ z, X z) • tangentVector X z e,
        tangentVector X z w ⨯ₑ₃ tangentVector X z u⟫_ℝ) z v +
      fderiv ℝ (fun z => ⟪Γ (τ z, X z) - n (τ z, X z) • tangentVector X z e,
        tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ) z w) =
    (deriv (fun t => n (t, X z)) (τ z) + (∇ ⬝ fun x => Γ (τ z, x)) (X z)) *
      coordinateJacobian X z u v w := by
  have hXd : DifferentiableAt ℝ X z := hX.differentiable two_ne_zero z
  have hT (u : V) : DifferentiableAt ℝ (fun z => tangentVector X z u) z :=
    (contDiff_tangentVector hX u).differentiable one_ne_zero z
  have hpos : HasFDerivAt (fun z => (τ z, X z)) (τ.prod (fderiv ℝ X z)) z :=
    τ.hasFDerivAt.prodMk hXd.hasFDerivAt
  have hN : DifferentiableAt ℝ (fun z => n (τ z, X z)) z :=
    (hn (τ z, X z)).comp z hpos.differentiableAt
  have hG : DifferentiableAt ℝ (fun z => Γ (τ z, X z)) z :=
    (hΓ (τ z, X z)).comp z hpos.differentiableAt
  have hJ : DifferentiableAt ℝ (fun z => coordinateJacobian X z u v w) z := by
    unfold coordinateJacobian
    have hp := fun i => (fderiv_component (hT u) 0 i).1.differentiableAt
    have hq := fun i => (fderiv_component (hT v) 0 i).1.differentiableAt
    have hr := fun i => (fderiv_component (hT w) 0 i).1.differentiableAt
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    fun_prop
  have hcG (y : V) (i : Fin 3) : fderiv ℝ (fun z => Γ (τ z, X z)) z y i =
      τ y * deriv (fun t => Γ (t, X z) i) (τ z) +
        ⟪∇ (fun x => Γ (τ z, x) i) (X z), tangentVector X z y⟫_ℝ := by
    rw [← (fderiv_component hG y i).2]
    exact fderiv_comp_time_position hXd (φ := fun p => Γ p i)
      (fun p => (fderiv_component (V := ℝ × Space) (hΓ p) 0 i).1.differentiableAt) y
  rw [sum_fderiv_triple hX (hG.fun_sub (hN.fun_smul (hT e)))]
  have hsub (y : V) : fderiv ℝ (fun z => Γ (τ z, X z) - n (τ z, X z) • tangentVector X z e) z y =
      fderiv ℝ (fun z => Γ (τ z, X z)) z y - (n (τ z, X z) •
        fderiv ℝ (fun z => tangentVector X z y) z e +
          fderiv ℝ (fun z => n (τ z, X z)) z y • tangentVector X z e) := by
    rw [fderiv_tangentVector_comm hX z y e,
      (hG.hasFDerivAt.fun_sub (hN.hasFDerivAt.fun_smul (hT e).hasFDerivAt)).fderiv]
    simp
  have hprod : fderiv ℝ (fun z => n (τ z, X z) * coordinateJacobian X z u v w) z e =
      n (τ z, X z) * fderiv ℝ (fun z => coordinateJacobian X z u v w) z e +
        coordinateJacobian X z u v w * fderiv ℝ (fun z => n (τ z, X z)) z e := by
    rw [(hN.hasFDerivAt.fun_mul hJ.hasFDerivAt).fderiv]
    simp
  have hJe : fderiv ℝ (fun z => coordinateJacobian X z u v w) z e =
      ⟪fderiv ℝ (fun z => tangentVector X z u) z e,
        tangentVector X z v ⨯ₑ₃ tangentVector X z w⟫_ℝ +
      ⟪tangentVector X z u, fderiv ℝ (fun z => tangentVector X z v) z e ⨯ₑ₃
        tangentVector X z w⟫_ℝ +
      ⟪tangentVector X z u, tangentVector X z v ⨯ₑ₃
        fderiv ℝ (fun z => tangentVector X z w) z e⟫_ℝ :=
    fderiv_triple (hT u) (hT v) (hT w) e
  rw [hprod, hJe]
  simp only [hsub, fderiv_comp_time_position hXd hn, he, hu, hv, hw, zero_mul, zero_add, one_mul]
  simp only [coordinateJacobian, inner_eq_three, cross_apply_zero, cross_apply_one,
    cross_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcG, hu, hv, hw,
    zero_mul, zero_add, grad_apply, Space.div, Fin.sum_univ_three]
  ring

/-!

## D. Integrals over the angles

-/

/-- The integral over the angles is an integral over a square. -/
private lemma angleIntegral_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    angleIntegral (fun θ ζ => f (θ, ζ)) =
      ∫ p in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi), f p := by
  have h0 : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), angleIntegral]
  simp only [intervalIntegral.integral_of_le h0, integral_Icc_eq_integral_Ioc]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of an integral over the angles with respect to a parameter. -/
private lemma hasDerivAt_angleIntegral {P : W × ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ 1 P) (p w : W) :
    HasDerivAt (fun s : ℝ => angleIntegral fun θ ζ => P (p + s • w, θ, ζ))
      (angleIntegral fun θ ζ => fderiv ℝ P (p, θ, ζ) (w, 0, 0)) 0 := by
  set K := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc1 : Continuous fun v : ℝ × ℝ => fderiv ℝ P (p, v) :=
    (hP.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have hc2 : Continuous fun v : ℝ × ℝ =>
      (fderiv ℝ P (p, v)).comp (ContinuousLinearMap.inl ℝ W (ℝ × ℝ)) :=
    hc1.clm_comp continuous_const
  have h1 := hasFDerivAt_setIntegral_of_contDiff (μ := volume) hP hK (p + (0 : ℝ) • w)
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul, add_zero, ContinuousLinearMap.integral_apply
    (hc2.continuousOn.integrableOn_compact hK)] at h2
  have e1 : (fun s : ℝ => angleIntegral fun θ ζ => P (p + s • w, θ, ζ)) =
      fun s => ∫ v in K, P (p + s • w, v) := by
    funext s
    exact angleIntegral_eq (f := fun v => P (p + s • w, v)) (hP.continuous.comp (by fun_prop))
  rw [e1, angleIntegral_eq (f := fun v => fderiv ℝ P (p, v) (w, 0, 0))
    (hc1.clm_apply continuous_const)]
  exact h2

/-- The derivative of a shifted function. -/
private lemma hasDerivAt_of_shift {f g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' 0)
    (hfg : ∀ r, f r = g (r - s)) : HasDerivAt f g' s := by
  rw [← sub_self s] at hg
  exact (hg.comp_sub_const s s).congr_of_eventuallyEq (.of_forall hfg)

/-- The integral over the angles of the derivative of a periodic function with respect to `ζ`
vanishes. -/
private lemma angleIntegral_fderiv_toroidal {Q : W × ℝ × ℝ → ℝ} (hQ : ContDiff ℝ 1 Q)
    (hper : ∀ p θ ζ, Q (p, θ, ζ + 2 * Real.pi) = Q (p, θ, ζ)) (p : W) :
    angleIntegral (fun θ ζ => fderiv ℝ Q (p, θ, ζ) (0, 0, 1)) = 0 := by
  have hin (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, fderiv ℝ Q (p, θ, ζ) (0, 0, 1) = 0 := by
    have hd (ζ : ℝ) : HasDerivAt (fun ζ => Q (p, θ, ζ)) (fderiv ℝ Q (p, θ, ζ) (0, 0, 1)) ζ :=
      ((hQ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt ζ
        ((hasDerivAt_const ζ p).prodMk ((hasDerivAt_const ζ θ).prodMk (hasDerivAt_id' ζ)))
    have hc : Continuous fun ζ : ℝ => fderiv ℝ Q (p, θ, ζ) (0, 0, 1) :=
      ((hQ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ => hd ζ)
      (hc.intervalIntegrable _ _), sub_eq_zero]
    simpa using hper p θ 0
  simp only [angleIntegral, hin, intervalIntegral.integral_zero]

/-- The integral over the angles does not depend on their order. -/
private lemma angleIntegral_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    angleIntegral (fun θ ζ => f (θ, ζ)) = angleIntegral fun ζ θ => f (θ, ζ) := by
  rw [angleIntegral, angleIntegral, intervalIntegral_intervalIntegral_swap]
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The integral over the angles of the derivative of a periodic function with respect to `θ`
vanishes. -/
private lemma angleIntegral_fderiv_poloidal {Q : W × ℝ × ℝ → ℝ} (hQ : ContDiff ℝ 1 Q)
    (hper : ∀ p θ ζ, Q (p, θ + 2 * Real.pi, ζ) = Q (p, θ, ζ)) (p : W) :
    angleIntegral (fun θ ζ => fderiv ℝ Q (p, θ, ζ) (0, 1, 0)) = 0 := by
  have hc : Continuous fun v : ℝ × ℝ => fderiv ℝ Q (p, v) (0, 1, 0) :=
    ((hQ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [angleIntegral_swap (f := fun v => fderiv ℝ Q (p, v) (0, 1, 0)) hc]
  have hin (ζ : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ Q (p, θ, ζ) (0, 1, 0) = 0 := by
    have hd (θ : ℝ) : HasDerivAt (fun θ => Q (p, θ, ζ)) (fderiv ℝ Q (p, θ, ζ) (0, 1, 0)) θ :=
      ((hQ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ p).prodMk ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ ζ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((hc.comp (by fun_prop : Continuous fun θ : ℝ => (θ, ζ))).intervalIntegrable _ _),
      sub_eq_zero]
    simpa using hper p 0 ζ
  simp only [angleIntegral, hin, intervalIntegral.integral_zero]

/-- The integral over the angles of a sum. -/
private lemma angleIntegral_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angleIntegral (fun θ ζ => f (θ, ζ) + g (θ, ζ)) =
      angleIntegral (fun θ ζ => f (θ, ζ)) + angleIntegral fun θ ζ => g (θ, ζ) := by
  have hK := isCompact_Icc.prod isCompact_Icc (s := Set.Icc (0 : ℝ) (2 * Real.pi))
    (t := Set.Icc (0 : ℝ) (2 * Real.pi))
  rw [angleIntegral_eq hf, angleIntegral_eq hg, angleIntegral_eq (f := fun p => f p + g p)
    (hf.add hg), integral_add (hf.continuousOn.integrableOn_compact hK)
      (hg.continuousOn.integrableOn_compact hK)]

/-!

## E. The surface average of a divergence

-/

/-- The vector `X_θ ⨯ X_ζ`, normal to the surface, with the element of area as its length. -/
noncomputable def surfaceNormal (X : W × ℝ × ℝ → Space) (z : W × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  tangentVector X z (0, 1, 0) ⨯ₑ₃ tangentVector X z (0, 0, 1)

/-- The Jacobian `X_w ⬝ (X_θ ⨯ X_ζ)` for the direction `w` of the labels of the surfaces. -/
noncomputable def surfaceJacobian (X : W × ℝ × ℝ → Space) (w : W) (z : W × ℝ × ℝ) : ℝ :=
  coordinateJacobian X z (w, 0, 0) (0, 1, 0) (0, 0, 1)

/-- The position is a periodic function of the two angles. -/
structure IsPeriodicPosition (X : W × ℝ × ℝ → Space) : Prop where
  /-- The position has the period `2 π` in the poloidal angle. -/
  poloidal : ∀ p θ ζ, X (p, θ + 2 * Real.pi, ζ) = X (p, θ, ζ)
  /-- The position has the period `2 π` in the toroidal angle. -/
  toroidal : ∀ p θ ζ, X (p, θ, ζ + 2 * Real.pi) = X (p, θ, ζ)

variable {X : W × ℝ × ℝ → Space}

/-- The tangent vectors are periodic functions of the two angles. -/
private lemma IsPeriodicPosition.tangentVector_eq (h : IsPeriodicPosition X) (p : W) (θ ζ : ℝ)
    (u : W × ℝ × ℝ) :
    tangentVector X (p, θ + 2 * Real.pi, ζ) u = tangentVector X (p, θ, ζ) u ∧
      tangentVector X (p, θ, ζ + 2 * Real.pi) u = tangentVector X (p, θ, ζ) u := by
  have h1 : (fun z => X (z + (0, 2 * Real.pi, 0))) = X := by
    funext ⟨p, θ, ζ⟩
    simpa using h.poloidal p θ ζ
  have h2 : (fun z => X (z + (0, 0, 2 * Real.pi))) = X := by
    funext ⟨p, θ, ζ⟩
    simpa using h.toroidal p θ ζ
  constructor
  · have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := X) (x := (p, θ, ζ)) (0, 2 * Real.pi, 0)
    rw [h1] at h3
    rw [tangentVector, tangentVector, h3]
    simp
  · have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := X) (x := (p, θ, ζ)) (0, 0, 2 * Real.pi)
    rw [h2] at h3
    rw [tangentVector, tangentVector, h3]
    simp

/-- The normal vector is the gradient of the label multiplied by the Jacobian. -/
lemma surfaceNormal_eq {X : ℝ × ℝ × ℝ → Space} {Φ : Space → ℝ} {z : ℝ × ℝ × ℝ}
    (hX : Differentiable ℝ X) (hΦ : DifferentiableAt ℝ Φ (X z)) (hlabel : ∀ z, Φ (X z) = z.1) :
    surfaceNormal X z = surfaceJacobian X 1 z • ∇ Φ (X z) := by
  have h (u : ℝ × ℝ × ℝ) : ⟪∇ Φ (X z), tangentVector X z u⟫_ℝ = u.1 := by
    rw [← fderiv_comp_position (hX z) hΦ, funext hlabel]
    exact congrArg (fun L => L u) (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  have h3 := h (0, 0, 1)
  simp only [inner_eq_three] at h1 h2 h3
  simp only [surfaceNormal, surfaceJacobian, coordinateJacobian]
  generalize tangentVector X z (1, 0, 0) = a at *
  generalize tangentVector X z (0, 1, 0) = b at *
  generalize tangentVector X z (0, 0, 1) = c at *
  generalize ∇ Φ (X z) = g at *
  refine ext_three ?_ ?_ ?_ <;>
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply,
      smul_eq_mul]
  · linear_combination (c 1 * b 2 - b 1 * c 2) * h1 + (a 1 * c 2 - a 2 * c 1) * h2 +
      (a 2 * b 1 - a 1 * b 2) * h3
  · linear_combination (b 0 * c 2 - b 2 * c 0) * h1 + (a 2 * c 0 - a 0 * c 2) * h2 +
      (a 0 * b 2 - a 2 * b 0) * h3
  · linear_combination (b 1 * c 0 - b 0 * c 1) * h1 + (a 0 * c 1 - a 1 * c 0) * h2 +
      (a 1 * b 0 - a 0 * b 1) * h3

/-- The measure `J dθ dζ` of the surface average is `dS / |∇Φ|`, where `dS = |X_θ ⨯ X_ζ| dθ dζ` is
the element of area. -/
lemma abs_surfaceJacobian_eq {X : ℝ × ℝ × ℝ → Space} {Φ : Space → ℝ} {z : ℝ × ℝ × ℝ}
    (hX : Differentiable ℝ X) (hΦ : DifferentiableAt ℝ Φ (X z)) (hlabel : ∀ z, Φ (X z) = z.1) :
    |surfaceJacobian X 1 z| = ‖surfaceNormal X z‖ / ‖∇ Φ (X z)‖ := by
  have hne : ∇ Φ (X z) ≠ 0 := fun h0 => by
    have h := fderiv_comp_position (hX z) hΦ (1, 0, 0)
    rw [h0, inner_zero_left, funext hlabel] at h
    have h1 := congrArg (fun L => L (1, 0, 0)) (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv
    exact one_ne_zero (h1.symm.trans h)
  rw [surfaceNormal_eq hX hΦ hlabel, norm_smul, Real.norm_eq_abs,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne)]

/-- The flux component `⟪b, X_u ⨯ X_v⟫` has continuous derivatives. -/
private lemma contDiff_triple {X : V → Space} (hX : ContDiff ℝ 2 X)
    {b : V → EuclideanSpace ℝ (Fin 3)} (hb : ContDiff ℝ 1 b) (u v : V) :
    ContDiff ℝ 1 fun z => ⟪b z, tangentVector X z u ⨯ₑ₃ tangentVector X z v⟫_ℝ := by
  have hc {p : V → EuclideanSpace ℝ (Fin 3)} (hp : ContDiff ℝ 1 p) (i : Fin 3) :
      ContDiff ℝ 1 fun z => p z i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hp
  have h1 := hc hb
  have h2 := hc (contDiff_tangentVector hX u)
  have h3 := hc (contDiff_tangentVector hX v)
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  fun_prop

/-- The derivative with respect to the label of the flux of a vector field through a surface is the
integral of the divergence over the angles with the Jacobian as a weight. -/
lemma hasDerivAt_surfaceFlux {X : ℝ × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X)
    (hper : IsPeriodicPosition X) {a : Space → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ 1 a)
    (s : ℝ) :
    HasDerivAt (fun s => angleIntegral fun θ ζ => ⟪a (X (s, θ, ζ)), surfaceNormal X (s, θ, ζ)⟫_ℝ)
      (angleIntegral fun θ ζ => (∇ ⬝ a) (X (s, θ, ζ)) * surfaceJacobian X 1 (s, θ, ζ)) s := by
  have hb : ContDiff ℝ 1 fun z => a (X z) := ha.comp (hX.of_le one_le_two)
  have hP := contDiff_triple hX hb (0, 1, 0) (0, 0, 1)
  have hQ := contDiff_triple hX hb (0, 0, 1) (1, 0, 0)
  have hR := contDiff_triple hX hb (1, 0, 0) (0, 1, 0)
  have hcont {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (u : ℝ × ℝ × ℝ) :
      Continuous fun v : ℝ × ℝ => fderiv ℝ F (s, v) u :=
    ((hF.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have h1 := hasDerivAt_angleIntegral hP s 1
  have h2 : HasDerivAt (fun s => angleIntegral fun θ ζ =>
      ⟪a (X (s, θ, ζ)), surfaceNormal X (s, θ, ζ)⟫_ℝ)
      (angleIntegral fun θ ζ => fderiv ℝ (fun z => ⟪a (X z), tangentVector X z (0, 1, 0) ⨯ₑ₃
        tangentVector X z (0, 0, 1)⟫_ℝ) (s, θ, ζ) (1, 0, 0)) s := by
    refine hasDerivAt_of_shift h1 fun r => ?_
    simp [surfaceNormal]
  refine h2.congr_deriv ?_
  have e (θ ζ : ℝ) := sum_fderiv_flux hX (z := (s, θ, ζ))
    (ha.differentiable one_ne_zero _) (1, 0, 0) (0, 1, 0) (0, 0, 1)
  simp only [surfaceJacobian, ← e]
  rw [angleIntegral_add (f := fun v => fderiv ℝ _ (s, v) _ + fderiv ℝ _ (s, v) _)
      (g := fun v => fderiv ℝ _ (s, v) _) ((hcont hP _).add (hcont hQ _)) (hcont hR _),
    angleIntegral_add (f := fun v => fderiv ℝ _ (s, v) _) (g := fun v => fderiv ℝ _ (s, v) _)
      (hcont hP _) (hcont hQ _),
    angleIntegral_fderiv_poloidal hQ (fun p θ ζ => by
      simp only [hper.poloidal, (hper.tangentVector_eq p θ ζ _).1]),
    angleIntegral_fderiv_toroidal hR (fun p θ ζ => by
      simp only [hper.toroidal, (hper.tangentVector_eq p θ ζ _).2]), add_zero, add_zero]

/-- The surface average of a divergence is `(1 / V') d/dΦ (V' ⟨a ⬝ ∇Φ⟩)`. -/
lemma surfaceAverage_div {X : ℝ × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X)
    (hper : IsPeriodicPosition X) {a : Space → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ 1 a)
    {Φ : Space → ℝ} (hΦ : ∀ z, DifferentiableAt ℝ Φ (X z)) (hlabel : ∀ z, Φ (X z) = z.1)
    (hV : ∀ s, (angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ)) ≠ 0) (s : ℝ) :
    surfaceAverage (fun θ ζ => surfaceJacobian X 1 (s, θ, ζ)) (fun θ ζ => (∇ ⬝ a) (X (s, θ, ζ))) =
      (angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ))⁻¹ *
        deriv (fun s => (angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ)) *
          surfaceAverage (fun θ ζ => surfaceJacobian X 1 (s, θ, ζ))
            fun θ ζ => ⟪a (X (s, θ, ζ)), ∇ Φ (X (s, θ, ζ))⟫_ℝ) s := by
  have e : (fun s => (angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ)) *
      surfaceAverage (fun θ ζ => surfaceJacobian X 1 (s, θ, ζ))
        fun θ ζ => ⟪a (X (s, θ, ζ)), ∇ Φ (X (s, θ, ζ))⟫_ℝ) = fun s =>
      angleIntegral fun θ ζ => ⟪a (X (s, θ, ζ)), surfaceNormal X (s, θ, ζ)⟫_ℝ := by
    funext s
    rw [surfaceAverage, mul_div_cancel₀ _ (hV s)]
    simp only [surfaceNormal_eq (hX.differentiable two_ne_zero) (hΦ _) hlabel, inner_smul_right,
      mul_comm]
  rw [e, (hasDerivAt_surfaceFlux hX hper ha s).deriv, surfaceAverage, div_eq_inv_mul]

/-!

## F. Moving surfaces

-/

/-- The conservation law for moving surfaces. The position is a function of the time, the label and
the angles, `n` is the density, `Γ` the flux and `S = ∂_t n + ∇ ⬝ Γ` the source. The derivative
with respect to time of the content `∫ n J` per unit of the label and the derivative with respect to
the label of the flux `∫ (Γ - n ∂_t X) ⬝ (X_θ ⨯ X_ζ)` relative to the moving surface add up to
`∫ S J`. -/
lemma movingSurface_balance {X : (ℝ × ℝ) × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X)
    (hper : IsPeriodicPosition X) {n S : ℝ × Space → ℝ} {Γ : ℝ × Space → EuclideanSpace ℝ (Fin 3)}
    (hn : ContDiff ℝ 1 n) (hΓ : ContDiff ℝ 1 Γ)
    (hbal : ∀ t x, deriv (fun t => n (t, x)) t + (∇ ⬝ fun x => Γ (t, x)) x = S (t, x)) (t s : ℝ) :
    ∃ M' F' : ℝ,
      HasDerivAt (fun t => angleIntegral fun θ ζ => n (t, X ((t, s), θ, ζ)) *
        surfaceJacobian X (0, 1) ((t, s), θ, ζ)) M' t ∧
      HasDerivAt (fun s => angleIntegral fun θ ζ => ⟪Γ (t, X ((t, s), θ, ζ)) -
        n (t, X ((t, s), θ, ζ)) • tangentVector X ((t, s), θ, ζ) ((1, 0), 0, 0),
          surfaceNormal X ((t, s), θ, ζ)⟫_ℝ) F' s ∧
      M' + F' = angleIntegral fun θ ζ => S (t, X ((t, s), θ, ζ)) *
        surfaceJacobian X (0, 1) ((t, s), θ, ζ) := by
  set τ : (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) with hτ
  have hpos : ContDiff ℝ 1 fun z => (τ z, X z) := τ.contDiff.prodMk (hX.of_le one_le_two)
  have hN : ContDiff ℝ 1 fun z => n (τ z, X z) := hn.comp hpos
  have hb : ContDiff ℝ 1 fun z => Γ (τ z, X z) - n (τ z, X z) •
      tangentVector X z ((1, 0), 0, 0) :=
    (hΓ.comp hpos).sub (hN.smul (contDiff_tangentVector hX _))
  have hM : ContDiff ℝ 1 fun z => n (τ z, X z) *
      coordinateJacobian X z ((0, 1), 0, 0) (0, 1, 0) (0, 0, 1) :=
    hN.mul (contDiff_triple hX (contDiff_tangentVector hX _) _ _)
  have hP := contDiff_triple hX hb (0, 1, 0) (0, 0, 1)
  have hQ := contDiff_triple hX hb (0, 0, 1) ((0, 1), 0, 0)
  have hR := contDiff_triple hX hb ((0, 1), 0, 0) (0, 1, 0)
  have hcont {F : (ℝ × ℝ) × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (u : (ℝ × ℝ) × ℝ × ℝ) :
      Continuous fun v : ℝ × ℝ => fderiv ℝ F ((t, s), v) u :=
    ((hF.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  refine ⟨angleIntegral fun θ ζ => fderiv ℝ (fun z => n (τ z, X z) *
      coordinateJacobian X z ((0, 1), 0, 0) (0, 1, 0) (0, 0, 1)) ((t, s), θ, ζ) ((1, 0), 0, 0),
    angleIntegral fun θ ζ => fderiv ℝ (fun z => ⟪Γ (τ z, X z) - n (τ z, X z) •
      tangentVector X z ((1, 0), 0, 0), tangentVector X z (0, 1, 0) ⨯ₑ₃
        tangentVector X z (0, 0, 1)⟫_ℝ) ((t, s), θ, ζ) ((0, 1), 0, 0), ?_, ?_, ?_⟩
  · have h1 := hasDerivAt_angleIntegral hM (t, s) (1, 0)
    refine hasDerivAt_of_shift h1 fun r => ?_
    simp [surfaceJacobian, hτ]
  · have h1 := hasDerivAt_angleIntegral hP (t, s) (0, 1)
    refine hasDerivAt_of_shift h1 fun r => ?_
    simp [surfaceNormal, hτ]
  · have e (θ ζ : ℝ) := conservation_movingCoordinates hX (τ := τ) (e := ((1, 0), 0, 0))
      (u := ((0, 1), 0, 0)) (v := (0, 1, 0)) (w := (0, 0, 1)) (by simp [hτ]) (by simp [hτ])
      (by simp [hτ]) (by simp [hτ]) (hn.differentiable one_ne_zero) (hΓ.differentiable one_ne_zero)
      ((t, s), θ, ζ)
    have eτ (θ ζ : ℝ) : τ ((t, s), θ, ζ) = t := rfl
    simp only [eτ, hbal] at e
    simp only [surfaceJacobian, ← e]
    rw [angleIntegral_add (f := fun v => fderiv ℝ _ ((t, s), v) _)
        (g := fun v => fderiv ℝ _ ((t, s), v) _ + fderiv ℝ _ ((t, s), v) _ +
          fderiv ℝ _ ((t, s), v) _) (hcont hM _)
        (((hcont hP _).add (hcont hQ _)).add (hcont hR _)),
      angleIntegral_add (f := fun v => fderiv ℝ _ ((t, s), v) _ + fderiv ℝ _ ((t, s), v) _)
        (g := fun v => fderiv ℝ _ ((t, s), v) _) ((hcont hP _).add (hcont hQ _)) (hcont hR _),
      angleIntegral_add (f := fun v => fderiv ℝ _ ((t, s), v) _)
        (g := fun v => fderiv ℝ _ ((t, s), v) _) (hcont hP _) (hcont hQ _),
      angleIntegral_fderiv_poloidal hQ (fun p θ ζ => by
        have eτ' : τ (p, θ + 2 * Real.pi, ζ) = τ (p, θ, ζ) := rfl
        simp only [eτ', hper.poloidal, (hper.tangentVector_eq p θ ζ _).1]),
      angleIntegral_fderiv_toroidal hR (fun p θ ζ => by
        have eτ' : τ (p, θ, ζ + 2 * Real.pi) = τ (p, θ, ζ) := rfl
        simp only [eτ', hper.toroidal, (hper.tangentVector_eq p θ ζ _).2]), add_zero, add_zero]

end Plasma
