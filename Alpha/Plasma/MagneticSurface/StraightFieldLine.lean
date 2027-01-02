/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Induction
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# Straight-field-line coordinates

Angles on a toroidal surface in which the field lines are straight.

## i. Overview

In a region of nested toroidal surfaces a point is described by the toroidal flux `Φ`, divided by
`2 π`, which labels the surface, and by a poloidal angle `θ` and a toroidal angle `ζ`. The inverse
Jacobian of these coordinates is `∇Φ ⬝ (∇θ ⨯ ∇ζ)`. The angles are straight-field-line coordinates if
the magnetic field has the form `B = ∇Φ ⨯ ∇θ + ι(Φ) ∇ζ ⨯ ∇Φ`. The function `ι` is the rotational
transform. The derivative along the field is then `B ⬝ ∇ = J⁻¹ (∂_ζ + ι ∂_θ)`.

On a field line `θ` increases by `ι` when `ζ` increases by one. The safety factor `q = 1 / ι` is the
ratio of the two rates.

The vector potential `Φ ∇θ + ψ ∇ζ` has this field as its curl if `dψ/dΦ = -ι`. With the toroidal
angle `ζ = φ` the poloidal field is `∇ψ ⨯ ∇φ`, in agreement with the sign of the poloidal flux
function of an axisymmetric equilibrium.

If the field also has the form `B = β ∇Φ + I ∇θ + G ∇ζ`, as in Boozer coordinates, then the Jacobian
is `(G + ι I) / B²`.

The curl of the vector potential is computed for angles that are smooth functions in all of space.
The angles of nested surfaces are multivalued and are not defined on the axis, so that this result
applies to a smooth extension from a part of the torus.

## ii. Key results

- `Plasma.inverseJacobian` : The inverse Jacobian.
- `Plasma.straightField` : The magnetic field in terms of the gradients of the coordinates.
- `Plasma.fderiv_comp_straightField` : The derivative along the field.
- `Plasma.curl_coordinatePotential` : The vector potential.
- `Plasma.boozerJacobian` : The Jacobian of Boozer coordinates.

## iii. Table of contents

- A. The magnetic field
- B. The vector potential
- C. The Jacobian of Boozer coordinates

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
* A. H. Boozer, Physics of magnetically confined plasmas. [ref: boozer_2004]
-/

@[expose] public section

namespace Plasma

open Space InnerProductSpace Matrix

/-!

## A. The magnetic field

-/

/-- The inverse Jacobian `∇Φ ⬝ (∇θ ⨯ ∇ζ)` in terms of the gradients of the coordinates. -/
noncomputable def inverseJacobian (gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪gΦ, gθ ⨯ₑ₃ gζ⟫_ℝ

/-- The magnetic field `∇Φ ⨯ ∇θ + ι ∇ζ ⨯ ∇Φ` in terms of the gradients of the coordinates. -/
noncomputable def straightField (ι : ℝ) (gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := gΦ ⨯ₑ₃ gθ + ι • (gζ ⨯ₑ₃ gΦ)

variable (ι : ℝ) (gΦ gθ gζ : EuclideanSpace ℝ (Fin 3))

/-- The field is tangent to the surfaces of constant `Φ`. -/
lemma inner_straightField_flux : ⟪straightField ι gΦ gθ gζ, gΦ⟫_ℝ = 0 := by
  rw [straightField, inner_add_left, real_inner_smul_left, inner_cross_left_self,
    inner_cross_right_self]
  ring

/-- The rate of change of the poloidal angle along the field. -/
lemma inner_straightField_poloidal :
    ⟪straightField ι gΦ gθ gζ, gθ⟫_ℝ = ι * inverseJacobian gΦ gθ gζ := by
  simp only [straightField, inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The rate of change of the toroidal angle along the field. -/
lemma inner_straightField_toroidal :
    ⟪straightField ι gΦ gθ gζ, gζ⟫_ℝ = inverseJacobian gΦ gθ gζ := by
  simp only [straightField, inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The ratio of the rates of change of the toroidal and the poloidal angle along the field is the
safety factor `1 / ι`. -/
lemma toroidal_div_poloidal (hJ : inverseJacobian gΦ gθ gζ ≠ 0) :
    ⟪straightField ι gΦ gθ gζ, gζ⟫_ℝ / ⟪straightField ι gΦ gθ gζ, gθ⟫_ℝ = 1 / ι := by
  rw [inner_straightField_poloidal, inner_straightField_toroidal]
  rcases eq_or_ne ι 0 with rfl | hι
  · simp
  · field_simp

/-- The derivative along the field of a function `F (Φ, θ, ζ)` of the coordinates is
`J⁻¹ (∂_ζ F + ι ∂_θ F)`. -/
lemma fderiv_comp_straightField {Φ θ ζ : Space → ℝ} {x : Space} (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (Φ x, θ x, ζ x)) :
    ⟪straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x), ∇ (fun x => F (Φ x, θ x, ζ x)) x⟫_ℝ =
      inverseJacobian (∇ Φ x) (∇ θ x) (∇ ζ x) * (fderiv ℝ F (Φ x, θ x, ζ x) (0, 0, 1) +
        ι * fderiv ℝ F (Φ x, θ x, ζ x) (0, 1, 0)) := by
  set L := fderiv ℝ F (Φ x, θ x, ζ x)
  have hcomp : HasFDerivAt (fun x => F (Φ x, θ x, ζ x))
      (L.comp ((fderiv ℝ Φ x).prod ((fderiv ℝ θ x).prod (fderiv ℝ ζ x)))) x :=
    hF.hasFDerivAt.comp x (hΦ.hasFDerivAt.prodMk (hθ.hasFDerivAt.prodMk hζ.hasFDerivAt))
  have hgrad : ∇ (fun x => F (Φ x, θ x, ζ x)) x =
      L (1, 0, 0) • ∇ Φ x + L (0, 1, 0) • ∇ θ x + L (0, 0, 1) • ∇ ζ x := by
    ext i
    simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq,
      hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    have hsplit (a b c : ℝ) : ((a, b, c) : ℝ × ℝ × ℝ) =
        a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by simp
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [hgrad, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_straightField_flux, inner_straightField_poloidal,
    inner_straightField_toroidal]
  ring

/-!

## B. The vector potential

-/

/-- The poloidal part of the field is `∇ψ ⨯ ∇ζ` for a function `ψ` of `Φ` with the derivative
`-ι`. -/
lemma straightField_eq_flux :
    straightField ι gΦ gθ gζ = gΦ ⨯ₑ₃ gθ + (-ι • gΦ) ⨯ₑ₃ gζ := by
  rw [straightField, Space.cross_anticomm gζ gΦ, cross_smul_left, smul_neg, neg_smul]

/-- With the opposite sign of the poloidal flux, `dχ/dΦ = ι` for `χ = -ψ`, the poloidal part of the
field is `∇ζ ⨯ ∇χ`. -/
lemma straightField_eq_flux_neg :
    straightField ι gΦ gθ gζ = gΦ ⨯ₑ₃ gθ + gζ ⨯ₑ₃ (ι • gΦ) := by
  rw [straightField, cross_smul_right]

/-- The vector potential `Φ ∇θ + ψ(Φ) ∇ζ` with `dψ/dΦ = -ι` has the curl
`∇Φ ⨯ ∇θ + ι ∇ζ ⨯ ∇Φ`. -/
lemma curl_coordinatePotential {Φ θ ζ : Space → ℝ} (hΦ : Differentiable ℝ Φ) (hθ : ContDiff ℝ 2 θ)
    (hζ : ContDiff ℝ 2 ζ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : Space)
    {ι : ℝ} (hι : HasDerivAt ψ (-ι) (Φ x)) :
    (∇ ⨯ fun x => Φ x • ∇ θ x + ψ (Φ x) • ∇ ζ x) x =
      straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x) := by
  have hg {f : Space → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (∇ f) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ f x (basis i) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have hψΦ : Differentiable ℝ fun x => ψ (Φ x) := hψ.comp hΦ
  have hgradψ : ∇ (fun x => ψ (Φ x)) x = (-ι) • ∇ Φ x := by
    have h1 : HasFDerivAt (fun x => ψ (Φ x)) ((-ι) • fderiv ℝ Φ x) x :=
      hι.comp_hasFDerivAt x (hΦ x).hasFDerivAt
    ext i
    simp only [grad_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq, h1.fderiv]
    rfl
  have h2 := congrFun (curl_add (fun x => Φ x • ∇ θ x) (fun x => ψ (Φ x) • ∇ ζ x)
    (hΦ.fun_smul (hg hθ)) (hψΦ.fun_smul (hg hζ))) x
  refine h2.trans ?_
  rw [Pi.add_apply, curl_fun_smul hΦ (hg hθ), curl_fun_smul hψΦ (hg hζ),
    curl_of_grad_eq_zero _ hθ, curl_of_grad_eq_zero _ hζ, hgradψ, straightField_eq_flux]
  simp

/-!

## C. The Jacobian of Boozer coordinates

-/

/-- If the field also is the combination `β ∇Φ + I ∇θ + G ∇ζ` of the gradients, then
`B² = (G + ι I) J⁻¹`. -/
lemma normSq_straightField {β I G : ℝ}
    (h : straightField ι gΦ gθ gζ = β • gΦ + I • gθ + G • gζ) :
    ‖straightField ι gΦ gθ gζ‖ ^ 2 = (G + ι * I) * inverseJacobian gΦ gθ gζ := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [h]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_straightField_flux, inner_straightField_poloidal,
    inner_straightField_toroidal]
  ring

/-- The Jacobian of Boozer coordinates is `(G + ι I) / B²`. -/
lemma boozerJacobian {β I G : ℝ} (hJ : inverseJacobian gΦ gθ gζ ≠ 0)
    (h : straightField ι gΦ gθ gζ = β • gΦ + I • gθ + G • gζ) :
    (inverseJacobian gΦ gθ gζ)⁻¹ = (G + ι * I) / ‖straightField ι gΦ gθ gζ‖ ^ 2 := by
  have h1 := normSq_straightField ι gΦ gθ gζ h
  have h2 : ‖straightField ι gΦ gθ gζ‖ ^ 2 ≠ 0 := by
    intro h0
    have h3 : straightField ι gΦ gθ gζ = 0 := by simpa using h0
    have h4 := inner_straightField_toroidal ι gΦ gθ gζ
    rw [h3, inner_zero_left] at h4
    exact hJ h4.symm
  rw [eq_div_iff h2, h1]
  field_simp

end Plasma
