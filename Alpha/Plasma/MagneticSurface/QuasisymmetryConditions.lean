/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.StraightFieldLine
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
/-!

# Conditions for quasisymmetry without coordinates

Two forms of quasisymmetry that use only the field and its derivatives.

## i. Overview

In Boozer coordinates the magnetic field is `B = ∇Φ ⨯ ∇θ + ι ∇ζ ⨯ ∇Φ = β ∇Φ + I ∇θ + G ∇ζ`, where
`ι`, `I` and `G` depend only on the flux `Φ`. The field is quasisymmetric if its strength is a
function of `Φ` and of one combination `M θ - N ζ` of the angles. The derivatives of the strength
`B` along the field and along the surface across the field are then proportional,

`(B ⨯ ∇Φ) ⬝ ∇B = F (B ⬝ ∇B)`, `F = (M G + N I) / (M ι - N)`.

The factor `F` depends only on `Φ`. This is the two-term condition for quasisymmetry, which does not
refer to the angles.

There are two exceptions. On a surface with `M ι = N` the strength is constant along each field
line. The right-hand side is then zero, and the relation does not hold with a finite `F` unless the
left-hand side is zero also. If the strength is constant on the surface, then both sides are zero
and each `F` is possible.

The strength and its derivative along the field, `B ⬝ ∇B`, are both functions of `Φ` and
`M θ - N ζ`. Their gradients and `∇Φ` lie in a plane, which gives the triple-product condition

`(∇Φ ⨯ ∇B) ⬝ ∇(B ⬝ ∇B) = 0`.

It contains neither the angles nor the flux functions `ι`, `I` and `G`.

## ii. Key results

- `Plasma.grad_comp_symmetryAngle` : The gradient of a function of `Φ` and `M θ - N ζ`.
- `Plasma.quasisymmetry_two_term` : The two-term condition.
- `Plasma.quasisymmetry_exceptional` : The surfaces with `M ι = N`.
- `Plasma.quasisymmetry_constant` : Constant field strength.
- `Plasma.quasisymmetry_triple_product` : The triple-product condition.

## iii. Table of contents

- A. Derivatives on a surface
- B. The two-term condition
- C. The triple-product condition

## iv. References

* A. H. Boozer, Transport and isomorphic equilibria. [ref: boozer_1983]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open Space InnerProductSpace Matrix Filter
open scoped Topology

/-!

## A. Derivatives on a surface

-/

section Vectors

variable {ι β I G p q r : ℝ} {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)}

/-- The derivative along the field of a function with the gradient `p ∇Φ + q ∇θ + r ∇ζ`. -/
lemma inner_straightField_combination :
    ⟪straightField ι gΦ gθ gζ, p • gΦ + q • gθ + r • gζ⟫_ℝ =
      inverseJacobian gΦ gθ gζ * (ι * q + r) := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_straightField_flux, inner_straightField_poloidal,
    inner_straightField_toroidal]
  ring

/-- The derivative in the direction `B ⨯ ∇Φ` of a function with the gradient
`p ∇Φ + q ∇θ + r ∇ζ`, for a field with the covariant components `β`, `I` and `G`. -/
lemma inner_cross_flux_combination :
    ⟪(β • gΦ + I • gθ + G • gζ) ⨯ₑ₃ gΦ, p • gΦ + q • gθ + r • gζ⟫_ℝ =
      inverseJacobian gΦ gθ gζ * (G * q - I * r) := by
  simp only [inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The triple product of `∇Φ` and two gradients that are combinations of `∇Φ` and one other vector
is zero. -/
lemma inner_cross_combination_eq_zero {g : EuclideanSpace ℝ (Fin 3)} (p q p' q' : ℝ) :
    ⟪gΦ ⨯ₑ₃ (p • gΦ + q • g), p' • gΦ + q' • g⟫_ℝ = 0 := by
  simp only [inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

end Vectors

variable {Φ θ ζ : Space → ℝ} {x : Space}

/-- The combination `M θ - N ζ` of the angles. -/
def symmetryAngle (M N : ℤ) (θ ζ : Space → ℝ) (x : Space) : ℝ := M * θ x - N * ζ x

/-- The gradient of the combination `M θ - N ζ`. -/
lemma grad_symmetryAngle (M N : ℤ) (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x) :
    ∇ (symmetryAngle M N θ ζ) x = (M : ℝ) • ∇ θ x + (-N : ℝ) • ∇ ζ x := by
  have h : HasFDerivAt (symmetryAngle M N θ ζ)
      ((M : ℝ) • fderiv ℝ θ x - (N : ℝ) • fderiv ℝ ζ x) x :=
    (hθ.hasFDerivAt.const_mul (M : ℝ)).fun_sub (hζ.hasFDerivAt.const_mul (N : ℝ))
  ext i
  simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq, h.fderiv,
    _root_.sub_apply, _root_.smul_apply]
  ring

/-- The combination `M θ - N ζ` is differentiable where the angles are. -/
lemma differentiableAt_symmetryAngle (M N : ℤ) (hθ : DifferentiableAt ℝ θ x)
    (hζ : DifferentiableAt ℝ ζ x) : DifferentiableAt ℝ (symmetryAngle M N θ ζ) x :=
  (hθ.const_mul _).fun_sub (hζ.const_mul _)

/-- The gradient of a function of `Φ` and another function `χ`. -/
lemma grad_comp_pair {χ : Space → ℝ} (hΦ : DifferentiableAt ℝ Φ x) (hχ : DifferentiableAt ℝ χ x)
    {b : ℝ × ℝ → ℝ} (hb : DifferentiableAt ℝ b (Φ x, χ x)) :
    ∇ (fun x => b (Φ x, χ x)) x =
      fderiv ℝ b (Φ x, χ x) (1, 0) • ∇ Φ x + fderiv ℝ b (Φ x, χ x) (0, 1) • ∇ χ x := by
  set L := fderiv ℝ b (Φ x, χ x)
  have hcomp : HasFDerivAt (fun x => b (Φ x, χ x))
      (L.comp ((fderiv ℝ Φ x).prod (fderiv ℝ χ x))) x :=
    hb.hasFDerivAt.comp x (hΦ.hasFDerivAt.prodMk hχ.hasFDerivAt)
  ext i
  simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq,
    hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hsplit (a c : ℝ) : ((a, c) : ℝ × ℝ) = a • (1, 0) + c • (0, 1) := by simp
  rw [hsplit, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The gradient of a function of `Φ` and `M θ - N ζ` in terms of the gradients of the coordinates.
-/
lemma grad_comp_symmetryAngle (M N : ℤ) (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x) {b : ℝ × ℝ → ℝ}
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x)) :
    ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x =
      fderiv ℝ b (Φ x, symmetryAngle M N θ ζ x) (1, 0) • ∇ Φ x +
        (M * fderiv ℝ b (Φ x, symmetryAngle M N θ ζ x) (0, 1)) • ∇ θ x +
          (-N * fderiv ℝ b (Φ x, symmetryAngle M N θ ζ x) (0, 1)) • ∇ ζ x := by
  rw [grad_comp_pair hΦ (differentiableAt_symmetryAngle M N hθ hζ) hb,
    grad_symmetryAngle M N hθ hζ]
  module

/-!

## B. The two-term condition

-/

variable {M N : ℤ} {ι β I G : ℝ} {b : ℝ × ℝ → ℝ}

/-- In a quasisymmetric field the derivative of the field strength along the field is proportional
to `M ι - N`. -/
lemma fieldline_derivative_quasisymmetric (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x)
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x)) :
    ⟪straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x),
        ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ =
      inverseJacobian (∇ Φ x) (∇ θ x) (∇ ζ x) *
        (fderiv ℝ b (Φ x, symmetryAngle M N θ ζ x) (0, 1) * (M * ι - N)) := by
  rw [grad_comp_symmetryAngle M N hΦ hθ hζ hb, inner_straightField_combination]
  ring

/-- In a quasisymmetric field the derivative of the field strength in the direction `B ⨯ ∇Φ` is
proportional to `M G + N I`. -/
lemma surface_derivative_quasisymmetric (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x)
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x)) :
    ⟪(β • ∇ Φ x + I • ∇ θ x + G • ∇ ζ x) ⨯ₑ₃ ∇ Φ x,
        ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ =
      inverseJacobian (∇ Φ x) (∇ θ x) (∇ ζ x) *
        (fderiv ℝ b (Φ x, symmetryAngle M N θ ζ x) (0, 1) * (M * G + N * I)) := by
  rw [grad_comp_symmetryAngle M N hΦ hθ hζ hb, inner_cross_flux_combination]
  ring

/-- The two-term condition. On a surface with `M ι ≠ N` the derivatives of a quasisymmetric field
strength along `B ⨯ ∇Φ` and along `B` have the ratio `(M G + N I) / (M ι - N)`, which depends only
on the surface. -/
lemma quasisymmetry_two_term {B : EuclideanSpace ℝ (Fin 3)} (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x)
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x))
    (hB : B = straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x))
    (hB' : B = β • ∇ Φ x + I • ∇ θ x + G • ∇ ζ x) (hι : M * ι ≠ N) :
    ⟪B ⨯ₑ₃ ∇ Φ x, ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ =
      (M * G + N * I) / (M * ι - N) *
        ⟪B, ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ := by
  have h1 := fieldline_derivative_quasisymmetric (ι := ι) hΦ hθ hζ hb
  rw [← hB] at h1
  rw [h1, hB', surface_derivative_quasisymmetric hΦ hθ hζ hb]
  have h2 : (M : ℝ) * ι - N ≠ 0 := sub_ne_zero.mpr hι
  field_simp

/-- On a surface with `M ι = N` a quasisymmetric field strength is constant along the field. -/
lemma quasisymmetry_exceptional (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x)
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x)) (hι : M * ι = N) :
    ⟪straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x),
        ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ = 0 := by
  rw [fieldline_derivative_quasisymmetric hΦ hθ hζ hb, hι, sub_self, mul_zero, mul_zero]

/-- If the field strength is a function of `Φ` only, then both derivatives are zero. -/
lemma quasisymmetry_constant {B : EuclideanSpace ℝ (Fin 3)} {b₀ : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hb : DifferentiableAt ℝ b₀ (Φ x))
    (hB : B = straightField ι (∇ Φ x) (∇ θ x) (∇ ζ x)) :
    ⟪B ⨯ₑ₃ ∇ Φ x, ∇ (fun x => b₀ (Φ x)) x⟫_ℝ = 0 ∧ ⟪B, ∇ (fun x => b₀ (Φ x)) x⟫_ℝ = 0 := by
  have h1 := grad_comp_pair (b := fun p => b₀ p.1) hΦ hΦ
    (hb.comp (Φ x, Φ x) differentiableAt_fst)
  have h2 : ∇ (fun x => b₀ (Φ x)) x = (fderiv ℝ (fun p : ℝ × ℝ => b₀ p.1) (Φ x, Φ x) (1, 0) +
      fderiv ℝ (fun p : ℝ × ℝ => b₀ p.1) (Φ x, Φ x) (0, 1)) • ∇ Φ x := by
    rw [add_smul]
    exact h1
  rw [h2, real_inner_smul_right, real_inner_smul_right, hB, inner_straightField_flux,
    inner_cross_right_self]
  simp

/-!

## C. The triple-product condition

-/

/-- The gradient of a function depends only on its values near the point. -/
private lemma grad_congr {f g : Space → ℝ} (h : f =ᶠ[𝓝 x] g) : ∇ f x = ∇ g x := by
  ext i
  rw [grad_apply, grad_apply, Space.deriv_eq, Space.deriv_eq, h.fderiv_eq]

/-- The triple product of `∇Φ` and the gradients of two functions of `Φ` and `M θ - N ζ` is zero. -/
lemma triple_product_comp_symmetryAngle (hΦ : DifferentiableAt ℝ Φ x)
    (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x) {h : ℝ × ℝ → ℝ}
    (hb : DifferentiableAt ℝ b (Φ x, symmetryAngle M N θ ζ x))
    (hh : DifferentiableAt ℝ h (Φ x, symmetryAngle M N θ ζ x)) :
    ⟪∇ Φ x ⨯ₑ₃ ∇ (fun x => b (Φ x, symmetryAngle M N θ ζ x)) x,
      ∇ (fun x => h (Φ x, symmetryAngle M N θ ζ x)) x⟫_ℝ = 0 := by
  have hχ := differentiableAt_symmetryAngle M N hθ hζ
  rw [grad_comp_pair hΦ hχ hb, grad_comp_pair hΦ hχ hh]
  exact inner_cross_combination_eq_zero _ _ _ _

/-- The triple-product condition. Near the point `x` the field `B` is given in Boozer coordinates,
with the flux functions `ι`, `I` and `G`, and its strength is a function of `Φ` and `M θ - N ζ`. The
gradients of `Φ`, of the field strength and of its derivative along the field then lie in a plane.
-/
lemma quasisymmetry_triple_product {B : Space → EuclideanSpace ℝ (Fin 3)} {ι I G : ℝ → ℝ}
    {β : Space → ℝ} (hΦ : Differentiable ℝ Φ) (hθ : Differentiable ℝ θ)
    (hζ : Differentiable ℝ ζ) (hι : Differentiable ℝ ι) (hI : Differentiable ℝ I)
    (hG : Differentiable ℝ G) (hb : ContDiff ℝ 2 b)
    (hB : ∀ᶠ y in 𝓝 x, B y = straightField (ι (Φ y)) (∇ Φ y) (∇ θ y) (∇ ζ y))
    (hB' : ∀ᶠ y in 𝓝 x, B y = β y • ∇ Φ y + I (Φ y) • ∇ θ y + G (Φ y) • ∇ ζ y)
    (hstrength : ∀ᶠ y in 𝓝 x, ‖B y‖ = b (Φ y, symmetryAngle M N θ ζ y))
    (hne : G (Φ x) + ι (Φ x) * I (Φ x) ≠ 0) :
    ⟪∇ Φ x ⨯ₑ₃ ∇ (fun y => ‖B y‖) x, ∇ (fun y => ⟪B y, ∇ (fun y => ‖B y‖) y⟫_ℝ) x⟫_ℝ = 0 := by
  have hbd : Differentiable ℝ b := hb.differentiable two_ne_zero
  -- The derivative along the field as a function of the two variables.
  set h : ℝ × ℝ → ℝ := fun p => b p ^ 2 / (G p.1 + ι p.1 * I p.1) *
    (fderiv ℝ b p (0, 1) * (M * ι p.1 - N)) with hh
  have hhd : DifferentiableAt ℝ h (Φ x, symmetryAngle M N θ ζ x) := by
    have h1 : Differentiable ℝ fun p => fderiv ℝ b p (0, 1) :=
      ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero
    have h2 : Differentiable ℝ fun p : ℝ × ℝ => G p.1 := hG.comp differentiable_fst
    have h3 : Differentiable ℝ fun p : ℝ × ℝ => ι p.1 := hι.comp differentiable_fst
    have h4 : Differentiable ℝ fun p : ℝ × ℝ => I p.1 := hI.comp differentiable_fst
    have h5 : DifferentiableAt ℝ (fun p : ℝ × ℝ => G p.1 + ι p.1 * I p.1)
      (Φ x, symmetryAngle M N θ ζ x) := (h2 _).fun_add ((h3 _).fun_mul (h4 _))
    have h6 : DifferentiableAt ℝ (fun p : ℝ × ℝ => fderiv ℝ b p (0, 1) * (M * ι p.1 - N))
      (Φ x, symmetryAngle M N θ ζ x) := (h1 _).fun_mul (((h3 _).const_mul _).sub_const _)
    have h7 : DifferentiableAt ℝ (fun p : ℝ × ℝ => b p ^ 2) (Φ x, symmetryAngle M N θ ζ x) :=
      (hbd _).fun_pow 2
    have h8 : DifferentiableAt ℝ (fun p : ℝ × ℝ => b p ^ 2 / (G p.1 + ι p.1 * I p.1))
      (Φ x, symmetryAngle M N θ ζ x) := by
      simp only [div_eq_mul_inv]
      exact h7.fun_mul (h5.fun_inv hne)
    exact h8.fun_mul h6
  have h1 : (fun y => ‖B y‖) =ᶠ[𝓝 x] fun y => b (Φ y, symmetryAngle M N θ ζ y) := hstrength
  have hne' : ∀ᶠ y in 𝓝 x, G (Φ y) + ι (Φ y) * I (Φ y) ≠ 0 := by
    have h2 : Continuous fun y => G (Φ y) + ι (Φ y) * I (Φ y) :=
      (hG.continuous.comp hΦ.continuous).add
        ((hι.continuous.comp hΦ.continuous).mul (hI.continuous.comp hΦ.continuous))
    exact h2.continuousAt.eventually_ne hne
  have h3 : (fun y => ⟪B y, ∇ (fun y => ‖B y‖) y⟫_ℝ) =ᶠ[𝓝 x]
      fun y => h (Φ y, symmetryAngle M N θ ζ y) := by
    filter_upwards [hB, hB', hstrength, hstrength.eventually_nhds, hne'] with y hy hy' hs hse hn
    have h4 : (fun y => ‖B y‖) =ᶠ[𝓝 y] fun y => b (Φ y, symmetryAngle M N θ ζ y) := hse
    have h5 : b (Φ y, symmetryAngle M N θ ζ y) ^ 2 =
        (G (Φ y) + ι (Φ y) * I (Φ y)) * inverseJacobian (∇ Φ y) (∇ θ y) (∇ ζ y) := by
      rw [← hs, hy]
      exact normSq_straightField _ _ _ _ (hy.symm.trans hy')
    rw [grad_congr h4, hy, fieldline_derivative_quasisymmetric (hΦ y) (hθ y) (hζ y) (hbd _), hh]
    simp only
    rw [h5]
    field_simp
  rw [grad_congr h1, grad_congr h3]
  exact triple_product_comp_symmetryAngle (hΦ x) (hθ x) (hζ x) (hbd _) hhd

end Plasma
