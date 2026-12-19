/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.StraightFieldLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Alpha.Mathematics.ForMathlib.MixedPartials
import Alpha.Mathematics.ForMathlib.TorusSmallDivisor
import Alpha.Mathematics.ForMathlib.TorusTransport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-!

# Boozer and Hamada coordinates

Angles in which the field lines are straight and the field has a simple covariant form.

## i. Overview

Let the magnetic field be straight in the angles `θ` and `ζ`, with the rotational transform `ι`. For
a periodic function `ν` on each surface the angles `θ + ι ν` and `ζ + ν` have the same property.
This freedom can be used to simplify either the covariant components of the field or the Jacobian.

Let `B = b_Φ ∇Φ + b_θ ∇θ + b_ζ ∇ζ`. If no current flows through the surfaces then
`∂_ζ b_θ = ∂_θ b_ζ`, and there are constants `I`, `G` on each surface and a periodic function `h`
with `b_θ = I + ∂_θ h` and `b_ζ = G + ∂_ζ h`. The choice `ν = h / (G + ι I)` gives the Boozer
angles, in which `B = β ∇Φ + I ∇θ_B + G ∇ζ_B`. The determinant of the change of the angles on a
surface is `(b_ζ + ι b_θ) / (G + ι I) = J B² / (G + ι I)`. It does not vanish, and the change of the
angles is a bijection that respects the periods.

Hamada coordinates are straight coordinates in which the Jacobian is constant on each surface. For
a static equilibrium with `p' ≠ 0` and irrational `ι` these are the coordinates in which the current
density is straight also. Their construction needs a solution of a magnetic differential equation,
which exists for smooth data if `ι` satisfies a Diophantine condition.

## ii. Key results

- `Plasma.inverseJacobian_shift`, `Plasma.straightField_shift` : The change of the angles.
- `Plasma.exists_covariant_potential` : The constants `I`, `G` and the function `h`.
- `Plasma.boozer_form` : The magnetic field in Boozer coordinates.
- `Plasma.boozer_determinant` : The determinant of the change of the angles.
- `Plasma.angleShift_bijective` : The change of the angles is a bijection.
- `Plasma.straight_current_iff` : Straight current lines and the Jacobian.
- `Plasma.exists_hamada_shift` : The construction of Hamada coordinates.

## iii. Table of contents

- A. The change of the angles
- B. The covariant components of the field
- C. Boozer coordinates
- D. The change of the angles as a map
- E. Hamada coordinates

## iv. References

* A. H. Boozer, Plasma equilibrium with rational magnetic surfaces. [ref: boozer_1981]
* S. Hamada, Hydromagnetic equilibria and their proper coordinates. [ref: hamada_1962]
* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
-/

@[expose] public section

namespace Plasma

open Space InnerProductSpace Matrix
open scoped ContDiff

/-!

## A. The change of the angles

-/

section Shift

variable {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)} {ι : ℝ}

/-- The magnetic field stays straight if the gradient of `θ` changes by `ι ∇ν + c ∇Φ` and the
gradient of `ζ` by `∇ν`. The term with `∇Φ` is due to the dependence of `ι` on the surface. -/
lemma straightField_shift (gν : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    straightField ι gΦ (gθ + ι • gν + c • gΦ) (gζ + gν) = straightField ι gΦ gθ gζ := by
  refine ext_three ?_ ?_ ?_ <;>
    simp only [straightField, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The reciprocal of the Jacobian is multiplied by `1 + ∂_ζ ν + ι ∂_θ ν`. -/
lemma inverseJacobian_shift (νΦ νθ νζ c : ℝ) :
    inverseJacobian gΦ (gθ + ι • (νΦ • gΦ + νθ • gθ + νζ • gζ) + c • gΦ)
        (gζ + (νΦ • gΦ + νθ • gθ + νζ • gζ)) =
      inverseJacobian gΦ gθ gζ * (1 + νζ + ι * νθ) := by
  simp only [inverseJacobian, inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The covariant form of the field after the change of the angles. -/
lemma covariant_shift {bΦ bθ bζ I G νΦ νθ νζ c : ℝ} (hθ : (G + ι * I) * νθ = bθ - I)
    (hζ : (G + ι * I) * νζ = bζ - G) :
    bΦ • gΦ + bθ • gθ + bζ • gζ =
      (bΦ - (G + ι * I) * νΦ - I * c) • gΦ +
        I • (gθ + ι • (νΦ • gΦ + νθ • gθ + νζ • gζ) + c • gΦ) +
          G • (gζ + (νΦ • gΦ + νθ • gθ + νζ • gζ)) := by
  have h1 : bθ = I + (G + ι * I) * νθ := by linarith
  have h2 : bζ = G + (G + ι * I) * νζ := by linarith
  rw [h1, h2]
  module

end Shift

/-!

## B. The covariant components of the field

-/

/-- If `∂_ζ b_θ = ∂_θ b_ζ`, then the derivative of the integral of `b_ζ` from `0` to `ζ` with
respect to `θ` is the change of `b_θ` from `0` to `ζ`. -/
private lemma hasDerivAt_integral_of_curl_eq_zero {bθ bζ : ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ 1 (Function.uncurry bθ)) (h₂ : ContDiff ℝ 1 (Function.uncurry bζ))
    (hcurl : ∀ θ ζ, deriv (bθ θ) ζ = deriv (fun θ => bζ θ ζ) θ) (θ ζ : ℝ) :
    HasDerivAt (fun θ => ∫ s in (0 : ℝ)..ζ, bζ θ s) (bθ θ ζ - bθ θ 0) θ := by
  have c₂ (θ : ℝ) : Continuous (bζ θ) :=
    h₂.continuous.comp (by fun_prop : Continuous fun s : ℝ => (θ, s))
  have hc : Continuous (Function.uncurry fun θ ζ => deriv (fun θ => bζ θ ζ) θ) :=
    (contDiff_deriv_fst (n := 0) (by simpa using h₂)).continuous
  have hcθ : Continuous fun s => deriv (bθ θ) s := by
    simp only [hcurl]
    exact hc.comp (by fun_prop : Continuous fun s : ℝ => (θ, s))
  have h3 : ∫ s in (0 : ℝ)..ζ, deriv (fun θ => bζ θ s) θ = bθ θ ζ - bθ θ 0 := by
    simp only [← hcurl]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (hasDerivAt_snd_of_uncurry (h₁.differentiable one_ne_zero) θ s).differentiableAt)
      (hcθ.intervalIntegrable _ _)
  rw [← h3]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall θ 1).prod (isCompact_uIcc (a := (0 : ℝ))
    (b := ζ))).exists_bound_of_continuousOn hc.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun θ s => bζ θ s) (F' := fun θ s => deriv (fun θ => bζ θ s) θ) (bound := fun _ => C)
    (Metric.ball_mem_nhds θ one_pos) (.of_forall fun θ => (c₂ θ).aestronglyMeasurable)
    ((c₂ θ).intervalIntegrable _ _)
    (hc.comp (by fun_prop : Continuous fun s : ℝ => (θ, s))).aestronglyMeasurable
    (.of_forall fun s hs r hr => ?_) intervalIntegrable_const
    (.of_forall fun s _ r _ => ?_)).2
  · exact hC (r, s) ⟨Metric.ball_subset_closedBall hr, Set.uIoc_subset_uIcc hs⟩
  · exact (hasDerivAt_fst_of_uncurry (h₂.differentiable one_ne_zero)
      r s).differentiableAt.hasDerivAt

/-- Let `b_θ` and `b_ζ` be periodic functions of two angles with `∂_ζ b_θ = ∂_θ b_ζ`. Then there are
constants `I` and `G` and a periodic function `h` with `b_θ = I + ∂_θ h` and `b_ζ = G + ∂_ζ h`. The
condition on the derivatives means that the current density has no component normal to the
surface. -/
lemma exists_covariant_potential {bθ bζ : ℝ → ℝ → ℝ} (h₁ : ContDiff ℝ 1 (Function.uncurry bθ))
    (h₂ : ContDiff ℝ 1 (Function.uncurry bζ)) (h₁θ : ∀ θ ζ, bθ (θ + 2 * Real.pi) ζ = bθ θ ζ)
    (h₁ζ : ∀ θ ζ, bθ θ (ζ + 2 * Real.pi) = bθ θ ζ) (h₂θ : ∀ θ ζ, bζ (θ + 2 * Real.pi) ζ = bζ θ ζ)
    (h₂ζ : ∀ θ ζ, bζ θ (ζ + 2 * Real.pi) = bζ θ ζ)
    (hcurl : ∀ θ ζ, deriv (bθ θ) ζ = deriv (fun θ => bζ θ ζ) θ) :
    ∃ (I G : ℝ) (h : ℝ → ℝ → ℝ), (∀ θ ζ, h (θ + 2 * Real.pi) ζ = h θ ζ) ∧
      (∀ θ ζ, h θ (ζ + 2 * Real.pi) = h θ ζ) ∧
      (∀ θ ζ, HasDerivAt (fun θ => h θ ζ) (bθ θ ζ - I) θ) ∧
      ∀ θ ζ, HasDerivAt (h θ) (bζ θ ζ - G) ζ := by
  have hπ := Real.two_pi_pos.ne'
  have c₁ : Continuous fun s => bθ s 0 :=
    h₁.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ)))
  have c₂ (θ : ℝ) : Continuous (bζ θ) :=
    h₂.continuous.comp (by fun_prop : Continuous fun s : ℝ => (θ, s))
  set I := (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, bθ s 0 with hI
  set G := (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, bζ 0 s with hG
  set h : ℝ → ℝ → ℝ := fun θ ζ =>
    (∫ s in (0 : ℝ)..θ, bθ s 0) + (∫ s in (0 : ℝ)..ζ, bζ θ s) - I * θ - G * ζ with hh
  have hdθ (θ ζ : ℝ) : HasDerivAt (fun θ => h θ ζ) (bθ θ ζ - I) θ := by
    refine ((((c₁.integral_hasStrictDerivAt 0 θ).hasDerivAt.fun_add
      (hasDerivAt_integral_of_curl_eq_zero h₁ h₂ hcurl θ ζ)).fun_sub
      ((hasDerivAt_id' θ).const_mul I)).fun_sub (hasDerivAt_const θ (G * ζ))).congr_deriv ?_
    ring
  have hdζ (θ ζ : ℝ) : HasDerivAt (h θ) (bζ θ ζ - G) ζ := by
    refine ((((hasDerivAt_const ζ (∫ s in (0 : ℝ)..θ, bθ s 0)).fun_add
      ((c₂ θ).integral_hasStrictDerivAt 0 ζ).hasDerivAt).fun_sub
        (hasDerivAt_const ζ (I * θ))).fun_sub
        ((hasDerivAt_id' ζ).const_mul G)).congr_deriv ?_
    ring
  refine ⟨I, G, h, fun θ ζ => ?_, fun θ ζ => ?_, hdθ, hdζ⟩
  · have h3 : ∫ s in (0 : ℝ)..θ + 2 * Real.pi, bθ s 0 =
        (∫ s in (0 : ℝ)..θ, bθ s 0) + 2 * Real.pi * I := by
      have hper : Function.Periodic (fun s => bθ s 0) (2 * Real.pi) := fun s => h₁θ s 0
      rw [← intervalIntegral.integral_add_adjacent_intervals (c₁.intervalIntegrable 0 θ)
        (c₁.intervalIntegrable θ _), hper.intervalIntegral_add_eq θ 0, zero_add, hI,
        mul_inv_cancel_left₀ hπ]
    simp only [hh, h3, h₂θ]
    ring
  · -- The change over a period does not depend on `θ`, and it vanishes for `θ = 0`.
    have h3 (θ ζ : ℝ) : h θ (ζ + 2 * Real.pi) - h θ ζ =
        (∫ s in (0 : ℝ)..2 * Real.pi, bζ θ s) - 2 * Real.pi * G := by
      have hper : Function.Periodic (bζ θ) (2 * Real.pi) := fun s => h₂ζ θ s
      simp only [hh]
      rw [← intervalIntegral.integral_add_adjacent_intervals ((c₂ θ).intervalIntegrable 0 ζ)
        ((c₂ θ).intervalIntegrable ζ _), hper.intervalIntegral_add_eq ζ 0, zero_add]
      ring
    have h4 (θ : ℝ) : HasDerivAt (fun θ => h θ (0 + 2 * Real.pi) - h θ 0) 0 θ := by
      refine ((hdθ θ _).fun_sub (hdθ θ 0)).congr_deriv ?_
      rw [h₁ζ, sub_self]
    have h5 := is_const_of_deriv_eq_zero (fun θ => (h4 θ).differentiableAt)
      (fun θ => (h4 θ).deriv) θ 0
    simp only [h3] at h5
    refine sub_eq_zero.mp ?_
    rw [h3, h5, hG, mul_inv_cancel_left₀ hπ, sub_self]

/-!

## C. Boozer coordinates

-/

section Boozer

variable {Φ θ ζ : Space → ℝ} {ν : ℝ × ℝ × ℝ → ℝ} {ι : ℝ → ℝ} {x : Space}

/-- The gradient of a function of the coordinates. -/
private lemma grad_comp_coordinates (hΦ : DifferentiableAt ℝ Φ x) (hθ : DifferentiableAt ℝ θ x)
    (hζ : DifferentiableAt ℝ ζ x) (hν : DifferentiableAt ℝ ν (Φ x, θ x, ζ x)) :
    ∇ (fun x => ν (Φ x, θ x, ζ x)) x = fderiv ℝ ν (Φ x, θ x, ζ x) (1, 0, 0) • ∇ Φ x +
      fderiv ℝ ν (Φ x, θ x, ζ x) (0, 1, 0) • ∇ θ x +
        fderiv ℝ ν (Φ x, θ x, ζ x) (0, 0, 1) • ∇ ζ x := by
  have h := hν.hasFDerivAt.comp x (hΦ.hasFDerivAt.prodMk (hθ.hasFDerivAt.prodMk hζ.hasFDerivAt))
  ext i
  have h1 : ∂[i] (fun x => ν (Φ x, θ x, ζ x)) x =
      fderiv ℝ ν (Φ x, θ x, ζ x) (∂[i] Φ x, ∂[i] θ x, ∂[i] ζ x) := by
    simp only [Space.deriv_eq]
    exact congrArg (fun L => L (basis i)) h.fderiv
  have h2 : ((∂[i] Φ x, ∂[i] θ x, ∂[i] ζ x) : ℝ × ℝ × ℝ) =
      ∂[i] Φ x • (1, 0, 0) + ∂[i] θ x • (0, 1, 0) + ∂[i] ζ x • (0, 0, 1) := by simp
  rw [grad_apply, h1, h2, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, grad_apply, smul_eq_mul]
  ring

/-- The gradients of the angles `θ + ι ν` and `ζ + ν`. -/
lemma grad_shiftedAngles {ι' : ℝ} (hΦ : DifferentiableAt ℝ Φ x) (hθ : DifferentiableAt ℝ θ x)
    (hζ : DifferentiableAt ℝ ζ x) (hν : DifferentiableAt ℝ ν (Φ x, θ x, ζ x))
    (hι : HasDerivAt ι ι' (Φ x)) :
    ∇ (fun x => θ x + ι (Φ x) * ν (Φ x, θ x, ζ x)) x =
        ∇ θ x + ι (Φ x) • ∇ (fun x => ν (Φ x, θ x, ζ x)) x + (ι' * ν (Φ x, θ x, ζ x)) • ∇ Φ x ∧
      ∇ (fun x => ζ x + ν (Φ x, θ x, ζ x)) x = ∇ ζ x + ∇ (fun x => ν (Φ x, θ x, ζ x)) x := by
  have hνx : DifferentiableAt ℝ (fun x => ν (Φ x, θ x, ζ x)) x :=
    hν.comp x (hΦ.prodMk (hθ.prodMk hζ))
  have hιx : HasFDerivAt (fun x => ι (Φ x)) (ι' • fderiv ℝ Φ x) x :=
    hι.comp_hasFDerivAt x hΦ.hasFDerivAt
  constructor
  · ext i
    have h := hθ.hasFDerivAt.fun_add (hιx.fun_mul hνx.hasFDerivAt)
    rw [grad_apply, Space.deriv_eq, h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      grad_apply, Space.deriv_eq]
    ring
  · ext i
    have h := hζ.hasFDerivAt.fun_add hνx.hasFDerivAt
    rw [grad_apply, Space.deriv_eq, h.fderiv]
    simp only [_root_.add_apply, PiLp.add_apply, grad_apply, Space.deriv_eq]

/-- Boozer coordinates. Let the field be straight in the angles `θ` and `ζ`, with the covariant
components `b_Φ`, `b_θ`, `b_ζ`, and let the function `ν` of the coordinates satisfy
`(G + ι I) ∂_θ ν = b_θ - I` and `(G + ι I) ∂_ζ ν = b_ζ - G`. In the angles `θ_B = θ + ι ν` and
`ζ_B = ζ + ν` the field is straight with the same transform, and the covariant components along
`∇θ_B` and `∇ζ_B` are `I` and `G`. -/
lemma boozer_form {B : EuclideanSpace ℝ (Fin 3)} {bΦ bθ bζ I G ι' : ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hθ : DifferentiableAt ℝ θ x) (hζ : DifferentiableAt ℝ ζ x)
    (hν : DifferentiableAt ℝ ν (Φ x, θ x, ζ x)) (hι : HasDerivAt ι ι' (Φ x))
    (hB : B = straightField (ι (Φ x)) (∇ Φ x) (∇ θ x) (∇ ζ x))
    (hb : B = bΦ • ∇ Φ x + bθ • ∇ θ x + bζ • ∇ ζ x)
    (hνθ : (G + ι (Φ x) * I) * fderiv ℝ ν (Φ x, θ x, ζ x) (0, 1, 0) = bθ - I)
    (hνζ : (G + ι (Φ x) * I) * fderiv ℝ ν (Φ x, θ x, ζ x) (0, 0, 1) = bζ - G) :
    B = straightField (ι (Φ x)) (∇ Φ x) (∇ (fun x => θ x + ι (Φ x) * ν (Φ x, θ x, ζ x)) x)
        (∇ (fun x => ζ x + ν (Φ x, θ x, ζ x)) x) ∧
      ∃ β : ℝ, B = β • ∇ Φ x + I • ∇ (fun x => θ x + ι (Φ x) * ν (Φ x, θ x, ζ x)) x +
        G • ∇ (fun x => ζ x + ν (Φ x, θ x, ζ x)) x := by
  obtain ⟨e1, e2⟩ := grad_shiftedAngles hΦ hθ hζ hν hι
  rw [e1, e2]
  refine ⟨by rw [straightField_shift (ι := ι (Φ x)) _ _, hB], bΦ - (G + ι (Φ x) * I) *
    fderiv ℝ ν (Φ x, θ x, ζ x) (1, 0, 0) - I * (ι' * ν (Φ x, θ x, ζ x)), ?_⟩
  rw [grad_comp_coordinates hΦ hθ hζ hν]
  exact hb.trans (covariant_shift (ι := ι (Φ x)) (gΦ := ∇ Φ x) (gθ := ∇ θ x) (gζ := ∇ ζ x)
    (c := ι' * ν (Φ x, θ x, ζ x)) hνθ hνζ)

end Boozer

/-- The determinant `1 + ∂_ζ ν + ι ∂_θ ν` of the change to the Boozer angles on a surface is
`J B² / (G + ι I)`. It does not vanish. -/
lemma boozer_determinant {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)} {ι bΦ bθ bζ I G νθ νζ : ℝ}
    (hJ : inverseJacobian gΦ gθ gζ ≠ 0)
    (hb : straightField ι gΦ gθ gζ = bΦ • gΦ + bθ • gθ + bζ • gζ)
    (hGI : G + ι * I ≠ 0) (hθ : (G + ι * I) * νθ = bθ - I) (hζ : (G + ι * I) * νζ = bζ - G) :
    1 + νζ + ι * νθ = (inverseJacobian gΦ gθ gζ)⁻¹ * ‖straightField ι gΦ gθ gζ‖ ^ 2 / (G + ι * I) ∧
      1 + νζ + ι * νθ ≠ 0 := by
  have h1 := normSq_straightField ι gΦ gθ gζ hb
  have h2 : (G + ι * I) * (1 + νζ + ι * νθ) = bζ + ι * bθ := by linear_combination ι * hθ + hζ
  have h3 : 1 + νζ + ι * νθ =
      (inverseJacobian gΦ gθ gζ)⁻¹ * ‖straightField ι gΦ gθ gζ‖ ^ 2 / (G + ι * I) := by
    rw [eq_div_iff hGI, mul_comm, h2, h1]
    field_simp
  refine ⟨h3, ?_⟩
  rw [h3]
  have hne : straightField ι gΦ gθ gζ ≠ 0 := fun h0 => by
    have h4 := inner_straightField_toroidal (ι := ι) (gΦ := gΦ) (gθ := gθ) (gζ := gζ)
    rw [h0, inner_zero_left] at h4
    exact hJ h4.symm
  have := norm_ne_zero_iff.mpr hne
  positivity

/-!

## D. The change of the angles as a map

-/

/-- The change of the angles from `(θ, ζ)` to `(θ + ι ν, ζ + ν)` on one surface. -/
def angleShift (ι : ℝ) (ν : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + ι * ν p, p.2 + ν p)

/-- The change of the angles respects the periods. If the old angles increase by multiples of `2 π`
then the new angles increase by the same multiples. -/
lemma angleShift_add_period (ι : ℝ) {ν : ℝ × ℝ → ℝ}
    (hθ : ∀ θ ζ, ν (θ + 2 * Real.pi, ζ) = ν (θ, ζ)) (hζ : ∀ θ ζ, ν (θ, ζ + 2 * Real.pi) = ν (θ, ζ))
    (m n : ℤ) (p : ℝ × ℝ) :
    angleShift ι ν (p + (m * (2 * Real.pi), n * (2 * Real.pi))) =
      angleShift ι ν p + (m * (2 * Real.pi), n * (2 * Real.pi)) := by
  have h1 := (show Function.Periodic (fun θ => ν (θ, p.2 + n * (2 * Real.pi))) (2 * Real.pi) from
    fun θ => hθ θ _).int_mul m p.1
  have h2 := (show Function.Periodic (fun ζ => ν (p.1, ζ)) (2 * Real.pi) from hζ _).int_mul n p.2
  have h3 : ν (p + (m * (2 * Real.pi), n * (2 * Real.pi))) = ν p := h1.trans h2
  simp only [angleShift, h3]
  ext <;> simp <;> ring

/-- The determinant of the derivative of the change of the angles is `1 + ∂_ζ ν + ι ∂_θ ν`. -/
lemma det_fderiv_angleShift (ι : ℝ) {ν : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hν : DifferentiableAt ℝ ν p) :
    (fderiv ℝ (angleShift ι ν) p).det = 1 + fderiv ℝ ν p (0, 1) + ι * fderiv ℝ ν p (1, 0) := by
  have h : HasFDerivAt (angleShift ι ν)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ι • fderiv ℝ ν p).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ ν p)) p :=
    (hasFDerivAt_fst.fun_add (hν.hasFDerivAt.const_mul ι)).prodMk
      (hasFDerivAt_snd.fun_add hν.hasFDerivAt)
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- A continuous function that is periodic in both variables with the period `2 π` is bounded. -/
private lemma exists_abs_le_of_periodic {ν : ℝ × ℝ → ℝ} (hν : Continuous ν)
    (hθ : ∀ θ ζ, ν (θ + 2 * Real.pi, ζ) = ν (θ, ζ))
    (hζ : ∀ θ ζ, ν (θ, ζ + 2 * Real.pi) = ν (θ, ζ)) : ∃ C, ∀ p, |ν p| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
      hν.continuousOn
  refine ⟨C, fun p => ?_⟩
  obtain ⟨a, ha, ha'⟩ := (show Function.Periodic (fun θ => ν (θ, p.2)) (2 * Real.pi) from
    fun θ => hθ θ _).exists_mem_Ico₀ Real.two_pi_pos p.1
  obtain ⟨b, hb, hb'⟩ := (show Function.Periodic (fun ζ => ν (a, ζ)) (2 * Real.pi) from
    hζ _).exists_mem_Ico₀ Real.two_pi_pos p.2
  have h1 : ν p = ν (a, b) := ha'.trans hb'
  rw [h1]
  exact hC (a, b) ⟨Set.Ico_subset_Icc_self ha, Set.Ico_subset_Icc_self hb⟩

/-- A function on the real line whose derivative has no zero is injective. -/
private lemma injective_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, f' x ≠ 0) : Function.Injective f := by
  have hc (s : Set ℝ) : ContinuousOn f s := fun x _ => (hf x).continuousAt.continuousWithinAt
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, -, h1⟩ := exists_hasDerivAt_eq_zero hlt (hc _) h fun x _ => hf x
    exact hf' c h1
  · obtain ⟨c, -, h1⟩ := exists_hasDerivAt_eq_zero hlt (hc _) h.symm fun x _ => hf x
    exact hf' c h1

/-- If the function `ν` is periodic and the determinant does not vanish then the change of the
angles is a bijection of the plane. -/
lemma angleShift_bijective (ι : ℝ) {ν : ℝ × ℝ → ℝ} (hν : Differentiable ℝ ν)
    (hθ : ∀ θ ζ, ν (θ + 2 * Real.pi, ζ) = ν (θ, ζ)) (hζ : ∀ θ ζ, ν (θ, ζ + 2 * Real.pi) = ν (θ, ζ))
    (hdet : ∀ p, 1 + fderiv ℝ ν p (0, 1) + ι * fderiv ℝ ν p (1, 0) ≠ 0) :
    Function.Bijective (angleShift ι ν) := by
  -- The function `ν` is bounded.
  obtain ⟨C, hC⟩ := exists_abs_le_of_periodic hν.continuous hθ hζ
  -- The map preserves the lines in the direction `(ι, 1)`.
  set φ : ℝ × ℝ → ℝ → ℝ := fun p s => s + ν (p.1 + ι * s, p.2 + s) with hφ
  have hφd (p : ℝ × ℝ) (s : ℝ) : HasDerivAt (φ p) (1 + fderiv ℝ ν (p.1 + ι * s, p.2 + s) (0, 1) +
      ι * fderiv ℝ ν (p.1 + ι * s, p.2 + s) (1, 0)) s := by
    have h1 : HasDerivAt (fun s : ℝ => (p.1 + ι * s, p.2 + s)) (ι * 1, 1) s :=
      (((hasDerivAt_id' s).const_mul ι).const_add p.1).prodMk ((hasDerivAt_id' s).const_add p.2)
    have h2 := (hν (p.1 + ι * s, p.2 + s)).hasFDerivAt.comp_hasDerivAt s h1
    refine ((hasDerivAt_id' s).fun_add h2).congr_deriv ?_
    have h3 : ((ι * 1, 1) : ℝ × ℝ) = ι • (1, 0) + (0, 1) := by simp
    rw [h3, map_add, map_smul, smul_eq_mul]
    ring
  have hφc (p : ℝ × ℝ) : Continuous (φ p) :=
    continuous_iff_continuousAt.mpr fun s => (hφd p s).continuousAt
  have hline (p : ℝ × ℝ) (s : ℝ) :
      angleShift ι ν (p.1 + ι * s, p.2 + s) = (p.1 + ι * φ p s, p.2 + φ p s) := by
    simp only [angleShift, hφ]
    ext <;> simp <;> ring
  constructor
  · intro p p' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [angleShift] at h1 h2
    -- Both points are on the same line.
    set s := p'.2 - p.2 with hs
    have h3 : p' = (p.1 + ι * s, p.2 + s) := by
      refine Prod.ext ?_ (by simp [hs])
      have h4 : s = ν p - ν p' := by linarith
      rw [h4]
      linarith
    have h4 : φ p 0 = φ p s := by
      have h5 : ν p' = ν (p.1 + ι * s, p.2 + s) := by rw [← h3]
      simp only [hφ, mul_zero, add_zero, zero_add, Prod.mk.eta, ← h5]
      linarith
    have hs0 : s = 0 := (injective_of_hasDerivAt_ne_zero (hφd p) (fun _ => hdet _) h4).symm
    rw [h3, hs0]
    simp
  · intro p
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have h1 : φ p (-C) ≤ 0 := by
      have := (abs_le.mp (hC (p.1 + ι * -C, p.2 + -C))).2
      simp only [hφ]
      linarith
    have h2 : 0 ≤ φ p C := by
      have := (abs_le.mp (hC (p.1 + ι * C, p.2 + C))).1
      simp only [hφ]
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -C ≤ C) (hφc p).continuousOn ⟨h1, h2⟩
    exact ⟨(p.1 + ι * s, p.2 + s), by rw [hline, hs]; simp⟩

/-!

## E. Hamada coordinates

-/

/-- In a static equilibrium the contravariant components of the current density satisfy
`j^θ - ι j^ζ = p'`, where `p'` is the derivative of the pressure with respect to the label. -/
lemma contravariant_current {gΦ gθ gζ j : EuclideanSpace ℝ (Fin 3)} {ι p' : ℝ}
    (hJ : inverseJacobian gΦ gθ gζ ≠ 0) (hj : ⟪j, gΦ⟫_ℝ = 0)
    (hforce : j ⨯ₑ₃ straightField ι gΦ gθ gζ = p' • gΦ) : ⟪j, gθ⟫_ℝ - ι * ⟪j, gζ⟫_ℝ = p' := by
  have h1 : j ⨯ₑ₃ straightField ι gΦ gθ gζ = (⟪j, gθ⟫_ℝ - ι * ⟪j, gζ⟫_ℝ) • gΦ := by
    rw [inner_eq_three] at hj
    refine ext_three ?_ ?_ ?_ <;>
      simp only [straightField, inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination (ι * gζ 0 - gθ 0) * hj
    · linear_combination (ι * gζ 1 - gθ 1) * hj
    · linear_combination (ι * gζ 2 - gθ 2) * hj
  have hne : gΦ ≠ 0 := fun h0 => hJ (by simp [inverseJacobian, h0])
  exact smul_left_injective ℝ hne (h1.symm.trans hforce)

/-- The function `f` is constant on the surface. -/
def IsSurfaceConstant (f : ℝ → ℝ → ℝ) : Prop := ∀ θ ζ, f θ ζ = f 0 0

/-- Let `J` be the Jacobian on one surface and let `J j^θ` and `J j^ζ` be the components `kθ`, `kζ`
of the current, with zero divergence and with `j^θ - ι j^ζ = p'`. For irrational `ι` and `p' ≠ 0`
the current lines are straight, with constant `kθ` and `kζ`, if and only if the Jacobian is
constant on the surface. The coordinates with the latter property are Hamada coordinates. -/
lemma straight_current_iff {ι p' : ℝ} (hι : Irrational ι) (hp : p' ≠ 0) {J kθ kζ : ℝ → ℝ → ℝ}
    (hk : Differentiable ℝ (Function.uncurry kζ)) (hθ : ∀ θ ζ, kζ (θ + 2 * Real.pi) ζ = kζ θ ζ)
    (hζ : ∀ θ ζ, kζ θ (ζ + 2 * Real.pi) = kζ θ ζ)
    (hdiv : ∀ θ ζ, deriv (fun θ => kθ θ ζ) θ + deriv (kζ θ) ζ = 0)
    (hforce : ∀ θ ζ, kθ θ ζ - ι * kζ θ ζ = J θ ζ * p') :
    IsSurfaceConstant kθ ∧ IsSurfaceConstant kζ ↔ IsSurfaceConstant J := by
  constructor
  · rintro ⟨h3, h4⟩ θ ζ
    have h5 := hforce θ ζ
    rw [h3, h4, hforce 0 0] at h5
    exact (mul_right_cancel₀ hp h5).symm
  · intro hJ
    have hkθ (θ ζ : ℝ) : kθ θ ζ = ι * kζ θ ζ + J 0 0 * p' := by
      have := hforce θ ζ
      rw [hJ] at this
      linarith
    have hconst : IsSurfaceConstant kζ := by
      refine eq_const_of_transport_eq_zero hι hk.continuous hθ hζ fun θ ζ => ?_
      have hl : HasDerivAt (fun t : ℝ => (θ + ι * t, ζ + t)) (ι * 1, 1) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_mul ι).const_add θ).prodMk
          ((hasDerivAt_id' (0 : ℝ)).const_add ζ)
      have h3 := (hk (θ + ι * 0, ζ + 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      refine h3.congr_deriv ?_
      have e1 : ((ι * 1, 1) : ℝ × ℝ) = ι • (1, 0) + (0, 1) := by simp
      have h4 := hasDerivAt_fst_of_uncurry hk θ ζ
      have h5 := hasDerivAt_snd_of_uncurry hk θ ζ
      have h6 : deriv (fun θ => kθ θ ζ) θ =
          ι * fderiv ℝ (Function.uncurry kζ) (θ, ζ) (1, 0) := by
        rw [funext fun θ => hkθ θ ζ]
        exact ((h4.const_mul ι).add_const _).deriv
      have h7 := hdiv θ ζ
      rw [h6, h5.deriv] at h7
      simp only [mul_zero, add_zero]
      rw [e1, map_add, map_smul, smul_eq_mul, h7]
    refine ⟨fun θ ζ => ?_, hconst⟩
    rw [hkθ, hkθ 0 0, hconst]

/-- The construction of Hamada coordinates on a surface. Let the Jacobian be a smooth positive
function of the angles and let `ι` satisfy a Diophantine condition. Then there is a smooth periodic
function `ν` such that the Jacobian `J / (1 + ∂_ζ ν + ι ∂_θ ν)` in the angles `θ + ι ν`, `ζ + ν` is
constant on the surface. -/
lemma exists_hamada_shift {ι c : ℝ} {τ : ℕ} (hc : 0 < c)
    (hι : ∀ m n : ℤ, (m, n) ≠ (0, 0) → c / (1 + |(m : ℝ)| + |(n : ℝ)|) ^ τ ≤ |n + m * ι|)
    {J : ℝ → ℝ → ℝ} (hJ : ContDiff ℝ ∞ (Function.uncurry J)) (hpos : ∀ θ ζ, 0 < J θ ζ)
    (hθ : ∀ θ ζ, J (θ + 2 * Real.pi) ζ = J θ ζ) (hζ : ∀ θ ζ, J θ (ζ + 2 * Real.pi) = J θ ζ) :
    ∃ (J₀ : ℝ) (ν : ℝ → ℝ → ℝ), 0 < J₀ ∧ ContDiff ℝ ∞ (Function.uncurry ν) ∧
      (∀ θ ζ, ν (θ + 2 * Real.pi) ζ = ν θ ζ) ∧ (∀ θ ζ, ν θ (ζ + 2 * Real.pi) = ν θ ζ) ∧
      ∀ θ ζ, J θ ζ / (1 + deriv (ν θ) ζ + ι * deriv (fun θ => ν θ ζ) θ) = J₀ := by
  have hπ := Real.two_pi_pos
  have hcJ := hJ.continuous
  have hin : Continuous fun ζ => ∫ θ in (0 : ℝ)..2 * Real.pi, J θ ζ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ζ θ => J θ ζ) (hcJ.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1))) _ _
  have hinpos (ζ : ℝ) : 0 < ∫ θ in (0 : ℝ)..2 * Real.pi, J θ ζ :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((hcJ.comp (by fun_prop : Continuous fun θ : ℝ => (θ, ζ))).intervalIntegrable _ _)
      (fun θ => hpos θ ζ) hπ
  set M := ∫ ζ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, J θ ζ with hM
  have hMpos : 0 < M := intervalIntegral.intervalIntegral_pos_of_pos (hin.intervalIntegrable _ _)
    hinpos hπ
  set J₀ := M / (2 * Real.pi) ^ 2 with hJ₀
  have hJ₀pos : 0 < J₀ := by positivity
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry fun θ ζ => J θ ζ / J₀ - 1) :=
    (hJ.div_const J₀).sub contDiff_const
  obtain ⟨ν, h1, h2, h3, h4⟩ := (exists_smooth_transport_iff hc hι hsmooth
    (fun θ ζ => by rw [hθ]) (fun θ ζ => by rw [hζ])).mpr (by
      have e1 (ζ : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, (J θ ζ / J₀ - 1) =
          (∫ θ in (0 : ℝ)..2 * Real.pi, J θ ζ) / J₀ - 2 * Real.pi := by
        have hcθ : Continuous fun θ => J θ ζ :=
          hcJ.comp (by fun_prop : Continuous fun θ : ℝ => (θ, ζ))
        rw [intervalIntegral.integral_sub ((hcθ.div_const J₀).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_div]
        simp
      simp only [e1]
      rw [intervalIntegral.integral_sub ((hin.div_const J₀).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_div, ← hM, hJ₀]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
      ring)
  refine ⟨J₀, ν, hJ₀pos, h3, h1, h2, fun θ ζ => ?_⟩
  have hd := h3.differentiable (by simp)
  have hl : HasDerivAt (fun t : ℝ => (θ + ι * t, ζ + t)) (ι * 1, 1) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul ι).const_add θ).prodMk
      ((hasDerivAt_id' (0 : ℝ)).const_add ζ)
  have h5 := (hd (θ + ι * 0, ζ + 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have e1 : ((ι * 1, 1) : ℝ × ℝ) = ι • (1, 0) + (0, 1) := by simp
  have h6 := (h4 θ ζ).unique h5
  simp only [mul_zero, add_zero] at h6
  rw [e1, map_add, map_smul, smul_eq_mul] at h6
  rw [(hasDerivAt_snd_of_uncurry hd θ ζ).deriv, (hasDerivAt_fst_of_uncurry hd θ ζ).deriv]
  have h7 : 1 + fderiv ℝ (Function.uncurry ν) (θ, ζ) (0, 1) +
      ι * fderiv ℝ (Function.uncurry ν) (θ, ζ) (1, 0) = J θ ζ / J₀ := by linarith
  rw [h7]
  have := (hpos θ ζ).ne'
  field_simp

end Plasma
