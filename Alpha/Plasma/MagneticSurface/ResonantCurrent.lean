/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.ParallelCurrent
public import Alpha.Plasma.MagneticSurface.StraightFieldLine
import Alpha.FluidDynamics.Magnetohydrodynamics.Induction
import Alpha.Plasma.MagneticSurface.QuasisymmetryConditions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Div

/-!

# The parallel current at a resonance

The current along the field diverges near a surface with closed field lines.

## i. Overview

In a static equilibrium the parallel current `J_∥ = σ B` is driven by the divergence of the
perpendicular current. In Boozer coordinates `B = β ∇Φ + I ∇θ + G ∇ζ`, with the rotational transform
`ι` and the pressure gradient `∇p = p' ∇Φ`, the balance is

`(∂_ζ + ι ∂_θ) σ = - p' (G ∂_θ - I ∂_ζ) (1 / B²)`.

Consider a field strength with one harmonic, `1 / B² = w₀ + w₁ cos (M θ - N ζ)`. The source is then
`p' w₁ (M G + N I) sin (M θ - N ζ)`. If `M ι ≠ N` then the current is

`σ = - p' w₁ (M G + N I) / (M ι - N) cos (M θ - N ζ)`

up to a constant. It diverges as the surface with `M ι = N` is approached. On this surface the
source is constant along each field line, and there is no current that is a function on the surface.
An equilibrium with nested surfaces therefore needs `p' = 0` there, or a field strength without the
resonant harmonic, unless `M G + N I = 0`. A toroidal field with a small angular perturbation is an
example, with `I` small compared to `G`.

## ii. Key results

- `FluidDynamics.IsStaticEquilibriumOn.parallelCurrent_boozer` : The equation for `σ`.
- `Plasma.hasDerivAt_parallelCurrent_harmonic` : The current for one harmonic.
- `Plasma.not_exists_parallelCurrent_of_resonance` : The resonant surface.

## iii. Table of contents

- A. The equation for the parallel current
- B. One harmonic of the field strength

## iv. References

* A. H. Boozer, Plasma equilibrium with rational magnetic surfaces. [ref: boozer_1981]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open InnerProductSpace Matrix Space

/-!

## A. The equation for the parallel current

-/

variable {𝓕 : Electromagnetism.FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
  {Ω : Set Space}

/-- The divergence of the perpendicular current is the derivative of `1 / B²` along `B ⨯ ∇p`. -/
lemma _root_.FluidDynamics.IsStaticEquilibriumOn.div_perpendicularCurrent
    (h : IsStaticEquilibriumOn 𝓕 B J p Ω)
    (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) {x : Space} (hx : x ∈ Ω) (hB0 : B x ≠ 0) :
    (∇ ⬝ perpendicularCurrent B p) x = ⟪B x ⨯ₑ₃ ∇ p x, ∇ (fun x => (‖B x‖ ^ 2)⁻¹) x⟫_ℝ := by
  have hBd := hB.differentiable two_ne_zero
  have hg : Differentiable ℝ (∇ p) := (contDiff_grad (n := 1) hp).differentiable one_ne_zero
  have hw : DifferentiableAt ℝ (fun x => (‖B x‖ ^ 2)⁻¹) x :=
    (hBd.norm_sq ℝ x).inv (by simpa using hB0)
  have hc : Differentiable ℝ fun x => B x ⨯ₑ₃ ∇ p x := differentiable_fun_cross hBd hg
  have h1 : perpendicularCurrent B p = fun x => (‖B x‖ ^ 2)⁻¹ • (B x ⨯ₑ₃ ∇ p x) := rfl
  have h2 : ⟪∇ p x, J x⟫_ℝ = 0 := by
    rw [← h.force_balance x hx]
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have h3 : (∇ ⨯ ∇ p) x = 0 := by rw [curl_of_grad_eq_zero _ hp]; rfl
  rw [h1, div_fun_smul_of_differentiableAt hw (hc x), div_cross _ _ hBd hg, h.ampere, h3,
    real_inner_smul_right, h2, inner_zero_right, mul_zero, sub_zero, mul_zero, add_zero,
      real_inner_comm]

/-- The equation for the ratio `σ` of the parallel current and the field at a point where the field
has the Boozer form. The numbers `wθ`, `wζ` and `sθ`, `sζ` are the derivatives of `1 / B²` and of
`σ` with respect to the angles. -/
lemma _root_.FluidDynamics.IsStaticEquilibriumOn.parallelCurrent_boozer
    (h : IsStaticEquilibriumOn 𝓕 B J p Ω) (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p)
    {x : Space} (hx : x ∈ Ω) (hB0 : B x ≠ 0)
    {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)} {ι β I G p' wΦ wθ wζ sΦ sθ sζ : ℝ}
    (hJ : inverseJacobian gΦ gθ gζ ≠ 0) (hs : B x = straightField ι gΦ gθ gζ)
    (hb : B x = β • gΦ + I • gθ + G • gζ) (hpΦ : ∇ p x = p' • gΦ)
    (hw : ∇ (fun x => (‖B x‖ ^ 2)⁻¹) x = wΦ • gΦ + wθ • gθ + wζ • gζ)
    (hσ : ∇ (parallelCurrentRatio B J) x = sΦ • gΦ + sθ • gθ + sζ • gζ) :
    ι * sθ + sζ = -(p' * (G * wθ - I * wζ)) := by
  have h1 := h.inner_grad_parallelCurrentRatio hB hx hB0
  rw [h.div_perpendicularCurrent hB hp hx hB0, hw, hσ, hpΦ, cross_smul_right, real_inner_smul_left]
    at h1
  nth_rewrite 1 [hs] at h1
  rw [hb, inner_straightField_combination, inner_cross_flux_combination] at h1
  refine mul_left_cancel₀ hJ ?_
  linear_combination h1

/-!

## B. One harmonic of the field strength

-/

/-- The source of the parallel current, `- p' (G ∂_θ - I ∂_ζ) (w₀ + w₁ cos (M θ - N ζ))`. -/
noncomputable def harmonicCurrentSource (M N : ℤ) (p' w₁ I G θ ζ : ℝ) : ℝ :=
  p' * w₁ * (M * G + N * I) * Real.sin (M * θ - N * ζ)

/-- The source is that of the equation
`FluidDynamics.IsStaticEquilibriumOn.parallelCurrent_boozer`. -/
lemma harmonicCurrentSource_eq (M N : ℤ) (p' w₀ w₁ I G θ ζ : ℝ) :
    -(p' * (G * deriv (fun θ => w₀ + w₁ * Real.cos (M * θ - N * ζ)) θ -
      I * deriv (fun ζ => w₀ + w₁ * Real.cos (M * θ - N * ζ)) ζ)) =
        harmonicCurrentSource M N p' w₁ I G θ ζ := by
  have h1 : HasDerivAt (fun θ => w₀ + w₁ * Real.cos (M * θ - N * ζ))
      (w₁ * (-Real.sin (M * θ - N * ζ) * (M * 1))) θ :=
    ((((hasDerivAt_id' θ).const_mul (M : ℝ)).sub_const _).cos.const_mul w₁).const_add w₀
  have h2 : HasDerivAt (fun ζ => w₀ + w₁ * Real.cos (M * θ - N * ζ))
      (w₁ * (-Real.sin (M * θ - N * ζ) * -(N * 1))) ζ :=
    ((((hasDerivAt_id' ζ).const_mul (N : ℝ)).const_sub _).cos.const_mul w₁).const_add w₀
  rw [h1.deriv, h2.deriv, harmonicCurrentSource]
  ring

variable {M N : ℤ} {ι p' w₁ I G : ℝ}

/-- The parallel current on a surface with `M ι ≠ N`. Its amplitude has the small denominator
`M ι - N`. -/
lemma hasDerivAt_parallelCurrent_harmonic (hι : M * ι - N ≠ 0) (θ ζ : ℝ) :
    HasDerivAt (fun t => -(p' * w₁ * (M * G + N * I) / (M * ι - N)) *
      Real.cos (M * (θ + ι * t) - N * (ζ + t))) (harmonicCurrentSource M N p' w₁ I G θ ζ) 0 := by
  have h1 : HasDerivAt (fun t => M * (θ + ι * t) - N * (ζ + t)) (M * ι - N) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).const_mul ι).const_add θ).const_mul (M : ℝ) |>.fun_sub
      (((hasDerivAt_id' (0 : ℝ)).const_add ζ).const_mul (N : ℝ))).congr_deriv ?_
    ring
  refine (h1.cos.const_mul _).congr_deriv ?_
  rw [harmonicCurrentSource, mul_zero, add_zero, add_zero]
  field_simp

/-- **The resonant surface.** If `M ι = N` with `M ≠ 0` and the source is not zero then no function
on the surface satisfies the equation for the parallel current. -/
lemma not_exists_parallelCurrent_of_resonance (hM : M ≠ 0) (hι : M * ι = N) (hp : p' ≠ 0)
    (hw : w₁ ≠ 0) (hGI : M * G + N * I ≠ 0) :
    ¬ ∃ σ : ℝ → ℝ → ℝ, (∀ θ ζ, σ (θ + 2 * Real.pi) ζ = σ θ ζ) ∧
      (∀ θ ζ, σ θ (ζ + 2 * Real.pi) = σ θ ζ) ∧
      ∀ θ ζ, HasDerivAt (fun t => σ (θ + ι * t) (ζ + t))
        (harmonicCurrentSource M N p' w₁ I G θ ζ) 0 := by
  rintro ⟨σ, hθ, hζ, hd⟩
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  set c := p' * w₁ * (M * G + N * I) with hc
  set θ₀ := Real.pi / 2 / M with hθ₀
  have hsrc (t : ℝ) : harmonicCurrentSource M N p' w₁ I G (θ₀ + ι * t) (0 + t) = c := by
    have h1 : M * (θ₀ + ι * t) - N * (0 + t) = Real.pi / 2 := by
      rw [← hι, hθ₀]
      field_simp
      ring
    rw [harmonicCurrentSource, h1, Real.sin_pi_div_two, mul_one]
  have hline (t : ℝ) : HasDerivAt (fun t => σ (θ₀ + ι * t) (0 + t) - c * t) 0 t := by
    have h1 := hd (θ₀ + ι * t) (0 + t)
    rw [hsrc] at h1
    have h2 : HasDerivAt (fun s => σ (θ₀ + ι * t + ι * s) (0 + t + s)) c (t - t) := by
      rwa [sub_self]
    have h3 := (h2.comp_sub_const t t).fun_sub ((hasDerivAt_id' t).const_mul c)
    refine (h3.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by ring)
    change σ (θ₀ + ι * s) (0 + s) - c * s =
      σ (θ₀ + ι * t + ι * (s - t)) (0 + t + (s - t)) - c * s
    congr 2 <;> ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (hline t).differentiableAt)
    (fun t => (hline t).deriv) (M * (2 * Real.pi)) 0
  have h2 := (show Function.Periodic (fun θ => σ θ (0 + M * (2 * Real.pi))) (2 * Real.pi) from
    fun θ => hθ θ _).int_mul N θ₀
  have h3 := (show Function.Periodic (σ θ₀) (2 * Real.pi) from hζ θ₀).int_mul M 0
  have h4 : θ₀ + ι * (M * (2 * Real.pi)) = θ₀ + N * (2 * Real.pi) := by
    rw [← hι]
    ring
  rw [h4, h2, h3, mul_zero, add_zero, add_zero] at h1
  have h5 : c * (M * (2 * Real.pi)) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp hw) hGI)
    (mul_ne_zero hM' Real.two_pi_pos.ne') h5

end Plasma
