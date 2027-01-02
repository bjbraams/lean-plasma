/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Alpha.Plasma.MagneticSurface.SurfaceAverage
import Alpha.Mathematics.ForMathlib.MixedPartials
import Alpha.Plasma.Transport.IntrinsicAmbipolarity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# The Pfirsch–Schlüter current and diffusion

The current along the field in a torus and the diffusion that it causes.

## i. Overview

In an axisymmetric equilibrium with the flux function `ψ`, the pressure `P(ψ)` and the toroidal
field function `F(ψ)` the current density satisfies `μ₀ J ⬝ B = μ₀ F P' + F' B²`. The ratio
`J_∥ / B` is therefore the sum of `F P' / B²` and of a constant on each surface. The part of the
parallel current that satisfies `⟨J_∥ B⟩ = 0` is the Pfirsch–Schlüter current

`J_∥ = F P' B (1 / B² - 1 / ⟨B²⟩)`.

The currents give no transport without a collisional model. With the law of Ohm `E + v ⨯ B = η J`
for a scalar resistivity `η` and zero toroidal electric field the toroidal component gives the flow
across the surface, `⟨v ⬝ ∇ψ⟩ = -η ⟨R J_φ⟩`. The result is

`⟨v ⬝ ∇ψ⟩ = -η P' (⟨|∇ψ|² / B²⟩ + F² (⟨1 / B²⟩ - 1 / ⟨B²⟩))`.

The first term is the classical diffusion and the second term is the contribution of the
Pfirsch–Schlüter current, with the geometric factor `⟨B²⟩ ⟨1 / B²⟩ - 1`. For circular surfaces with
`B = B₀ / (1 + ε cos θ)` this factor is `2 ε²` to leading order. With `|∇ψ| = R₀ B_p` and
`q = ε B₀ / B_p` the ratio of the two terms is `2 q²`, so that the diffusion exceeds the classical
diffusion by the factor `1 + 2 q²`.

## ii. Key results

- `Plasma.IsAxisymmetricField.curl_inner` : The parallel current in an axisymmetric equilibrium.
- `Plasma.pfirschSchluter_unique` : The current with `⟨J_∥ B⟩ = 0`.
- `Plasma.IsAxisymmetricField.surfaceAverage_radialFlow` : The classical and the Pfirsch–Schlüter
  diffusion in an axisymmetric equilibrium with the law of Ohm.
- `Plasma.geometricFactor_circular` : The geometric factor for circular surfaces.
- `Plasma.tendsto_enhancement` : The enhancement `1 + 2 q²`.

## iii. Table of contents

- A. The parallel current
- B. Diffusion by resistivity
- C. Circular surfaces

## iv. References

* D. Pfirsch and A. Schlüter, Der Einfluß der elektrischen Leitfähigkeit auf das
  Gleichgewichtsverhalten von Plasmen niedrigen Druckes in Stellaratoren.
  [ref: pfirsch_schluter_1962]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open InnerProductSpace Matrix Space Filter
open scoped Topology

/-!

## A. The parallel current

-/

/-- The component of the curl of an axisymmetric field along the field, for a toroidal field
function `G(ψ)`, if the Grad–Shafranov equation holds. -/
lemma IsAxisymmetricField.curl_inner {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ → ℝ}
    {G : ℝ → ℝ} {𝓕 : FreeSpace} {R φ Z P' G' : ℝ} (h : IsAxisymmetricField B ψ fun R Z => G (ψ R Z))
    (hR : 0 < R) (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hG : HasDerivAt G G' (ψ R Z)) (hψR : DifferentiableAt ℝ (fun r => ψ r Z) R)
    (hψZ : DifferentiableAt ℝ (ψ R) Z)
    (hGS : gradShafranovOperator ψ R Z = -(𝓕.μ₀ * R ^ 2 * P') - G (ψ R Z) * G') :
    ⟪(∇ ⨯ B) (cylindricalPoint R φ Z), B (cylindricalPoint R φ Z)⟫_ℝ =
      𝓕.μ₀ * G (ψ R Z) * P' + G' * ‖B (cylindricalPoint R φ Z)‖ ^ 2 := by
  have h0 := Real.sin_sq_add_cos_sq φ
  have hGR : HasDerivAt (fun r => G (ψ r Z)) (G' * deriv (fun r => ψ r Z) R) R :=
    hG.comp (h := fun r => ψ r Z) R hψR.hasDerivAt
  have hGZ : HasDerivAt (fun z => G (ψ R z)) (G' * deriv (ψ R) Z) Z :=
    hG.comp (h := ψ R) Z hψZ.hasDerivAt
  rw [← real_inner_self_eq_norm_sq, h.curl_eq hR hB hGR.differentiableAt, h R φ Z hR, hGR.deriv,
    hGZ.deriv, hGS, inner_eq_three, inner_eq_three]
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val]
  have hR' := hR.ne'
  generalize deriv (fun r => ψ r Z) R = a
  generalize deriv (ψ R) Z = b
  generalize G (ψ R Z) = g
  field_simp
  linear_combination (𝓕.μ₀ * R ^ 2 * P' * g) * h0

/-- The surface average of a sum of continuous functions. -/
private lemma surfaceAverage_add {J f g : ℝ → ℝ → ℝ} (hJ : Continuous (Function.uncurry J))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    surfaceAverage J (fun θ ζ => f θ ζ + g θ ζ) = surfaceAverage J f + surfaceAverage J g := by
  have h := surfaceAverage_sum (ι := Fin 2) hJ (g := ![f, g]) fun s => by
    fin_cases s
    · exact hf
    · exact hg
  simpa [Fin.sum_univ_two] using h

/-- If the ratio of the parallel current density to the field strength is `F P' / B²` plus a
constant `C` on a surface and the average of `J_∥ B` is zero, then the parallel current density
divided by `B` is `F P' (1 / B² - 1 / ⟨B²⟩)`. Here `b θ ζ` is the square of the field strength. -/
lemma pfirschSchluter_unique {J b σ : ℝ → ℝ → ℝ} {F P' C : ℝ}
    (hJ0 : angleIntegral J ≠ 0) (hJ : Continuous (Function.uncurry J))
    (hbc : Continuous (Function.uncurry b)) (hb : ∀ θ ζ, b θ ζ ≠ 0) (hb0 : surfaceAverage J b ≠ 0)
    (hσ : ∀ θ ζ, σ θ ζ = F * P' / b θ ζ + C)
    (h : surfaceAverage J (fun θ ζ => σ θ ζ * b θ ζ) = 0) (θ ζ : ℝ) :
    σ θ ζ = F * P' * (1 / b θ ζ - 1 / surfaceAverage J b) := by
  have h1 (θ ζ : ℝ) : σ θ ζ * b θ ζ = F * P' + C * b θ ζ := by
    rw [hσ]
    have := hb θ ζ
    field_simp
  simp only [h1] at h
  rw [surfaceAverage_add hJ (f := fun _ _ => F * P') (g := fun θ ζ => C * b θ ζ)
      continuous_const (continuous_const.mul hbc),
    surfaceAverage_const hJ0, surfaceAverage_const_mul] at h
  have h2 : C = -(F * P') / surfaceAverage J b := by
    rw [eq_div_iff hb0]
    linarith
  rw [hσ, h2]
  ring

/-!

## B. Diffusion by resistivity

-/

/-- If the toroidal component of the magnetic force balances the resistive friction with the current
density, then the velocity across the surface is `v ⬝ ∇ψ = -η (R² P' + G G' / μ₀)`. -/
lemma IsAxisymmetricField.radialFlow_pointwise {B : Space → EuclideanSpace ℝ (Fin 3)}
    {ψ : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {𝓕 : FreeSpace} {R φ Z P' G' η : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (h : IsAxisymmetricField B ψ fun R Z => G (ψ R Z))
    (hR : 0 < R) (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hG : HasDerivAt G G' (ψ R Z)) (hψR : DifferentiableAt ℝ (fun r => ψ r Z) R)
    (hGS : gradShafranovOperator ψ R Z = -(𝓕.μ₀ * R ^ 2 * P') - G (ψ R Z) * G')
    (hohm : ⟪azimuthalUnit φ, v ⨯ₑ₃ B (cylindricalPoint R φ Z)⟫_ℝ =
      η * ⟪azimuthalUnit φ, (1 / 𝓕.μ₀) • (∇ ⨯ B) (cylindricalPoint R φ Z)⟫_ℝ) :
    ⟪v, deriv (fun r => ψ r Z) R • radialUnit φ + deriv (ψ R) Z • axialUnit⟫_ℝ =
      -(η * (R ^ 2 * P' + G (ψ R Z) * G' / 𝓕.μ₀)) := by
  have hμ := 𝓕.μ₀_ne_zero
  have h0 := Real.sin_sq_add_cos_sq φ
  have hGR : HasDerivAt (fun r => G (ψ r Z)) (G' * deriv (fun r => ψ r Z) R) R :=
    hG.comp (h := fun r => ψ r Z) R hψR.hasDerivAt
  have h1 := toroidal_magnetic_force h hR φ Z v
  have h2 : ⟪azimuthalUnit φ, (1 / 𝓕.μ₀) • (∇ ⨯ B) (cylindricalPoint R φ Z)⟫_ℝ =
      1 / 𝓕.μ₀ * ((𝓕.μ₀ * R ^ 2 * P' + G (ψ R Z) * G') / R) := by
    rw [real_inner_smul_right, h.curl_eq hR hB hGR.differentiableAt, hGS, inner_eq_three]
    simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val]
    congr 1
    field_simp
    linear_combination (𝓕.μ₀ * R ^ 2 * P' + G (ψ R Z) * G') * h0
  rw [hohm, h2] at h1
  have hR' := hR.ne'
  field_simp at h1 ⊢
  linarith

/-- The average flow across a surface by resistivity is the sum of the classical diffusion, with
the average of `|∇ψ|² / B²`, and of the diffusion that the Pfirsch–Schlüter current causes. The
functions `b`, `g` and `R` are the squares of the field strength and of `|∇ψ|` and the major radius
on the surface, and `C` is the constant part of `J_∥ / B`. -/
private lemma radialFlow_eq {J b g R u : ℝ → ℝ → ℝ} {F P' C η : ℝ}
    (hJ0 : angleIntegral J ≠ 0) (hJ : Continuous (Function.uncurry J))
    (hbc : Continuous (Function.uncurry b)) (hgc : Continuous (Function.uncurry g))
    (hb : ∀ θ ζ, b θ ζ ≠ 0) (hb0 : surfaceAverage J b ≠ 0)
    (hR : ∀ θ ζ, R θ ζ ^ 2 * b θ ζ = g θ ζ + F ^ 2)
    (hcurrent : surfaceAverage J (fun θ ζ => (F * P' / b θ ζ + C) * b θ ζ) = 0)
    (hu : ∀ θ ζ, u θ ζ = -(η * (R θ ζ ^ 2 * P' + F * C))) :
    surfaceAverage J u = -(η * P' * (surfaceAverage J (fun θ ζ => g θ ζ / b θ ζ) +
      F ^ 2 * (surfaceAverage J (fun θ ζ => 1 / b θ ζ) - 1 / surfaceAverage J b))) := by
  have hC : C = -(F * P') / surfaceAverage J b := by
    have h1 := pfirschSchluter_unique (σ := fun θ ζ => F * P' / b θ ζ + C) hJ0 hJ hbc hb hb0
      (fun _ _ => rfl) hcurrent 0 0
    linear_combination h1
  have h2 (θ ζ : ℝ) : u θ ζ = -(η * P') * (g θ ζ / b θ ζ) + (-(η * P' * F ^ 2) * (1 / b θ ζ) +
      η * P' * F ^ 2 / surfaceAverage J b) := by
    have h3 : R θ ζ ^ 2 = (g θ ζ + F ^ 2) / b θ ζ := by
      rw [eq_div_iff (hb θ ζ), hR]
    rw [hu, h3, hC]
    ring
  have hinv : Continuous (Function.uncurry fun θ ζ => 1 / b θ ζ) :=
    continuous_const.div hbc fun p => hb p.1 p.2
  have hdiv : Continuous (Function.uncurry fun θ ζ => g θ ζ / b θ ζ) :=
    hgc.div hbc fun p => hb p.1 p.2
  have h4 : u = fun θ ζ => -(η * P') * (g θ ζ / b θ ζ) + (-(η * P' * F ^ 2) * (1 / b θ ζ) +
      η * P' * F ^ 2 / surfaceAverage J b) := funext₂ h2
  have hsum : Continuous (Function.uncurry fun θ ζ =>
      -(η * P' * F ^ 2) * (1 / b θ ζ) + η * P' * F ^ 2 / surfaceAverage J b) :=
    (continuous_const.mul hinv).add continuous_const
  have hterm : Continuous (Function.uncurry fun θ ζ => -(η * P' * F ^ 2) * (1 / b θ ζ)) :=
    continuous_const.mul hinv
  rw [h4, surfaceAverage_add hJ (f := fun θ ζ => -(η * P') * (g θ ζ / b θ ζ))
      (g := fun θ ζ => -(η * P' * F ^ 2) * (1 / b θ ζ) + η * P' * F ^ 2 / surfaceAverage J b)
      (continuous_const.mul hdiv) hsum,
    surfaceAverage_add hJ (f := fun θ ζ => -(η * P' * F ^ 2) * (1 / b θ ζ))
      (g := fun _ _ => η * P' * F ^ 2 / surfaceAverage J b) hterm continuous_const,
    surfaceAverage_const hJ0,
    surfaceAverage_const_mul, surfaceAverage_const_mul]
  ring

/-- The square of the strength of an axisymmetric field, `R² B² = |∇ψ|² + F²`. -/
lemma IsAxisymmetricField.sq_mul_norm_sq {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F : ℝ → ℝ → ℝ}
    (h : IsAxisymmetricField B ψ F) {R : ℝ} (hR : 0 < R) (φ Z : ℝ) :
    R ^ 2 * ‖B (cylindricalPoint R φ Z)‖ ^ 2 =
      deriv (fun r => ψ r Z) R ^ 2 + deriv (ψ R) Z ^ 2 + F R Z ^ 2 := by
  have h0 := Real.sin_sq_add_cos_sq φ
  rw [← real_inner_self_eq_norm_sq, h R φ Z hR, inner_eq_three]
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val]
  have hR' := hR.ne'
  field_simp
  linear_combination (deriv (ψ R) Z ^ 2 + F R Z ^ 2) * h0

/-- **The classical and the Pfirsch–Schlüter diffusion.** Let the field of an axisymmetric
equilibrium have the flux function `ψ` and the toroidal field function `G(ψ)`, and let the functions
`R`, `φ` and `Z` of two angles describe a surface with `ψ = ψ₀`. The plasma satisfies the law of Ohm
`E + v ⨯ B = η J` with the scalar resistivity `η` on this surface. The toroidal component of the
electric field and the average of `E ⬝ B` are zero. Then the average of the flow `v ⬝ ∇ψ` across the
surface is `-η P' (⟨|∇ψ|² / B²⟩ + G² (⟨1 / B²⟩ - 1 / ⟨B²⟩))`. -/
lemma IsAxisymmetricField.surfaceAverage_radialFlow {B : Space → EuclideanSpace ℝ (Fin 3)}
    {ψ : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {𝓕 : FreeSpace} {P' G' η ψ₀ : ℝ} {R φ Z J : ℝ → ℝ → ℝ}
    {v E : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsAxisymmetricField B ψ fun R Z => G (ψ R Z)) (hη : η ≠ 0)
    (hB : ∀ θ ζ, DifferentiableAt ℝ B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ)))
    (hψ : ∀ θ ζ, DifferentiableAt ℝ (Function.uncurry ψ) (R θ ζ, Z θ ζ))
    (hR : ∀ θ ζ, 0 < R θ ζ) (hsurface : ∀ θ ζ, ψ (R θ ζ) (Z θ ζ) = ψ₀) (hG : HasDerivAt G G' ψ₀)
    (hGS : ∀ θ ζ, gradShafranovOperator ψ (R θ ζ) (Z θ ζ) =
      -(𝓕.μ₀ * R θ ζ ^ 2 * P') - G ψ₀ * G')
    (hohm : ∀ θ ζ, E θ ζ + v θ ζ ⨯ₑ₃ B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ)) =
      η • (1 / 𝓕.μ₀) • (∇ ⨯ B) (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ)))
    (hEφ : ∀ θ ζ, ⟪azimuthalUnit (φ θ ζ), E θ ζ⟫_ℝ = 0)
    (hEB : surfaceAverage J
      (fun θ ζ => ⟪E θ ζ, B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))⟫_ℝ) = 0)
    (hJ0 : angleIntegral J ≠ 0) (hJ : Continuous (Function.uncurry J))
    (hbc : Continuous (Function.uncurry fun θ ζ =>
      ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2))
    (hgc : Continuous (Function.uncurry fun θ ζ => deriv (fun r => ψ r (Z θ ζ)) (R θ ζ) ^ 2 +
      deriv (ψ (R θ ζ)) (Z θ ζ) ^ 2))
    (hB0 : ∀ θ ζ, B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ)) ≠ 0)
    (hb0 : surfaceAverage J
      (fun θ ζ => ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2) ≠ 0) :
    surfaceAverage J (fun θ ζ => ⟪v θ ζ, deriv (fun r => ψ r (Z θ ζ)) (R θ ζ) •
        radialUnit (φ θ ζ) + deriv (ψ (R θ ζ)) (Z θ ζ) • axialUnit⟫_ℝ) =
      -(η * P' * (surfaceAverage J (fun θ ζ => (deriv (fun r => ψ r (Z θ ζ)) (R θ ζ) ^ 2 +
          deriv (ψ (R θ ζ)) (Z θ ζ) ^ 2) /
            ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2) +
        G ψ₀ ^ 2 * (surfaceAverage J
            (fun θ ζ => 1 / ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2) -
          1 / surfaceAverage J
            (fun θ ζ => ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2)))) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hψR (θ ζ : ℝ) : DifferentiableAt ℝ (fun r => ψ r (Z θ ζ)) (R θ ζ) :=
    (hψ θ ζ).comp (R θ ζ) (f := fun r => (r, Z θ ζ)) (by fun_prop)
  have hψZ (θ ζ : ℝ) : DifferentiableAt ℝ (ψ (R θ ζ)) (Z θ ζ) :=
    (hψ θ ζ).comp (Z θ ζ) (f := fun z => (R θ ζ, z)) (by fun_prop)
  have hG' (θ ζ : ℝ) : HasDerivAt G G' (ψ (R θ ζ) (Z θ ζ)) := by rwa [hsurface]
  have hGS' (θ ζ : ℝ) : gradShafranovOperator ψ (R θ ζ) (Z θ ζ) =
      -(𝓕.μ₀ * R θ ζ ^ 2 * P') - G (ψ (R θ ζ) (Z θ ζ)) * G' := by rw [hsurface, hGS]
  refine radialFlow_eq (R := R) (C := G' / 𝓕.μ₀) hJ0 hJ hbc hgc
    (fun θ ζ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hB0 θ ζ))) hb0
    (fun θ ζ => by rw [h.sq_mul_norm_sq (hR θ ζ), hsurface]) ?_ fun θ ζ => ?_
  · have h1 (θ ζ : ℝ) : (G ψ₀ * P' / ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2 +
        G' / 𝓕.μ₀) * ‖B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))‖ ^ 2 =
          η⁻¹ * ⟪E θ ζ, B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))⟫_ℝ := by
      have h2 := h.curl_inner (φ := φ θ ζ) (hR θ ζ) (hB θ ζ) (hG' θ ζ) (hψR θ ζ) (hψZ θ ζ)
        (hGS' θ ζ)
      have h3 := congrArg
        (fun w => ⟪w, B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))⟫_ℝ) (hohm θ ζ)
      have h4 : ⟪v θ ζ ⨯ₑ₃ B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ)),
          B (cylindricalPoint (R θ ζ) (φ θ ζ) (Z θ ζ))⟫_ℝ = 0 := by
        simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
        ring
      simp only [inner_add_left, real_inner_smul_left, h4, h2, hsurface, add_zero] at h3
      have h5 := norm_ne_zero_iff.mpr (hB0 θ ζ)
      rw [h3]
      field_simp
    simp only [h1]
    rw [surfaceAverage_const_mul, hEB, mul_zero]
  · have h1 := congrArg (fun w => ⟪azimuthalUnit (φ θ ζ), w⟫_ℝ) (hohm θ ζ)
    simp only [inner_add_right, hEφ, zero_add] at h1
    rw [real_inner_smul_right] at h1
    rw [h.radialFlow_pointwise (hR θ ζ) (hB θ ζ) (hG' θ ζ) (hψR θ ζ) (hGS' θ ζ) h1, hsurface]
    ring

/-!

## C. Circular surfaces

-/

/-- The square of the field strength `B₀ / (1 + ε cos θ)` on a circular surface. -/
noncomputable def circularFieldSq (B₀ ε θ : ℝ) : ℝ := B₀ ^ 2 / (1 + ε * Real.cos θ) ^ 2

/-- The geometric factor `⟨B²⟩ ⟨1 / B²⟩ - 1` of the Pfirsch–Schlüter diffusion. The Jacobian is
proportional to `1 / B²`, as in Boozer coordinates. -/
noncomputable def geometricFactor (B₀ ε : ℝ) : ℝ :=
  surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ) (fun θ _ => circularFieldSq B₀ ε θ) *
    surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ)
      (fun θ _ => 1 / circularFieldSq B₀ ε θ) - 1

/-- The integral of `(1 + ε cos θ)²` over a period. -/
private lemma integral_sq (ε : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (1 + ε * Real.cos θ) ^ 2 = 2 * Real.pi * (1 + ε ^ 2 / 2) := by
  have h (θ : ℝ) : HasDerivAt (fun θ => θ + 2 * ε * Real.sin θ +
      ε ^ 2 / 2 * (θ + Real.sin θ * Real.cos θ)) ((1 + ε * Real.cos θ) ^ 2) θ := by
    refine (((hasDerivAt_id θ).fun_add ((Real.hasDerivAt_sin θ).const_mul (2 * ε))).fun_add
      (((hasDerivAt_id θ).fun_add ((Real.hasDerivAt_sin θ).fun_mul
        (Real.hasDerivAt_cos θ))).const_mul (ε ^ 2 / 2))).congr_deriv ?_
    linear_combination (-(ε ^ 2) / 2) * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
    ((by fun_prop : Continuous fun θ : ℝ => (1 + ε * Real.cos θ) ^ 2).intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.sin_zero]
  ring

/-- The integral of `(1 + ε cos θ)⁴` over a period. -/
private lemma integral_pow_four (ε : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (1 + ε * Real.cos θ) ^ 4 =
      2 * Real.pi * (1 + 3 * ε ^ 2 + 3 / 8 * ε ^ 4) := by
  have h (θ : ℝ) : HasDerivAt (fun θ => θ + 4 * ε * Real.sin θ +
      3 * ε ^ 2 * (θ + Real.sin θ * Real.cos θ) +
        4 * ε ^ 3 * (Real.sin θ - Real.sin θ ^ 3 / 3) +
          ε ^ 4 * (3 / 8 * (θ + Real.sin θ * Real.cos θ) + Real.sin θ * Real.cos θ ^ 3 / 4))
      ((1 + ε * Real.cos θ) ^ 4) θ := by
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h1 := (hasDerivAt_id θ).fun_add (hs.fun_mul hc)
    refine ((((hasDerivAt_id θ).fun_add (hs.const_mul (4 * ε))).fun_add
      (h1.const_mul (3 * ε ^ 2))).fun_add ((hs.fun_sub ((hs.fun_pow 3).div_const 3)).const_mul
        (4 * ε ^ 3)) |>.fun_add (((h1.const_mul (3 / 8)).fun_add
          ((hs.fun_mul (hc.fun_pow 3)).div_const 4)).const_mul (ε ^ 4))).congr_deriv ?_
    push_cast
    have h2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    linear_combination (-3 * ε ^ 2 - 4 * ε ^ 3 * Real.cos θ -
      ε ^ 4 * (3 / 8 + 3 / 4 * Real.cos θ ^ 2)) * h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
    ((by fun_prop : Continuous fun θ : ℝ => (1 + ε * Real.cos θ) ^ 4).intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.sin_zero]
  ring

/-- The average of `B²` on a circular surface. -/
lemma surfaceAverage_circularFieldSq {B₀ ε : ℝ} (hB : B₀ ≠ 0) (hε : |ε| < 1) :
    surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ) (fun θ _ => circularFieldSq B₀ ε θ) =
      B₀ ^ 2 / (1 + ε ^ 2 / 2) := by
  have hne (θ : ℝ) : 1 + ε * Real.cos θ ≠ 0 := by
    have h1 : |ε * Real.cos θ| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one θ)).trans_lt hε
    linarith [(abs_lt.mp h1).1]
  have h1 (θ : ℝ) : circularFieldSq B₀ ε θ * (1 / circularFieldSq B₀ ε θ) = 1 := by
    rw [circularFieldSq]
    have := hne θ
    field_simp
  have h2 (θ : ℝ) : 1 / circularFieldSq B₀ ε θ = 1 / B₀ ^ 2 * (1 + ε * Real.cos θ) ^ 2 := by
    rw [circularFieldSq]
    have := hne θ
    field_simp
  have hπ := Real.pi_pos
  simp only [surfaceAverage, angleIntegral, h1]
  simp only [h2, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_sq]
  field_simp
  ring

/-- The average of `1 / B²` on a circular surface. -/
lemma surfaceAverage_inv_circularFieldSq {B₀ ε : ℝ} (hB : B₀ ≠ 0) (hε : |ε| < 1) :
    surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ)
      (fun θ _ => 1 / circularFieldSq B₀ ε θ) =
      (1 + 3 * ε ^ 2 + 3 / 8 * ε ^ 4) / (B₀ ^ 2 * (1 + ε ^ 2 / 2)) := by
  have hne (θ : ℝ) : 1 + ε * Real.cos θ ≠ 0 := by
    have h1 : |ε * Real.cos θ| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one θ)).trans_lt hε
    linarith [(abs_lt.mp h1).1]
  have h2 (θ : ℝ) : 1 / circularFieldSq B₀ ε θ = 1 / B₀ ^ 2 * (1 + ε * Real.cos θ) ^ 2 := by
    rw [circularFieldSq]
    have := hne θ
    field_simp
  have h3 (θ : ℝ) : 1 / B₀ ^ 2 * (1 + ε * Real.cos θ) ^ 2 *
      (1 / B₀ ^ 2 * (1 + ε * Real.cos θ) ^ 2) = 1 / B₀ ^ 4 * (1 + ε * Real.cos θ) ^ 4 := by ring
  have hπ := Real.pi_pos
  simp only [surfaceAverage, angleIntegral, h2, h3]
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_sq, integral_pow_four]
  field_simp

/-- The geometric factor for a circular surface. It is `2 ε²` to leading order. -/
lemma geometricFactor_circular {B₀ ε : ℝ} (hB : B₀ ≠ 0) (hε : |ε| < 1) :
    geometricFactor B₀ ε = (2 * ε ^ 2 + ε ^ 4 / 8) / (1 + ε ^ 2 / 2) ^ 2 := by
  rw [geometricFactor, surfaceAverage_circularFieldSq hB hε,
    surfaceAverage_inv_circularFieldSq hB hε]
  field_simp
  ring

/-- The ratio of the resistive diffusion to the classical diffusion for a circular surface with
`F = R₀ B₀` and `|∇ψ| = R₀ B_p`, where `B_p = ε B₀ / q`, tends to `1 + 2 q²` for a small inverse
aspect ratio `ε`. -/
lemma tendsto_enhancement {B₀ R₀ : ℝ} (hB : B₀ ≠ 0) (hR : R₀ ≠ 0) (q : ℝ) :
    Tendsto (fun ε => 1 + (R₀ * B₀) ^ 2 *
      (surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ)
        (fun θ _ => 1 / circularFieldSq B₀ ε θ) -
          1 / surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ)
            (fun θ _ => circularFieldSq B₀ ε θ)) /
        ((R₀ * (ε * B₀ / q)) ^ 2 * surfaceAverage (fun θ _ => 1 / circularFieldSq B₀ ε θ)
          (fun θ _ => 1 / circularFieldSq B₀ ε θ))) (𝓝[≠] 0) (𝓝 (1 + 2 * q ^ 2)) := by
  have hlim : Tendsto (fun ε : ℝ => 1 + q ^ 2 * (2 + ε ^ 2 / 8) / (1 + 3 * ε ^ 2 + 3 / 8 * ε ^ 4))
      (𝓝[≠] 0) (𝓝 (1 + 2 * q ^ 2)) := by
    have hc : ContinuousAt (fun ε : ℝ =>
        1 + q ^ 2 * (2 + ε ^ 2 / 8) / (1 + 3 * ε ^ 2 + 3 / 8 * ε ^ 4)) 0 := by
      refine continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    convert h1 using 2
    ring
  refine hlim.congr' ?_
  have hball : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
    simpa using hε
  filter_upwards [hball, self_mem_nhdsWithin] with ε hε (hε0 : ε ≠ 0)
  rw [surfaceAverage_circularFieldSq hB hε, surfaceAverage_inv_circularFieldSq hB hε]
  have h1 : 1 + 3 * ε ^ 2 + 3 / 8 * ε ^ 4 ≠ 0 := by positivity
  field_simp
  ring

end Plasma
