/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import Alpha.SpaceAndTime.Space.Cylindrical
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The Grad–Shafranov equation

The equation for the poloidal flux of an axisymmetric equilibrium.

## i. Overview

An axisymmetric magnetic field is determined by the poloidal flux `ψ(R, Z)` and the function
`F(R, Z) = R B_φ`, `B = (∇ψ ⨯ e_φ + F e_φ) / R`. Its components in cylindrical coordinates are
`-ψ_Z / R`, `F / R` and `ψ_R / R`. The curl contains the operator
`Δ*ψ = R ∂_R (ψ_R / R) + ψ_ZZ`.

In equilibrium the pressure `p` and `F` are functions of `ψ`. The magnetic force and the pressure
gradient then are both parallel to `∇ψ`, and the balance of forces becomes the Grad–Shafranov
equation `Δ*ψ = -μ₀ R² p'(ψ) - F(ψ) F'(ψ)`. It holds at each point with `∇ψ ≠ 0`. Conversely a
solution of the equation is an equilibrium.

If `p` and `F²` are linear functions of `ψ`, then the equation is linear with the source
`c₁ R² + c₂`. It has the polynomial solutions of Solov'ev.

## ii. Key results

- `Plasma.gradShafranovOperator` : The operator `Δ*`.
- `Plasma.IsAxisymmetricField` : The field with given `ψ` and `F`.
- `Plasma.IsAxisymmetricField.curl_eq`, `Plasma.IsAxisymmetricField.div_eq_zero` : Its curl and
  divergence.
- `Plasma.IsAxisymmetricField.force_residual` : The sum of the forces in terms of `Δ*ψ`.
- `Plasma.IsAxisymmetricField.force_balance_iff` : The Grad–Shafranov equation.
- `Plasma.solovev_gradShafranov` : The Solov'ev solutions.

## iii. Table of contents

- A. The operator
- B. Axisymmetric fields
- C. The Grad–Shafranov equation
- D. The Solov'ev solutions

## iv. References

* H. Grad and H. Rubin, Hydromagnetic equilibria and force-free fields. [ref: grad_rubin_1958]
* V. D. Shafranov, On magnetohydrodynamical equilibrium configurations. [ref: shafranov_1958]
* L. S. Solov'ev, The theory of hydromagnetic stability of toroidal plasma configurations.
  [ref: solovev_1968]
-/

@[expose] public section

namespace Plasma

open Electromagnetism InnerProductSpace Matrix Space

/-!

## A. The operator

-/

/-- The operator `Δ*ψ = R ∂_R (R⁻¹ ∂_R ψ) + ∂_Z² ψ` on functions of `R` and `Z`. -/
noncomputable def gradShafranovOperator (ψ : ℝ → ℝ → ℝ) (R Z : ℝ) : ℝ :=
  R * deriv (fun r => deriv (fun r => ψ r Z) r / r) R + deriv (deriv (ψ R)) Z

/-!

## B. Axisymmetric fields

-/

/-- The magnetic field `B` has the poloidal flux function `ψ` and the toroidal field function
`F = R B_φ`, that is `B = (∇ψ ⨯ e_φ + F e_φ) / R`. -/
def IsAxisymmetricField (B : Space → EuclideanSpace ℝ (Fin 3)) (ψ F : ℝ → ℝ → ℝ) : Prop :=
  ∀ R φ Z, 0 < R → B (cylindricalPoint R φ Z) = (-(deriv (ψ R) Z / R)) • radialUnit φ +
    (F R Z / R) • azimuthalUnit φ + (deriv (fun r => ψ r Z) R / R) • axialUnit

namespace IsAxisymmetricField

variable {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F : ℝ → ℝ → ℝ} {R φ Z : ℝ}

/-- The components of an axisymmetric field are `-ψ_Z / R`, `F / R` and `ψ_R / R`. -/
private lemma components (h : IsAxisymmetricField B ψ F) (hR : 0 < R) (φ Z : ℝ) :
    radialComponent B R φ Z = -(deriv (ψ R) Z / R) ∧ azimuthalComponent B R φ Z = F R Z / R ∧
      axialComponent B R φ Z = deriv (fun r => ψ r Z) R / R := by
  have h0 := Real.sin_sq_add_cos_sq φ
  simp only [radialComponent, azimuthalComponent, axialComponent, h R φ Z hR, inner_eq_three]
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.isValue, Matrix.cons_val]
  refine ⟨?_, ?_, by ring⟩
  · linear_combination (-(deriv (ψ R) Z / R)) * h0
  · linear_combination F R Z / R * h0

/-- The curl of an axisymmetric field, `∇ ⨯ B = (∇F ⨯ e_φ - Δ*ψ e_φ) / R`. -/
lemma curl_eq (h : IsAxisymmetricField B ψ F) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hF : DifferentiableAt ℝ (fun r => F r Z) R) :
    (∇ ⨯ B) (cylindricalPoint R φ Z) = (-(deriv (F R) Z / R)) • radialUnit φ +
      (-(gradShafranovOperator ψ R Z / R)) • azimuthalUnit φ +
        (deriv (fun r => F r Z) R / R) • axialUnit := by
  have hev : ∀ᶠ r in nhds R, 0 < r := lt_mem_nhds hR
  have h1 : (fun r => axialComponent B r φ Z) =ᶠ[nhds R] fun r => deriv (fun r => ψ r Z) r / r :=
    hev.mono fun r hr => (h.components hr φ Z).2.2
  have h2 : (fun r => azimuthalComponent B r φ Z) =ᶠ[nhds R] fun r => F r Z / r :=
    hev.mono fun r hr => (h.components hr φ Z).2.1
  have h3 : deriv (fun r => F r Z / r) R = (deriv (fun r => F r Z) R * R - F R Z) / R ^ 2 := by
    simpa using (hF.hasDerivAt.fun_div (hasDerivAt_id R) hR.ne').deriv
  rw [curl_cylindrical hR.ne' hB, h1.deriv_eq, h2.deriv_eq, h3]
  simp only [fun φ Z => (h.components hR φ Z).1, fun φ Z => (h.components hR φ Z).2.1,
    fun φ Z => (h.components hR φ Z).2.2, _root_.deriv_const, mul_zero, sub_zero, zero_sub,
    deriv.fun_neg,
    deriv_div_const]
  have hR' := hR.ne'
  have h4 : -(deriv (deriv (ψ R)) Z / R) - deriv (fun r => deriv (fun r => ψ r Z) r / r) R =
      -(gradShafranovOperator ψ R Z / R) := by
    unfold gradShafranovOperator
    field_simp
    ring
  have h5 : (deriv (fun r => F r Z) R * R - F R Z) / R ^ 2 + F R Z / R / R =
      deriv (fun r => F r Z) R / R := by
    field_simp
    ring
  rw [h4, h5]

/-- An axisymmetric field that is represented by a flux function with continuous second derivatives
has no divergence. -/
lemma div_eq_zero (h : IsAxisymmetricField B ψ F) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    (∇ ⬝ B) (cylindricalPoint R φ Z) = 0 := by
  have h1 : (fun r => radialComponent B r φ Z) =ᶠ[nhds R] fun r => -(deriv (ψ r) Z / r) :=
    (lt_mem_nhds hR).mono fun r hr => (h.components hr φ Z).1
  have hd : DifferentiableAt ℝ (fun r => deriv (ψ r) Z) R :=
    (hasDerivAt_fst_of_uncurry ((contDiff_deriv_snd (n := 1) (by simpa using! hψ)).differentiable
      one_ne_zero) R Z).differentiableAt
  have h2 : deriv (fun r => -(deriv (ψ r) Z / r)) R =
      -((deriv (fun r => deriv (ψ r) Z) R * R - deriv (ψ R) Z) / R ^ 2) := by
    simpa using (hd.hasDerivAt.fun_div (hasDerivAt_id R) hR.ne').fun_neg.deriv
  rw [div_cylindrical hR.ne' hB, h1.deriv_eq, h2]
  simp only [fun φ Z => (h.components hR φ Z).1, fun φ Z => (h.components hR φ Z).2.1,
    fun φ Z => (h.components hR φ Z).2.2, _root_.deriv_const, mul_zero, add_zero, deriv_div_const]
  rw [deriv_deriv_comm_of_contDiff hψ]
  have hR' := hR.ne'
  field_simp
  ring

/-!

## C. The Grad–Shafranov equation

-/

/-- If `F = G(ψ)` and the pressure is `P(ψ)`, then the difference of the magnetic force and the
pressure gradient is a multiple of `∇ψ`. The factor contains the residual of the Grad–Shafranov
equation. -/
lemma force_residual {p : Space → ℝ} {P G : ℝ → ℝ} {P' G' : ℝ} (μ₀ : ℝ)
    (h : IsAxisymmetricField B ψ fun R Z => G (ψ R Z)) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hp : DifferentiableAt ℝ p (cylindricalPoint R φ Z))
    (hpP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P (ψ R Z))
    (hP : HasDerivAt P P' (ψ R Z)) (hG : HasDerivAt G G' (ψ R Z))
    (hψR : DifferentiableAt ℝ (fun r => ψ r Z) R) (hψZ : DifferentiableAt ℝ (ψ R) Z) :
    (∇ ⨯ B) (cylindricalPoint R φ Z) ⨯ₑ₃ B (cylindricalPoint R φ Z) -
        μ₀ • (∇ p) (cylindricalPoint R φ Z) =
      (-((gradShafranovOperator ψ R Z + μ₀ * R ^ 2 * P' + G (ψ R Z) * G') / R ^ 2)) •
        (deriv (fun r => ψ r Z) R • radialUnit φ + deriv (ψ R) Z • axialUnit) := by
  have h0 := Real.sin_sq_add_cos_sq φ
  have hGR : HasDerivAt (fun r => G (ψ r Z)) (G' * deriv (fun r => ψ r Z) R) R :=
    hG.comp (h := fun r => ψ r Z) R hψR.hasDerivAt
  have hGZ : HasDerivAt (fun z => G (ψ R z)) (G' * deriv (ψ R) Z) Z :=
    hG.comp (h := ψ R) Z hψZ.hasDerivAt
  have hPR : deriv (fun r => p (cylindricalPoint r φ Z)) R = P' * deriv (fun r => ψ r Z) R := by
    have hev : (fun r => p (cylindricalPoint r φ Z)) =ᶠ[nhds R] fun r => P (ψ r Z) :=
      (lt_mem_nhds hR).mono fun r hr => hpP r φ Z hr
    rw [hev.deriv_eq]
    exact (hP.comp (h := fun r => ψ r Z) R hψR.hasDerivAt).deriv
  have hPZ : deriv (fun z => p (cylindricalPoint R φ z)) Z = P' * deriv (ψ R) Z := by
    simp only [fun z => hpP R φ z hR]
    exact (hP.comp (h := ψ R) Z hψZ.hasDerivAt).deriv
  have hR' := hR.ne'
  rw [h.curl_eq hR hB hGR.differentiableAt, h R φ Z hR, hGR.deriv, hGZ.deriv,
    grad_cylindrical hR' hp, hPR, hPZ]
  simp only [fun φ => hpP R φ Z hR, _root_.deriv_const, mul_zero, zero_smul, add_zero]
  generalize gradShafranovOperator ψ R Z = D
  generalize deriv (fun r => ψ r Z) R = a
  generalize deriv (ψ R) Z = b
  generalize G (ψ R Z) = g
  apply ext_three <;>
  simp only [PiLp.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val] <;>
  field_simp
  · ring
  · ring
  · linear_combination (-(D * b) - g * G' * b) * h0

/-- The magnetic force balances the pressure gradient at a point with `∇ψ ≠ 0` if and only if the
Grad–Shafranov equation holds there. -/
theorem force_balance_iff {p : Space → ℝ} {P G : ℝ → ℝ} {P' G' : ℝ} (μ₀ : ℝ)
    (h : IsAxisymmetricField B ψ fun R Z => G (ψ R Z)) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hp : DifferentiableAt ℝ p (cylindricalPoint R φ Z))
    (hpP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P (ψ R Z))
    (hP : HasDerivAt P P' (ψ R Z)) (hG : HasDerivAt G G' (ψ R Z))
    (hψR : DifferentiableAt ℝ (fun r => ψ r Z) R) (hψZ : DifferentiableAt ℝ (ψ R) Z)
    (hreg : deriv (fun r => ψ r Z) R ≠ 0 ∨ deriv (ψ R) Z ≠ 0) :
    (∇ ⨯ B) (cylindricalPoint R φ Z) ⨯ₑ₃ B (cylindricalPoint R φ Z) =
        μ₀ • (∇ p) (cylindricalPoint R φ Z) ↔
      gradShafranovOperator ψ R Z = -(μ₀ * R ^ 2 * P') - G (ψ R Z) * G' := by
  have h0 := Real.sin_sq_add_cos_sq φ
  have hne : deriv (fun r => ψ r Z) R • radialUnit φ + deriv (ψ R) Z • axialUnit ≠ 0 := by
    intro hz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hz
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hz
    simp only [radialUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val, PiLp.zero_apply, mul_zero, add_zero, mul_one, zero_add] at h1 h2 h3
    refine hreg.elim (fun h4 => h4 ?_) fun h4 => h4 h3
    linear_combination Real.cos φ * h1 + Real.sin φ * h2 - deriv (fun r => ψ r Z) R * h0
  rw [← sub_eq_zero, h.force_residual μ₀ hR hB hp hpP hP hG hψR hψZ, smul_eq_zero,
    or_iff_left hne, neg_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hR.ne')]
  constructor <;> intro h5 <;> linarith

end IsAxisymmetricField

/-!

## D. The Solov'ev solutions

-/

/-- The polynomial `c₁ R⁴ / 8 + c₂ Z² / 2 + c₃ + c₄ R² + c₅ (R⁴ - 4 R² Z²)`. The terms with `c₃`,
`c₄` and `c₅` are solutions of `Δ*ψ = 0`. -/
noncomputable def solovevFlux (c₁ c₂ c₃ c₄ c₅ R Z : ℝ) : ℝ :=
  c₁ * R ^ 4 / 8 + c₂ * Z ^ 2 / 2 + c₃ + c₄ * R ^ 2 + c₅ * (R ^ 4 - 4 * R ^ 2 * Z ^ 2)

/-- The operator `Δ*` applied to the Solov'ev polynomial gives `c₁ R² + c₂`. -/
lemma gradShafranovOperator_solovevFlux (c₁ c₂ c₃ c₄ c₅ : ℝ) {R : ℝ} (hR : R ≠ 0) (Z : ℝ) :
    gradShafranovOperator (solovevFlux c₁ c₂ c₃ c₄ c₅) R Z = c₁ * R ^ 2 + c₂ := by
  have h1 (r : ℝ) : deriv (fun r => solovevFlux c₁ c₂ c₃ c₄ c₅ r Z) r =
      c₁ * r ^ 3 / 2 + 2 * c₄ * r + c₅ * (4 * r ^ 3 - 8 * r * Z ^ 2) := by
    refine HasDerivAt.deriv ?_
    have h2 := hasDerivAt_pow 2 r
    have h4 := hasDerivAt_pow 4 r
    refine (((((h4.const_mul c₁).div_const 8).add_const (c₂ * Z ^ 2 / 2)).add_const c₃).fun_add
      (h2.const_mul c₄) |>.fun_add ((h4.fun_sub ((h2.const_mul 4).mul_const (Z ^ 2))).const_mul
        c₅)).congr_deriv ?_
    push_cast
    ring
  have h3 (z : ℝ) : deriv (solovevFlux c₁ c₂ c₃ c₄ c₅ R) z = c₂ * z - 8 * c₅ * R ^ 2 * z := by
    refine HasDerivAt.deriv ?_
    have h2 := hasDerivAt_pow 2 z
    refine ((((h2.const_mul c₂).div_const 2).const_add (c₁ * R ^ 4 / 8)).add_const c₃
      |>.add_const (c₄ * R ^ 2) |>.fun_add
        (((h2.const_mul (4 * R ^ 2)).const_sub (R ^ 4)).const_mul c₅)).congr_deriv ?_
    push_cast
    ring
  have h5 : deriv (fun r => deriv (fun r => solovevFlux c₁ c₂ c₃ c₄ c₅ r Z) r / r) R =
      c₁ * R + 8 * c₅ * R := by
    have hev : (fun r => deriv (fun r => solovevFlux c₁ c₂ c₃ c₄ c₅ r Z) r / r) =ᶠ[nhds R]
        fun r => c₁ * r ^ 2 / 2 + 2 * c₄ + c₅ * (4 * r ^ 2 - 8 * Z ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hR] with r hr
      rw [h1]
      field_simp
    rw [hev.deriv_eq]
    refine HasDerivAt.deriv ?_
    have h2 := hasDerivAt_pow 2 R
    refine ((((h2.const_mul c₁).div_const 2).add_const (2 * c₄)).fun_add
      (((h2.const_mul 4).sub_const (8 * Z ^ 2)).const_mul c₅)).congr_deriv ?_
    push_cast
    ring
  have h6 : deriv (deriv (solovevFlux c₁ c₂ c₃ c₄ c₅ R)) Z = c₂ - 8 * c₅ * R ^ 2 := by
    rw [funext h3]
    refine HasDerivAt.deriv ?_
    refine (((hasDerivAt_id Z).const_mul c₂).fun_sub
      ((hasDerivAt_id Z).const_mul (8 * c₅ * R ^ 2))).congr_deriv ?_
    ring
  rw [gradShafranovOperator, h5, h6]
  ring

/-- The Solov'ev polynomial satisfies the Grad–Shafranov equation for the pressure
`p₀ - c₁ ψ / μ₀` and the toroidal field function `√(g₀ - 2 c₂ ψ)`, where the argument of the root is
positive. -/
lemma solovev_gradShafranov {μ₀ c₁ c₂ c₃ c₄ c₅ p₀ g₀ R Z : ℝ} (hμ : μ₀ ≠ 0) (hR : R ≠ 0)
    (hg : 0 < g₀ - 2 * c₂ * solovevFlux c₁ c₂ c₃ c₄ c₅ R Z) :
    gradShafranovOperator (solovevFlux c₁ c₂ c₃ c₄ c₅) R Z =
      -(μ₀ * R ^ 2 * deriv (fun ψ => p₀ - c₁ * ψ / μ₀) (solovevFlux c₁ c₂ c₃ c₄ c₅ R Z)) -
        √(g₀ - 2 * c₂ * solovevFlux c₁ c₂ c₃ c₄ c₅ R Z) *
          deriv (fun ψ => √(g₀ - 2 * c₂ * ψ)) (solovevFlux c₁ c₂ c₃ c₄ c₅ R Z) := by
  set ψ₀ := solovevFlux c₁ c₂ c₃ c₄ c₅ R Z
  have h1 : HasDerivAt (fun ψ => p₀ - c₁ * ψ / μ₀) (-(c₁ / μ₀)) ψ₀ := by
    simpa using (((hasDerivAt_id ψ₀).const_mul c₁).div_const μ₀).const_sub p₀
  have h2 : HasDerivAt (fun ψ => √(g₀ - 2 * c₂ * ψ))
      (-(2 * c₂) / (2 * √(g₀ - 2 * c₂ * ψ₀))) ψ₀ := by
    have h3 : HasDerivAt (fun ψ => g₀ - 2 * c₂ * ψ) (-(2 * c₂)) ψ₀ := by
      simpa using ((hasDerivAt_id ψ₀).const_mul (2 * c₂)).const_sub g₀
    exact h3.sqrt hg.ne'
  have hs := (Real.sqrt_pos.mpr hg).ne'
  rw [gradShafranovOperator_solovevFlux _ _ _ _ _ hR, h1.deriv, h2.deriv]
  generalize √(g₀ - 2 * c₂ * ψ₀) = w at hs
  field_simp
  ring

end Plasma
