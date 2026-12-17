/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Physlib.FluidDynamics.FluidFlow.Continuity
public import Physlib.FluidDynamics.FluidFlow.Kinematics
/-!

# The material derivative and the adiabatic law

Rules for the material derivative, continuity in convective form and the adiabatic law.

## i. Overview

The rate of change of a quantity `g` seen by an observer who moves with a fluid of velocity `u`
is the material derivative `D_t g = ∂g/∂t + u ⬝ ∇ g`. It obeys the product rule and the chain rule
of ordinary derivatives. For a fluid that satisfies the equation of continuity
`∂ρ/∂t + ∇ ⬝ (ρ u) = 0`, the material derivative of the density is `-ρ ∇ ⬝ u`, and the
conservative form `∂(ρ w)/∂t + ∇ ⬝ (ρ w u)` of the balance of a quantity with the amount `w` per
unit mass is `ρ D_t w`.

The moment equations of a fluid are closed by an assumption on the pressure `p`. In the
adiabatic law the quantity `p / ρ^γ` is constant in the moving fluid, where `γ` is the adiabatic
exponent. Together with the equation of continuity this is the pressure equation
`D_t p + γ p ∇ ⬝ u = 0`.

All statements are pointwise and assume the differentiability that they need at the point.

## ii. Key results

- `FluidDynamics.FluidFlow.materialDerivative_apply` : The material derivative as a sum over the
  coordinates.
- `FluidDynamics.FluidFlow.materialDerivative_mul`,
  `FluidDynamics.FluidFlow.materialDerivative_comp` : The product rule and the chain rule.
- `FluidDynamics.FluidFlow.materialDerivative_rho` : The equation of continuity in convective form.
- `FluidDynamics.FluidFlow.deriv_rho_mul_add_sum_deriv` : The balance of a quantity carried by the
  fluid.
- `FluidDynamics.FluidFlow.adiabatic_iff_pressure_equation` : The adiabatic law as an equation for
  the pressure.

## iii. Table of contents

- A. The material derivative
- B. The equation of continuity
- C. The adiabatic law

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on the equations of gas dynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace FluidDynamics

namespace FluidFlow

open Time Space InnerProductSpace

/-!

## A. The material derivative

-/

variable (fluid : FluidFlow 3) {g h : Time → Space → ℝ} {t : Time} {x : Space}

/-- The material derivative `∂g/∂t + ∑ u_j ∂g/∂x_j` written as a sum over the coordinates. -/
lemma materialDerivative_apply (g : Time → Space → ℝ) (t : Time) (x : Space) :
    materialDerivative 3 fluid g t x =
      ∂ₜ (fun t => g t x) t + ∑ j, fluid.velocity t x j * ∂[j] (g t) x := by
  rw [materialDerivative, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Space.grad_apply]
  exact mul_comm _ _

variable {fluid}

/-- The product rule for the material derivative. -/
lemma materialDerivative_mul (hgt : DifferentiableAt ℝ (fun t => g t x) t)
    (hgx : DifferentiableAt ℝ (g t) x) (hht : DifferentiableAt ℝ (fun t => h t x) t)
    (hhx : DifferentiableAt ℝ (h t) x) :
    materialDerivative 3 fluid (fun t x => g t x * h t x) t x =
      g t x * materialDerivative 3 fluid h t x + h t x * materialDerivative 3 fluid g t x := by
  have h1 : ∂ₜ (fun t => g t x * h t x) t =
      g t x * ∂ₜ (fun t => h t x) t + h t x * ∂ₜ (fun t => g t x) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul hgt hht]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => g t x * h t x) x =
      g t x * ∂[j] (h t) x + h t x * ∂[j] (g t) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul hgx hhx]
    rfl
  simp only [materialDerivative_apply, h1, h2, Fin.sum_univ_three]
  ring

/-- The chain rule for the material derivative. -/
lemma materialDerivative_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g t x))
    (hgt : DifferentiableAt ℝ (fun t => g t x) t) (hgx : DifferentiableAt ℝ (g t) x) :
    materialDerivative 3 fluid (fun t x => φ (g t x)) t x =
      φ' * materialDerivative 3 fluid g t x := by
  have h1 : ∂ₜ (fun t => φ (g t x)) t = φ' * ∂ₜ (fun t => g t x) t := by
    simp only [Time.deriv_eq]
    exact congrArg (fun A => A 1)
      (hφ.comp_hasFDerivAt (f := fun t => g t x) t hgt.hasFDerivAt).fderiv
  have h2 (j : Fin 3) : ∂[j] (fun x => φ (g t x)) x = φ' * ∂[j] (g t) x := by
    simp only [Space.deriv_eq]
    exact congrArg (fun A => A (basis j)) (hφ.comp_hasFDerivAt x hgx.hasFDerivAt).fderiv
  simp only [materialDerivative_apply, h1, h2, Fin.sum_univ_three]
  ring

/-!

## B. The equation of continuity

-/

/-- The divergence `∇ ⬝ (n u) = n ∇ ⬝ u + u ⬝ ∇ n` of the product of a scalar field `n` and the
velocity. -/
lemma div_smul_velocity {n : Time → Space → ℝ} (hn : DifferentiableAt ℝ (n t) x)
    (hu : DifferentiableAt ℝ (fluid.velocity t) x) :
    (∇ ⬝ fun x => n t x • fluid.velocity t x) x =
      n t x * (∇ ⬝ fluid.velocity t) x + ∑ j, fluid.velocity t x j * ∂[j] (n t) x := by
  have h (j : Fin 3) : ∂[j] (fun x => (n t x • fluid.velocity t x) j) x =
      n t x * ∂[j] (fun x => fluid.velocity t x j) x + fluid.velocity t x j * ∂[j] (n t) x := by
    have huj : DifferentiableAt ℝ (fun x => fluid.velocity t x j) x := by fun_prop
    simp only [PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_mul hn huj]
    rfl
  simp only [Space.div, h, Finset.sum_add_distrib, Finset.mul_sum]

/-- The equation of continuity in convective form: where `∂ρ/∂t + ∇ ⬝ (ρ u)` vanishes, the
material derivative of the density is `-ρ ∇ ⬝ u`. -/
lemma materialDerivative_rho (hρ : DifferentiableAt ℝ (fluid.rho t) x)
    (hu : DifferentiableAt ℝ (fluid.velocity t) x) (hc : continuityResidual 3 fluid t x = 0) :
    materialDerivative 3 fluid fluid.rho t x = -(fluid.rho t x * (∇ ⬝ fluid.velocity t) x) := by
  rw [continuityResidual, div_smul_velocity hρ hu] at hc
  rw [materialDerivative_apply]
  linarith

/-- The balance of a quantity with the amount `w` per unit mass. Where the fluid satisfies the
equation of continuity, `∂(ρ w)/∂t + ∇ ⬝ (ρ w u)` is `ρ` times the material derivative of `w`. -/
lemma deriv_rho_mul_add_sum_deriv {w : Time → Space → ℝ}
    (hρt : DifferentiableAt ℝ (fun t => fluid.rho t x) t)
    (hρ : DifferentiableAt ℝ (fluid.rho t) x) (hwt : DifferentiableAt ℝ (fun t => w t x) t)
    (hw : DifferentiableAt ℝ (w t) x) (hu : DifferentiableAt ℝ (fluid.velocity t) x)
    (hc : continuityResidual 3 fluid t x = 0) :
    ∂ₜ (fun t => fluid.rho t x * w t x) t +
        ∑ j, ∂[j] (fun x => fluid.rho t x * w t x * fluid.velocity t x j) x =
      fluid.rho t x * materialDerivative 3 fluid w t x := by
  have h1 : ∂ₜ (fun t => fluid.rho t x * w t x) t =
      fluid.rho t x * ∂ₜ (fun t => w t x) t + w t x * ∂ₜ (fun t => fluid.rho t x) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul hρt hwt]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => fluid.rho t x * w t x * fluid.velocity t x j) x =
      fluid.rho t x * w t x * ∂[j] (fun x => fluid.velocity t x j) x +
        fluid.velocity t x j * (fluid.rho t x * ∂[j] (w t) x + w t x * ∂[j] (fluid.rho t) x) := by
    have huj : DifferentiableAt ℝ (fun x => fluid.velocity t x j) x := by fun_prop
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul (hρ.fun_mul hw) huj, fderiv_fun_mul hρ hw]
    rfl
  rw [continuityResidual, div_smul_velocity hρ hu] at hc
  simp only [Space.div, Fin.sum_univ_three] at hc
  simp only [h1, h2, materialDerivative_apply, Fin.sum_univ_three]
  linear_combination w t x * hc

/-!

## C. The adiabatic law

-/

/-- The adiabatic law as an equation for the pressure. Where the fluid satisfies the equation of
continuity, the quantity `p / ρ^γ` is constant in the moving fluid if and only if the pressure
satisfies `D_t p + γ p ∇ ⬝ u = 0`. -/
lemma adiabatic_iff_pressure_equation {p : Time → Space → ℝ} {γ : ℝ} (hρ0 : 0 < fluid.rho t x)
    (hρt : DifferentiableAt ℝ (fun t => fluid.rho t x) t)
    (hρx : DifferentiableAt ℝ (fluid.rho t) x) (hpt : DifferentiableAt ℝ (fun t => p t x) t)
    (hpx : DifferentiableAt ℝ (p t) x) (hu : DifferentiableAt ℝ (fluid.velocity t) x)
    (hc : continuityResidual 3 fluid t x = 0) :
    materialDerivative 3 fluid (fun t x => p t x * fluid.rho t x ^ (-γ)) t x = 0 ↔
      materialDerivative 3 fluid p t x + γ * p t x * (∇ ⬝ fluid.velocity t) x = 0 := by
  have hφ : HasDerivAt (fun y : ℝ => y ^ (-γ)) (-γ * fluid.rho t x ^ (-γ - 1)) (fluid.rho t x) :=
    Real.hasDerivAt_rpow_const (Or.inl hρ0.ne')
  have hpow : fluid.rho t x ^ (-γ - 1) * fluid.rho t x = fluid.rho t x ^ (-γ) := by
    rw [← Real.rpow_add_one hρ0.ne', sub_add_cancel]
  have h := materialDerivative_mul (fluid := fluid) (g := p)
    (h := fun t x => fluid.rho t x ^ (-γ)) hpt hpx
    (hφ.differentiableAt.comp (f := fun t => fluid.rho t x) t hρt)
    (hφ.differentiableAt.comp x hρx)
  have h' : materialDerivative 3 fluid (fun t x => p t x * fluid.rho t x ^ (-γ)) t x =
      fluid.rho t x ^ (-γ) *
        (materialDerivative 3 fluid p t x + γ * p t x * (∇ ⬝ fluid.velocity t) x) := by
    rw [h, materialDerivative_comp hφ hρt hρx, materialDerivative_rho hρx hu hc, ← hpow]
    ring
  rw [h', mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hρ0 _).ne']

end FluidFlow

end FluidDynamics
