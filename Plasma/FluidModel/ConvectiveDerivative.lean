/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Physlib.FluidDynamics.FluidFlow.Kinematics
public import Physlib.SpaceAndTime.Space.Derivatives.Div
public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# The convective derivative and the adiabatic law

Rates of change in the moving fluid, continuity and the adiabatic law.

## i. Overview

The rate of change of a quantity seen by an observer who moves with a fluid of velocity `u` is the
convective derivative `∂/∂t + u ⬝ ∇`. The density of a fluid without sources satisfies the equation
of continuity, by which its convective derivative is `-n ∇ ⬝ u`.

The moment equations of a fluid are closed by an assumption on the pressure. In the adiabatic law
the quantity `p / n^γ` is constant in the moving fluid. Together with the equation of continuity
this is the pressure equation `(∂/∂t + u ⬝ ∇) p + γ p ∇ ⬝ u = 0`.

## ii. Key results

- `Plasma.convectiveDeriv` : The convective derivative.
- `Plasma.materialDerivative_eq_convectiveDeriv` : It is the material derivative of Physlib.
- `Plasma.convectiveDeriv_density` : The equation of continuity in convective form.
- `Plasma.adiabatic_iff_pressure_equation` : The adiabatic law as an equation for the pressure.

## iii. Table of contents

- A. The convective derivative
- B. The equation of continuity
- C. The adiabatic law

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on the equations of gas dynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace

/-!

## A. The convective derivative

-/

/-- The convective derivative `∂g/∂t + u ⬝ ∇ g` of a function of time and space for a fluid with
velocity `u`. It depends only on the velocity. For a fluid with a density it is the material
derivative of Physlib, see `Plasma.materialDerivative_eq_convectiveDeriv`. -/
noncomputable def convectiveDeriv (u : Time → Space → EuclideanSpace ℝ (Fin 3))
    (g : Time → Space → ℝ) (t : Time) (x : Space) : ℝ :=
  ∂ₜ (fun t => g t x) t + ∑ j, u t x j * ∂[j] (g t) x

variable {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {g h : Time → Space → ℝ} {t : Time}
  {x : Space}

/-- The material derivative of Physlib is the convective derivative for the velocity of the
fluid. -/
lemma materialDerivative_eq_convectiveDeriv (fluid : FluidDynamics.FluidFlow 3)
    (g : Time → Space → ℝ) :
    FluidDynamics.FluidFlow.materialDerivative 3 fluid g = convectiveDeriv fluid.velocity g := by
  funext t x
  rw [FluidDynamics.FluidFlow.materialDerivative, convectiveDeriv, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Space.grad_apply]
  exact mul_comm _ _

/-- The product rule for the convective derivative. -/
lemma convectiveDeriv_mul (hgt : DifferentiableAt ℝ (fun t => g t x) t)
    (hgx : DifferentiableAt ℝ (g t) x) (hht : DifferentiableAt ℝ (fun t => h t x) t)
    (hhx : DifferentiableAt ℝ (h t) x) :
    convectiveDeriv u (fun t x => g t x * h t x) t x =
      g t x * convectiveDeriv u h t x + h t x * convectiveDeriv u g t x := by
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
  simp only [convectiveDeriv, h1, h2, Fin.sum_univ_three]
  ring

/-- The chain rule for the convective derivative. -/
lemma convectiveDeriv_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g t x))
    (hgt : DifferentiableAt ℝ (fun t => g t x) t) (hgx : DifferentiableAt ℝ (g t) x) :
    convectiveDeriv u (fun t x => φ (g t x)) t x = φ' * convectiveDeriv u g t x := by
  have h1 : ∂ₜ (fun t => φ (g t x)) t = φ' * ∂ₜ (fun t => g t x) t := by
    simp only [Time.deriv_eq]
    exact congrArg (fun A => A 1)
      (hφ.comp_hasFDerivAt (f := fun t => g t x) t hgt.hasFDerivAt).fderiv
  have h2 (j : Fin 3) : ∂[j] (fun x => φ (g t x)) x = φ' * ∂[j] (g t) x := by
    simp only [Space.deriv_eq]
    exact congrArg (fun A => A (basis j)) (hφ.comp_hasFDerivAt x hgx.hasFDerivAt).fderiv
  simp only [convectiveDeriv, h1, h2, Fin.sum_univ_three]
  ring

/-!

## B. The equation of continuity

-/

variable {n p : Time → Space → ℝ}

/-- The divergence of `n u`. -/
lemma div_smul_velocity (hn : DifferentiableAt ℝ (n t) x) (hu : DifferentiableAt ℝ (u t) x) :
    (∇ ⬝ fun x => n t x • u t x) x =
      n t x * (∇ ⬝ u t) x + ∑ j, u t x j * ∂[j] (n t) x := by
  have h (j : Fin 3) : ∂[j] (fun x => (n t x • u t x) j) x =
      n t x * ∂[j] (fun x => u t x j) x + u t x j * ∂[j] (n t) x := by
    have huj : DifferentiableAt ℝ (fun x => u t x j) x := by fun_prop
    simp only [PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_mul hn huj]
    rfl
  simp only [Space.div, h, Finset.sum_add_distrib, Finset.mul_sum]

/-- The equation of continuity `∂n/∂t + ∇ ⬝ (n u) = 0` in convective form. -/
lemma convectiveDeriv_density (hn : DifferentiableAt ℝ (n t) x)
    (hu : DifferentiableAt ℝ (u t) x)
    (hc : ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0) :
    convectiveDeriv u n t x = -(n t x * (∇ ⬝ u t) x) := by
  rw [div_smul_velocity hn hu] at hc
  rw [convectiveDeriv]
  linarith

/-- The balance of a quantity with the amount `w` per particle. In a fluid that satisfies the
equation of continuity, `∂(n w)/∂t + ∇ ⬝ (n w u)` is `n` times the convective derivative of `w`. -/
lemma deriv_time_mul_add_sum_deriv {w : Time → Space → ℝ}
    (hnt : DifferentiableAt ℝ (fun t => n t x) t) (hn : DifferentiableAt ℝ (n t) x)
    (hwt : DifferentiableAt ℝ (fun t => w t x) t) (hw : DifferentiableAt ℝ (w t) x)
    (hu : DifferentiableAt ℝ (u t) x)
    (hc : ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0) :
    ∂ₜ (fun t => n t x * w t x) t + ∑ j, ∂[j] (fun x => n t x * w t x * u t x j) x =
      n t x * convectiveDeriv u w t x := by
  have h1 : ∂ₜ (fun t => n t x * w t x) t =
      n t x * ∂ₜ (fun t => w t x) t + w t x * ∂ₜ (fun t => n t x) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul hnt hwt]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => n t x * w t x * u t x j) x =
      n t x * w t x * ∂[j] (fun x => u t x j) x + u t x j * (n t x * ∂[j] (w t) x +
        w t x * ∂[j] (n t) x) := by
    have huj : DifferentiableAt ℝ (fun x => u t x j) x := by fun_prop
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul (hn.fun_mul hw) huj, fderiv_fun_mul hn hw]
    rfl
  rw [div_smul_velocity hn hu] at hc
  simp only [Space.div, Fin.sum_univ_three] at hc
  simp only [h1, h2, convectiveDeriv, Fin.sum_univ_three]
  linear_combination w t x * hc

/-!

## C. The adiabatic law

-/

/-- The adiabatic law as an equation for the pressure. In a fluid that satisfies the equation of
continuity the quantity `p / n^γ` is constant in the moving fluid if and only if the pressure
satisfies `(∂/∂t + u ⬝ ∇) p + γ p ∇ ⬝ u = 0`. -/
lemma adiabatic_iff_pressure_equation {γ : ℝ} (hn0 : 0 < n t x)
    (hnt : DifferentiableAt ℝ (fun t => n t x) t) (hnx : DifferentiableAt ℝ (n t) x)
    (hpt : DifferentiableAt ℝ (fun t => p t x) t) (hpx : DifferentiableAt ℝ (p t) x)
    (hu : DifferentiableAt ℝ (u t) x)
    (hc : ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0) :
    convectiveDeriv u (fun t x => p t x * n t x ^ (-γ)) t x = 0 ↔
      convectiveDeriv u p t x + γ * p t x * (∇ ⬝ u t) x = 0 := by
  have hφ : HasDerivAt (fun y : ℝ => y ^ (-γ)) (-γ * n t x ^ (-γ - 1)) (n t x) :=
    Real.hasDerivAt_rpow_const (Or.inl hn0.ne')
  have hpow : n t x ^ (-γ - 1) * n t x = n t x ^ (-γ) := by
    rw [← Real.rpow_add_one hn0.ne', sub_add_cancel]
  have h := convectiveDeriv_mul (u := u) (g := p) (h := fun t x => n t x ^ (-γ)) hpt hpx
    (hφ.differentiableAt.comp (f := fun t => n t x) t hnt) (hφ.differentiableAt.comp x hnx)
  have h' : convectiveDeriv u (fun t x => p t x * n t x ^ (-γ)) t x =
      n t x ^ (-γ) * (convectiveDeriv u p t x + γ * p t x * (∇ ⬝ u t) x) := by
    rw [h, convectiveDeriv_comp hφ hnt hnx, convectiveDeriv_density hnx hu hc, ← hpow]
    ring
  rw [h', mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hn0 _).ne']

end Plasma
