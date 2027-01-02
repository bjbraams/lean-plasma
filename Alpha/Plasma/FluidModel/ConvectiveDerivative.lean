/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.FluidDynamics.FluidFlow.AdiabaticLaw
public import Physlib.SpaceAndTime.Space.Derivatives.Div
public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# The convective derivative

The material derivative for a velocity field alone, with continuity and the adiabatic law.

## i. Overview

The rate of change of a quantity seen by an observer who moves with a fluid of velocity `u` is the
convective derivative `∂/∂t + u ⬝ ∇`. Physlib defines it as the material derivative of a
`FluidDynamics.FluidFlow`, which carries a density as well. Many plasma models have velocity
fields without a density of their own, such as the mean velocity of one species or a drift
velocity. For them `Plasma.convectiveDeriv` takes the velocity alone, and it is the material
derivative of Physlib for any density.

The rules of `FluidDynamics.FluidFlow`, the product rule, the chain rule, the equation of
continuity in convective form and the adiabatic law, are restated here for the convective
derivative.

## ii. Key results

- `Plasma.convectiveDeriv` : The convective derivative.
- `Plasma.convectiveDeriv_eq_materialDerivative` : It is the material derivative of Physlib.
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

open Time Space InnerProductSpace FluidDynamics

/-!

## A. The convective derivative

-/

/-- The convective derivative `∂g/∂t + u ⬝ ∇ g` of a function of time and space for a fluid with
velocity `u`. It depends only on the velocity. For a fluid with a density it is the material
derivative of Physlib, see `Plasma.convectiveDeriv_eq_materialDerivative`. -/
noncomputable def convectiveDeriv (u : Time → Space → EuclideanSpace ℝ (Fin 3))
    (g : Time → Space → ℝ) (t : Time) (x : Space) : ℝ :=
  ∂ₜ (fun t => g t x) t + ∑ j, u t x j * ∂[j] (g t) x

variable {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {g h : Time → Space → ℝ} {t : Time}
  {x : Space}

/-- The convective derivative is the material derivative of Physlib for a fluid with the
velocity `u` and any density. -/
lemma convectiveDeriv_eq_materialDerivative (n : Time → Space → ℝ)
    (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (g : Time → Space → ℝ) :
    convectiveDeriv u g = FluidFlow.materialDerivative 3 ⟨n, u⟩ g := by
  funext t x
  rw [FluidFlow.materialDerivative_apply]
  rfl

/-- The material derivative of Physlib is the convective derivative for the velocity of the
fluid. -/
lemma materialDerivative_eq_convectiveDeriv (fluid : FluidFlow 3) (g : Time → Space → ℝ) :
    FluidFlow.materialDerivative 3 fluid g = convectiveDeriv fluid.velocity g :=
  (convectiveDeriv_eq_materialDerivative fluid.rho fluid.velocity g).symm

/-- The product rule for the convective derivative. -/
lemma convectiveDeriv_mul (hgt : DifferentiableAt ℝ (fun t => g t x) t)
    (hgx : DifferentiableAt ℝ (g t) x) (hht : DifferentiableAt ℝ (fun t => h t x) t)
    (hhx : DifferentiableAt ℝ (h t) x) :
    convectiveDeriv u (fun t x => g t x * h t x) t x =
      g t x * convectiveDeriv u h t x + h t x * convectiveDeriv u g t x := by
  simp only [convectiveDeriv_eq_materialDerivative 0]
  exact FluidFlow.materialDerivative_mul hgt hgx hht hhx

/-- The chain rule for the convective derivative. -/
lemma convectiveDeriv_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g t x))
    (hgt : DifferentiableAt ℝ (fun t => g t x) t) (hgx : DifferentiableAt ℝ (g t) x) :
    convectiveDeriv u (fun t x => φ (g t x)) t x = φ' * convectiveDeriv u g t x := by
  simp only [convectiveDeriv_eq_materialDerivative 0]
  exact FluidFlow.materialDerivative_comp hφ hgt hgx

/-!

## B. The equation of continuity

-/

variable {n p : Time → Space → ℝ}

/-- The divergence of `n u`. -/
lemma div_smul_velocity (hn : DifferentiableAt ℝ (n t) x) (hu : DifferentiableAt ℝ (u t) x) :
    (∇ ⬝ fun x => n t x • u t x) x =
      n t x * (∇ ⬝ u t) x + ∑ j, u t x j * ∂[j] (n t) x :=
  FluidFlow.div_smul_velocity (fluid := ⟨n, u⟩) hn hu

/-- The equation of continuity `∂n/∂t + ∇ ⬝ (n u) = 0` in convective form. -/
lemma convectiveDeriv_density (hn : DifferentiableAt ℝ (n t) x)
    (hu : DifferentiableAt ℝ (u t) x)
    (hc : ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0) :
    convectiveDeriv u n t x = -(n t x * (∇ ⬝ u t) x) := by
  rw [convectiveDeriv_eq_materialDerivative n]
  exact FluidFlow.materialDerivative_rho (fluid := ⟨n, u⟩) hn hu hc

/-- The balance of a quantity with the amount `w` per particle. In a fluid that satisfies the
equation of continuity, `∂(n w)/∂t + ∇ ⬝ (n w u)` is `n` times the convective derivative of `w`. -/
lemma deriv_time_mul_add_sum_deriv {w : Time → Space → ℝ}
    (hnt : DifferentiableAt ℝ (fun t => n t x) t) (hn : DifferentiableAt ℝ (n t) x)
    (hwt : DifferentiableAt ℝ (fun t => w t x) t) (hw : DifferentiableAt ℝ (w t) x)
    (hu : DifferentiableAt ℝ (u t) x)
    (hc : ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0) :
    ∂ₜ (fun t => n t x * w t x) t + ∑ j, ∂[j] (fun x => n t x * w t x * u t x j) x =
      n t x * convectiveDeriv u w t x := by
  rw [convectiveDeriv_eq_materialDerivative n]
  exact FluidFlow.deriv_rho_mul_add_sum_deriv (fluid := ⟨n, u⟩) hnt hn hwt hw hu hc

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
  simp only [convectiveDeriv_eq_materialDerivative n]
  exact FluidFlow.adiabatic_iff_pressure_equation (fluid := ⟨n, u⟩) hn0 hnt hnx hpt hpx hu hc

end Plasma
