/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Electromagnetism.ThreeDimension.Momentum
public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Physlib.FluidDynamics.CauchyFlow.Inviscid
public import Physlib.FluidDynamics.CauchyFlow.Momentum
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The stress and the momentum of a conducting fluid

The magnetic force as the divergence of a stress and the conservation of momentum.

## i. Overview

The magnetic force `J ⨯ B` is the sum of the tension `(B ⬝ ∇) B / μ₀` along the field lines and
    minus
the gradient of the magnetic pressure `B² / (2 μ₀)`. The total force on the fluid is therefore minus
the divergence of the symmetric tensor `(p + B² / (2 μ₀)) I - B B / μ₀`, and the momentum is
conserved. This holds for every form of Ohm's law.

A conducting fluid is a Cauchy flow of Physlib in two ways. In the first the magnetic force is a
    body
force and the stress is `-p I`. In the second there is no body force and the stress contains the
magnetic stress.

## ii. Key results

- `FluidDynamics.mhdStress` : The stress of the fluid and the magnetic field.
- `FluidDynamics.sum_deriv_mhdStress` : The divergence of the stress.
- `FluidDynamics.MagnetohydrodynamicFlow.SatisfiesBalanceLaws.momentum_conservation` : The
  conservation of momentum.
- `FluidDynamics.MagnetohydrodynamicFlow.lorentzCauchyFlow`,
  `FluidDynamics.MagnetohydrodynamicFlow.magneticCauchyFlow` : The fluid as a Cauchy flow.

## iii. Table of contents

- A. The total stress
- B. The conservation of momentum
- C. The fluid as a Cauchy flow

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open Electromagnetism.ThreeDimension

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The total stress

-/

/-- The symmetric tensor `(p + B² / (2 μ₀)) I - B B / μ₀`, the sum of the pressure of the fluid and
the magnetic stress with the sign of a pressure. -/
noncomputable def mhdStress (𝓕 : FreeSpace) (p : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then p else 0) - 𝓕.μ₀⁻¹ * tensionTensor B i j

/-- The total stress is symmetric. -/
lemma mhdStress_transpose (𝓕 : FreeSpace) (p : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    (mhdStress 𝓕 p B).transpose = mhdStress 𝓕 p B := by
  ext i j
  simp only [mhdStress, tensionTensor, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j),
    mul_comm (B j)]

/-- The trace of the total stress is `3 p + B² / (2 μ₀)`. -/
lemma trace_mhdStress (𝓕 : FreeSpace) (p : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    (mhdStress 𝓕 p B).trace = 3 * p + ⟪B, B⟫_ℝ / (2 * 𝓕.μ₀) := by
  simp only [mhdStress, tensionTensor, Matrix.trace_fin_three, Matrix.of_apply, ite_true,
    inner_eq_three]
  rw [mul_comm 2, ← div_div, div_eq_inv_mul _ 𝓕.μ₀]
  ring

/-- The divergence of the total stress is the pressure gradient minus the magnetic force. -/
lemma sum_deriv_mhdStress {𝓕 : FreeSpace} {p : Space → ℝ}
    {B J : Space → EuclideanSpace ℝ (Fin 3)} (hp : Differentiable ℝ p) (hB : Differentiable ℝ B)
    {x : Space} (hdiv : (∇ ⬝ B) x = 0) (hJ : (∇ ⨯ B) x = 𝓕.μ₀ • J x) (i : Fin 3) :
    ∑ j, ∂[j] (fun x => mhdStress 𝓕 (p x) (B x) i j) x = ∂[i] p x - (J x ⨯ₑ₃ B x) i := by
  have hT (j : Fin 3) : DifferentiableAt ℝ (fun x => tensionTensor (B x) i j) x := by
    have hBi (i : Fin 3) : DifferentiableAt ℝ (fun x => B x i) x := by fun_prop
    simp only [tensionTensor, Matrix.of_apply, inner_eq_three]
    split_ifs <;> fun_prop
  have hδ (j : Fin 3) : DifferentiableAt ℝ (fun x => if i = j then p x else 0) x := by
    split_ifs <;> fun_prop
  have h1 (j : Fin 3) : ∂[j] (fun x => mhdStress 𝓕 (p x) (B x) i j) x =
      (if i = j then ∂[j] p x else 0) -
        𝓕.μ₀⁻¹ * ∂[j] (fun x => tensionTensor (B x) i j) x := by
    simp only [mhdStress, Matrix.of_apply, Space.deriv_eq]
    rw [fderiv_fun_sub (hδ j) ((hT j).const_mul _), fderiv_const_mul (hT j)]
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_deriv_tensionTensor hB, hdiv, hJ,
    cross_smul_left, PiLp.smul_apply, smul_eq_mul, mul_zero, zero_add,
    inv_mul_cancel_left₀ 𝓕.μ₀_ne_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-!

## B. The conservation of momentum

-/

namespace MagnetohydrodynamicFlow

variable {𝓕 : FreeSpace} {M : MagnetohydrodynamicFlow}

/-- The conservation of momentum. The flux of momentum is the sum of the flux that is carried by the
fluid and the total stress. -/
lemma SatisfiesBalanceLaws.momentum_conservation (h : M.SatisfiesBalanceLaws 𝓕) (t : Time)
    (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => M.rho t x * M.velocity t x i) t + ∑ j, ∂[j] (fun x => M.rho t x * M.velocity t x i
      * M.velocity t x j) x +
      ∑ j, ∂[j] (fun x => mhdStress 𝓕 (M.pressure t x) (M.magneticField t x) i j) x = 0 := by
  have hρ := h.differentiable_density
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hB := h.isMagnetoquasistatic.differentiable_magneticField
  have hui : Differentiable ℝ ↿(fun t x => M.velocity t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hu
  rw [FluidFlow.deriv_rho_mul_add_sum_deriv (fluid := M.toFluidFlow)
    (differentiable_fixedPosition hρ x t) (differentiable_fixedTime hρ t x)
    (w := fun t x => M.velocity t x i) (differentiable_fixedPosition hui x t)
    (differentiable_fixedTime hui t x) (differentiable_fixedTime hu t x) (h.continuity t x),
    h.momentum_apply,
    sum_deriv_mhdStress (differentiable_fixedTime hp t) (differentiable_fixedTime hB t)
      (h.div_magneticField t x) (h.isMagnetoquasistatic.ampere t x)]
  ring

/-!

## C. The fluid as a Cauchy flow

-/

/-- The fluid as a Cauchy flow with the stress `-p I` and the magnetic force `J ⨯ B / ρ` per unit
mass. -/
noncomputable def lorentzCauchyFlow (𝓕 : FreeSpace) (M : MagnetohydrodynamicFlow) :
    CauchyFlow 3 where
  rho := M.rho
  velocity := M.velocity
  stress := fun t x => -(M.pressure t x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  specificBodyForce := fun t x =>
    (M.rho t x)⁻¹ • (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x)

/-- The fluid as a Cauchy flow without body forces, where the stress contains the magnetic
stress. -/
noncomputable def magneticCauchyFlow (𝓕 : FreeSpace) (M : MagnetohydrodynamicFlow) :
    CauchyFlow 3 where
  rho := M.rho
  velocity := M.velocity
  stress := fun t x => -mhdStress 𝓕 (M.pressure t x) (M.magneticField t x)
  specificBodyForce := fun _ _ => 0

/-- The Cauchy flow with the magnetic body force is inviscid. -/
lemma isInviscid_lorentzCauchyFlow :
    CauchyFlow.IsInviscid 3 (M.lorentzCauchyFlow 𝓕) M.pressure := fun _ _ => rfl

namespace SatisfiesBalanceLaws

/-- The fluid with the magnetic body force satisfies the continuity equation of a Cauchy flow. -/
lemma classicalContinuityEquation (h : M.SatisfiesBalanceLaws 𝓕) :
    FluidFlow.ClassicalContinuityEquation 3 (M.lorentzCauchyFlow 𝓕).toFluidFlow :=
  fun t x _ _ => h.continuity t x

/-- The fluid with the magnetic body force satisfies the momentum equation of a Cauchy flow. -/
lemma convectiveCauchyMomentumEquation_lorentz (h : M.SatisfiesBalanceLaws 𝓕)
    (hρ : ∀ t x, M.rho t x ≠ 0) :
    CauchyFlow.ConvectiveCauchyMomentumEquation 3 (M.lorentzCauchyFlow 𝓕) := by
  have hu := h.differentiable_velocity
  intro t x
  ext i
  rw [CauchyFlow.matrixDiv_stress_eq_neg_grad_pressure_of_is_inviscid 3 _ M.pressure
    isInviscid_lorentzCauchyFlow]
  simp only [lorentzCauchyFlow, smul_inv_smul₀ (hρ t x), PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, Pi.neg_apply, PiLp.neg_apply, grad_apply,
    FluidFlow.materialAcceleration_apply hu, h.momentum_apply]
  ring

/-- The fluid with the magnetic stress satisfies the momentum equation of a Cauchy flow. -/
lemma convectiveCauchyMomentumEquation_stress (h : M.SatisfiesBalanceLaws 𝓕) :
    CauchyFlow.ConvectiveCauchyMomentumEquation 3 (M.magneticCauchyFlow 𝓕) := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hB := h.isMagnetoquasistatic.differentiable_magneticField
  intro t x
  ext i
  have h1 (j : Fin 3) : ∂[j] (fun x => (-mhdStress 𝓕 (M.pressure t x) (M.magneticField t x)) i j) x
      =
      -∂[j] (fun x => mhdStress 𝓕 (M.pressure t x) (M.magneticField t x) i j) x := by
    simp only [Matrix.neg_apply, Space.deriv_eq, fderiv_fun_neg, _root_.neg_apply]
  simp only [magneticCauchyFlow, smul_zero, add_zero, PiLp.smul_apply, smul_eq_mul,
    FluidFlow.materialAcceleration_apply hu, h.momentum_apply, matrixDiv_apply, h1,
    Finset.sum_neg_distrib]
  rw [sum_deriv_mhdStress (differentiable_fixedTime hp t) (differentiable_fixedTime hB t)
      (h.div_magneticField t x) (h.isMagnetoquasistatic.ampere t x)]
  ring

end SatisfiesBalanceLaws

end MagnetohydrodynamicFlow

end FluidDynamics
