/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.ElectromagneticField.Momentum
public import Plasma.FluidModel.ConvectiveDerivative
public import Plasma.FluidModel.Induction
public import Plasma.ParticleMotion.CanonicalMomentum
/-!

# Ideal magnetohydrodynamics

## i. Overview

Ideal magnetohydrodynamics describes a plasma as a perfectly conducting fluid with the mass density
`ρ`, the velocity `u` and the scalar pressure `p`. The fluid obeys the continuity equation, the
equation of motion `ρ du/dt = J × B - ∇p` and the adiabatic law. Ohm's law is `E + u × B = 0`, and
the fields obey Faraday's law and Ampère's law without the displacement current.

The magnetic force is the sum of the tension `(B ⬝ ∇) B / μ₀` along the field lines and minus the
gradient of the magnetic pressure `B² / (2 μ₀)`. The total force is the divergence of a symmetric
stress, and the momentum is therefore conserved.

The magnetic field is carried by the fluid. The quotient `B / ρ` changes along the motion of the
fluid in the same way as a material line element, `d(B / ρ)/dt = (B / ρ) ⬝ ∇u`.

## ii. Key results

- `Plasma.IsIdealMHD` : The equations of ideal magnetohydrodynamics.
- `Plasma.curl_cross_self_apply` : The magnetic tension and the magnetic pressure.
- `Plasma.mhdStress` : The stress of the fluid and the magnetic field.
- `Plasma.IsIdealMHD.momentum_conservation` : The conservation of momentum.
- `Plasma.IsIdealMHD.convectiveDeriv_magneticField` : The evolution of the magnetic field along the
  motion of the fluid.
- `Plasma.IsIdealMHD.convectiveDeriv_magneticField_div_density` : The field `B / ρ` is carried by
  the fluid.

## iii. Table of contents

- A. The equations
- B. Magnetic tension and pressure
- C. The conservation of momentum
- D. The evolution of the magnetic field

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations

-/

/-- The equations of ideal magnetohydrodynamics for the mass density `ρ`, the pressure `p` and the
velocity `u` of a fluid with the adiabatic exponent `γ` in the fields `E` and `B` with the current
density `J`. -/
structure IsIdealMHD (𝓕 : FreeSpace) (γ : ℝ) (ρ p : Time → Space → ℝ)
    (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (E : ElectricField) (B : MagneticField)
    (J : CurrentDensity) : Prop where
  /-- Faraday's law and Ampère's law without the displacement current. -/
  lowFrequency : IsLowFrequencyEvolution 𝓕 E B J
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0
  /-- The continuity equation. -/
  continuity : ∀ t x, ∂ₜ (fun t => ρ t x) t + (∇ ⬝ fun x => ρ t x • u t x) x = 0
  /-- The equation of motion. -/
  momentum : ∀ t x i, ρ t x * convectiveDeriv u (fun t x => u t x i) t x =
    (J t x ⨯ₑ₃ B t x) i - ∂[i] (p t) x
  /-- The electric field vanishes in the frame of the fluid. -/
  ohm : ∀ t x, E t x + u t x ⨯ₑ₃ B t x = 0
  /-- The adiabatic law. -/
  adiabatic : ∀ t x, convectiveDeriv u p t x + γ * p t x * (∇ ⬝ u t) x = 0

/-!

## B. Magnetic tension and pressure

-/

/-- The gradient of half the square of a vector field. -/
lemma deriv_inner_self_div_two {v : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    ∂[i] (fun x => ⟪v x, v x⟫_ℝ / 2) x = ∑ j, v x j * ∂[i] (fun x => v x j) x := by
  have hvi (i : Fin 3) : DifferentiableAt ℝ (fun x => v x i) x := by fun_prop
  have h := (((((hvi 0).hasFDerivAt.mul (hvi 0).hasFDerivAt).fun_add
    ((hvi 1).hasFDerivAt.mul (hvi 1).hasFDerivAt)).fun_add
      ((hvi 2).hasFDerivAt.mul (hvi 2).hasFDerivAt)).mul_const 2⁻¹)
  simp only [inner_eq_three, div_eq_mul_inv, Space.deriv_eq]
  refine (congrArg (fun L => L (basis i)) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- The vector `(∇ × v) × v` is the difference of the derivative of `v` along itself and the
gradient of `|v|² / 2`. For the magnetic field, after division by `μ₀`, the first term is the
tension of the field lines and the second is the gradient of the magnetic pressure. -/
lemma curl_cross_self_apply {v : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    ((∇ ⨯ v) x ⨯ₑ₃ v x) i =
      ∑ j, v x j * ∂[j] (fun x => v x i) x - ∂[i] (fun x => ⟪v x, v x⟫_ℝ / 2) x := by
  rw [cross_anticomm, PiLp.neg_apply, cross_curl_apply, deriv_inner_self_div_two hv]
  ring

/-!

## C. The conservation of momentum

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

private lemma differentiable_at_time {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : Time → Space → M} (hf : Differentiable ℝ ↿f) (t : Time) : Differentiable ℝ (f t) :=
  hf.comp ((differentiable_const t).prodMk differentiable_id)

private lemma differentiable_at_point {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : Time → Space → M} (hf : Differentiable ℝ ↿f) (x : Space) :
    Differentiable ℝ fun t => f t x :=
  hf.comp (differentiable_id.prodMk (differentiable_const x))

namespace IsIdealMHD

variable {𝓕 : FreeSpace} {γ : ℝ} {ρ p : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {E : ElectricField} {B : MagneticField}
  {J : CurrentDensity}

/-- The conservation of momentum. The flux of momentum is the sum of the flux that is carried by the
fluid and the total stress. -/
theorem momentum_conservation (h : IsIdealMHD 𝓕 γ ρ p u E B J) (hρ : Differentiable ℝ ↿ρ)
    (hp : Differentiable ℝ ↿p) (hu : Differentiable ℝ ↿u) (hB : Differentiable ℝ ↿B) (t : Time)
    (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => ρ t x * u t x i) t + ∑ j, ∂[j] (fun x => ρ t x * u t x i * u t x j) x +
      ∑ j, ∂[j] (fun x => mhdStress 𝓕 (p t x) (B t x) i j) x = 0 := by
  have hui : Differentiable ℝ ↿(fun t x => u t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hu
  rw [deriv_time_mul_add_sum_deriv (differentiable_at_point hρ x t) (differentiable_at_time hρ t x)
    (w := fun t x => u t x i) (differentiable_at_point hui x t) (differentiable_at_time hui t x)
    (differentiable_at_time hu t x) (h.continuity t x), h.momentum,
    sum_deriv_mhdStress (differentiable_at_time hp t) (differentiable_at_time hB t)
      (h.div_magneticField t x) (h.lowFrequency.ampere t x)]
  ring

/-!

## D. The evolution of the magnetic field

-/

/-- The rate of change of the magnetic field along the motion of the fluid,
`dB/dt = (B ⬝ ∇) u - B (∇ ⬝ u)`. -/
lemma convectiveDeriv_magneticField (h : IsIdealMHD 𝓕 γ ρ p u E B J) (hu : Differentiable ℝ ↿u)
    (hB : Differentiable ℝ ↿B) (t : Time) (x : Space) (i : Fin 3) :
    convectiveDeriv u (fun t x => B t x i) t x =
      ∑ j, B t x j * ∂[j] (fun x => u t x i) x - B t x i * (∇ ⬝ u t) x := by
  have hut := differentiable_at_time hu t
  have hBt := differentiable_at_time hB t
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i)
    (h.lowFrequency.ideal_induction hut hBt (h.ohm t) x)
  simp only [curl_cross_apply hut hBt, h.div_magneticField, mul_zero, zero_sub] at h1
  rw [convectiveDeriv, Time.deriv_euclid (differentiable_at_point hB x), h1]
  ring

/-- The quotient of the magnetic field and the mass density changes along the motion of the fluid
like a material line element, `d(B / ρ)/dt = (B / ρ) ⬝ ∇u`. -/
theorem convectiveDeriv_magneticField_div_density (h : IsIdealMHD 𝓕 γ ρ p u E B J)
    (hρ : Differentiable ℝ ↿ρ) (hu : Differentiable ℝ ↿u) (hB : Differentiable ℝ ↿B)
    {t : Time} {x : Space} (hρ0 : ρ t x ≠ 0) (i : Fin 3) :
    convectiveDeriv u (fun t x => B t x i * (ρ t x)⁻¹) t x =
      ∑ j, B t x j * (ρ t x)⁻¹ * ∂[j] (fun x => u t x i) x := by
  have hBi : Differentiable ℝ ↿(fun t x => B t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hB
  have hρt := differentiable_at_point hρ x t
  have hρx := differentiable_at_time hρ t x
  rw [convectiveDeriv_mul (h := fun t x => (ρ t x)⁻¹) (differentiable_at_point hBi x t)
    (differentiable_at_time hBi t x) (hρt.fun_inv hρ0) (hρx.fun_inv hρ0),
    convectiveDeriv_comp (hasDerivAt_inv hρ0) hρt hρx,
    convectiveDeriv_density hρx (differentiable_at_time hu t x) (h.continuity t x),
    h.convectiveDeriv_magneticField hu hB]
  have h2 : ∑ j, B t x j * (ρ t x)⁻¹ * ∂[j] (fun x => u t x i) x =
      (ρ t x)⁻¹ * ∑ j, B t x j * ∂[j] (fun x => u t x i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  field_simp
  ring

end IsIdealMHD

end Plasma
