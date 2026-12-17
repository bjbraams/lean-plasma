/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Magnetohydrodynamics.Reduced
public import Plasma.VectorCalculus.BoxEvolution
import Plasma.VectorCalculus.FixedTime
/-!

# Reduced magnetohydrodynamics as a limit of resistive magnetohydrodynamics

The size of the terms that the reduced equations neglect.

## i. Overview

In reduced magnetohydrodynamics the magnetic field is `B = B₀ e_z + ∇ψ ⨯ e_z` and the velocity is
`u = e_z ⨯ ∇χ`. This module inserts these fields into the equations of resistive
magnetohydrodynamics with a constant mass density `ρ`. The electric field is
`E = -∇(B₀ χ) - ∂ₜψ e_z` and the current density is `J = ∇ ⨯ B / μ₀`.

* Both fields have no divergence, and `∇ ⨯ E = -∂ₜB`.
* The axial component of Ohm's law `E + u ⨯ B = η J` is the equation of the model for `ψ`. The
  perpendicular components have the error `(η / μ₀) ∂_z ∇⊥ψ`.
* The axial component of the curl of the equation of motion is the equation of the model for `χ`.
  The pressure does not occur, since the curl of its gradient is zero.
* The inertial force has no axial component. The axial magnetic force is `-∂_z |∇⊥ψ|² / (2 μ₀)`.

The equations of the model are thus exact consequences, and the approximation is the neglect of the
other components. In a strong field the perturbations vary slowly along the axis. Let `ε` be small
and let `χ_ε(t, x, y, z) = ε χ(ε t, x, y, ε z)`, and the same for `ψ`, with the resistivity `ε η`.
The equations of the model are invariant under this scaling, and their terms are of the order `ε²`.
The neglected perpendicular error in Ohm's law and the neglected axial force are of the order `ε³`.

The remaining part of the equation of motion, the divergence of its perpendicular components,
determines the sum of the pressure and the change of the magnetic pressure. It is not part of the
model. The module does not compare solutions of the two systems.

## ii. Key results

- `Plasma.reducedOhmResidual_two`, `Plasma.reducedOhmResidual_perp` : Ohm's law.
- `Plasma.curl_reducedElectricField` : Faraday's law.
- `Plasma.curl_reducedForce_two` : The axial vorticity.
- `Plasma.reducedForce_two` : The axial force.
- `Plasma.isReducedMHD_iff_resistive` : The model in terms of the equations of resistive
  magnetohydrodynamics.
- `Plasma.isReducedMHD_scaled_iff` : The invariance of the model.
- `Plasma.reducedOhmResidual_scaled_perp`, `Plasma.reducedForce_scaled_two` : The order of the
  neglected terms.

## iii. Table of contents

- A. Derivatives
- B. The fields
- C. Ohm's law
- D. The equation of motion
- E. The ordering

## iv. References

* H. R. Strauss, Nonlinear, three-dimensional magnetohydrodynamics of noncircular tokamaks.
  [ref: strauss_1976]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Electromagnetism Matrix Space Time

/-!

## A. Derivatives

-/

/-- The partial derivative of a product. -/
private lemma d_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    ∂[i] (fun x => f x * g x) x = f x * ∂[i] g x + g x * ∂[i] f x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul (hf x) (hg x)]
  rfl

/-- The partial derivative of a sum. -/
private lemma d_add {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) : ∂[i] (fun x => f x + g x) x = ∂[i] f x + ∂[i] g x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

/-- The partial derivative of a difference. -/
private lemma d_sub {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) : ∂[i] (fun x => f x - g x) x = ∂[i] f x - ∂[i] g x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

/-- The partial derivative of `-f`. -/
private lemma d_neg (f : Space → ℝ) (i : Fin 3) (x : Space) :
    ∂[i] (fun x => -f x) x = -∂[i] f x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_neg]
  rfl

/-- The partial derivative of a constant multiple. -/
private lemma d_const_mul (c : ℝ) {f : Space → ℝ} (hf : Differentiable ℝ f) (i : Fin 3)
    (x : Space) : ∂[i] (fun x => c * f x) x = c * ∂[i] f x := by
  simp only [Space.deriv_eq]
  rw [((hf x).hasFDerivAt.const_mul c).fderiv]
  rfl

/-- The partial derivative of a constant is zero. -/
private lemma d_const (c : ℝ) (i : Fin 3) (x : Space) : ∂[i] (fun _ => c) x = 0 := by
  simp [Space.deriv_eq]

/-- A partial derivative has one order of differentiability less. -/
private lemma contDiff_d {n : ℕ} {f : Space → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin 3) :
    ContDiff ℝ n (∂[i] f) := by
  have h1 : ∂[i] f = fun x => fderiv ℝ f x (basis i) := funext fun x => Space.deriv_eq i f x
  rw [h1]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- The partial derivatives of a function of the class `C²` commute. -/
private lemma d_comm {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Space) :
    ∂[i] (∂[j] f) x = ∂[j] (∂[i] f) x :=
  congrFun (Space.deriv_commute (u := i) (v := j) f hf) x

/-!

## B. The fields

-/

variable (𝓕 : FreeSpace) (ρ η B₀ : ℝ) (χ ψ : Time → Space → ℝ)

/-- The electric field `-∇(B₀ χ) - ∂ₜψ e_z`. -/
noncomputable def reducedElectricField (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(B₀ * ∂[0] (χ t) x), -(B₀ * ∂[1] (χ t) x),
    -(B₀ * ∂[2] (χ t) x) - ∂ₜ (fun t => ψ t x) t]

/-- The current density `∇ ⨯ B / μ₀` of the magnetic field `B₀ e_z + ∇ψ ⨯ e_z`. -/
noncomputable def reducedCurrentDensity (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  𝓕.μ₀⁻¹ • (∇ ⨯ reducedMagneticField B₀ (ψ t)) x

/-- The difference `E + u ⨯ B - η J` of the two sides of Ohm's law. -/
noncomputable def reducedOhmResidual (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  reducedElectricField B₀ χ ψ t x + reducedVelocity (χ t) x ⨯ₑ₃ reducedMagneticField B₀ (ψ t) x -
    η • reducedCurrentDensity 𝓕 B₀ ψ t x

/-- The inertial force minus the magnetic force,
`ρ (∂ₜu + (u ⬝ ∇) u) - J ⨯ B`. In the equation of motion it is equal to `-∇p`. -/
noncomputable def reducedForce (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * (∂ₜ (fun t => reducedVelocity (χ t) x 0) t +
        ∑ j, reducedVelocity (χ t) x j * ∂[j] (fun x => reducedVelocity (χ t) x 0) x),
    ρ * (∂ₜ (fun t => reducedVelocity (χ t) x 1) t +
        ∑ j, reducedVelocity (χ t) x j * ∂[j] (fun x => reducedVelocity (χ t) x 1) x),
    ρ * (∂ₜ (fun t => reducedVelocity (χ t) x 2) t +
        ∑ j, reducedVelocity (χ t) x j * ∂[j] (fun x => reducedVelocity (χ t) x 2) x)] -
    reducedCurrentDensity 𝓕 B₀ ψ t x ⨯ₑ₃ reducedMagneticField B₀ (ψ t) x

variable {𝓕 ρ η B₀ χ ψ}

/-- The magnetic field of the model has no divergence. -/
lemma div_reducedMagneticField {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (x : Space) :
    (∇ ⬝ reducedMagneticField B₀ f) x = 0 := by
  simp only [Space.div, Fin.sum_univ_three, reducedMagneticField, Fin.isValue, Matrix.cons_val]
  rw [d_neg, d_const, d_comm hf 0 1]
  ring

/-- The velocity of the model has no divergence. -/
lemma div_reducedVelocity {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (x : Space) :
    (∇ ⬝ reducedVelocity f) x = 0 := by
  simp only [Space.div, Fin.sum_univ_three, reducedVelocity, Fin.isValue, Matrix.cons_val]
  rw [d_neg, d_const, d_comm hf 0 1]
  ring

/-- The current density is `(∂_z ∂_x ψ, ∂_z ∂_y ψ, -Δ⊥ ψ) / μ₀`. -/
lemma reducedCurrentDensity_eq (t : Time) (x : Space) : reducedCurrentDensity 𝓕 B₀ ψ t x =
    !₂[𝓕.μ₀⁻¹ * ∂[2] (∂[0] (ψ t)) x, 𝓕.μ₀⁻¹ * ∂[2] (∂[1] (ψ t)) x,
      -(𝓕.μ₀⁻¹ * perpLaplacian (ψ t) x)] := by
  have h0 : (∇ ⨯ reducedMagneticField B₀ (ψ t)) x 0 =
      ∂[1] (fun x => reducedMagneticField B₀ (ψ t) x 2) x -
        ∂[2] (fun x => reducedMagneticField B₀ (ψ t) x 1) x := rfl
  have h1 : (∇ ⨯ reducedMagneticField B₀ (ψ t)) x 1 =
      ∂[2] (fun x => reducedMagneticField B₀ (ψ t) x 0) x -
        ∂[0] (fun x => reducedMagneticField B₀ (ψ t) x 2) x := rfl
  apply ext_three
  · rw [reducedCurrentDensity, PiLp.smul_apply, h0]
    simp only [reducedMagneticField, Fin.isValue, Matrix.cons_val]
    rw [d_neg, d_const, smul_eq_mul]
    ring
  · rw [reducedCurrentDensity, PiLp.smul_apply, h1]
    simp only [reducedMagneticField, Fin.isValue, Matrix.cons_val]
    rw [d_const, smul_eq_mul, sub_zero]
  · rw [reducedCurrentDensity, PiLp.smul_apply, curl_reducedMagneticField_two, smul_eq_mul]
    simp

/-!

## C. Ohm's law

-/

/-- The axial component of Ohm's law is the equation of the model for the flux function. -/
lemma reducedOhmResidual_two (t : Time) (x : Space) :
    reducedOhmResidual 𝓕 η B₀ χ ψ t x 2 = η / 𝓕.μ₀ * perpLaplacian (ψ t) x -
      (∂ₜ (fun t => ψ t x) t + poissonBracket (χ t) (ψ t) x + B₀ * ∂[2] (χ t) x) := by
  rw [reducedOhmResidual, reducedCurrentDensity_eq]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_two,
    reducedElectricField, reducedVelocity, reducedMagneticField, poissonBracket, Fin.isValue,
    Matrix.cons_val]
  ring

/-- The perpendicular components of Ohm's law have the error `(η / μ₀) ∂_z ∇⊥ψ`. -/
lemma reducedOhmResidual_perp (t : Time) (x : Space) :
    reducedOhmResidual 𝓕 η B₀ χ ψ t x 0 = -(η / 𝓕.μ₀ * ∂[2] (∂[0] (ψ t)) x) ∧
      reducedOhmResidual 𝓕 η B₀ χ ψ t x 1 = -(η / 𝓕.μ₀ * ∂[2] (∂[1] (ψ t)) x) := by
  rw [reducedOhmResidual, reducedCurrentDensity_eq]
  constructor <;>
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero,
      cross_apply_one, reducedElectricField, reducedVelocity, reducedMagneticField, Fin.isValue,
      Matrix.cons_val]
    ring

/-- The electric and the magnetic field of the model satisfy Faraday's law `∇ ⨯ E = -∂ₜB`. -/
lemma curl_reducedElectricField (hχ : ContDiff ℝ 2 ↿χ) (hψ : ContDiff ℝ 2 ↿ψ) (t : Time)
    (x : Space) (i : Fin 3) : (∇ ⨯ reducedElectricField B₀ χ ψ t) x i =
      -∂ₜ (fun t => reducedMagneticField B₀ (ψ t) x i) t := by
  have hχt : ContDiff ℝ 2 (χ t) := contDiff_fixedTime hχ t
  have hd (i : Fin 3) : Differentiable ℝ (∂[i] (χ t)) :=
    (contDiff_d (n := 1) hχt i).differentiable one_ne_zero
  have hψt : Differentiable ℝ fun x => ∂ₜ (fun t => ψ t x) t :=
    (contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 1) hψ) t).differentiable one_ne_zero
  have hc (j : Fin 3) : ∂ₜ (fun t => ∂[j] (ψ t) x) t = ∂[j] (fun x => ∂ₜ (fun t => ψ t x) t) x :=
    time_deriv_comm_space_deriv hψ t x
  have hneg (f : Time → ℝ) : ∂ₜ (fun t => -f t) t = -∂ₜ f t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_neg]
    rfl
  have e (c : ℝ) (f g : Space → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) :
      ∂[i] (fun x => -(c * f x) - g x) x = -(c * ∂[i] f x) - ∂[i] g x := by
    rw [d_sub (hf.const_mul c).fun_neg hg, d_neg, d_const_mul c hf]
  have e' (c : ℝ) (f : Space → ℝ) (hf : Differentiable ℝ f) (i : Fin 3) :
      ∂[i] (fun x => -(c * f x)) x = -(c * ∂[i] f x) := by
    rw [d_neg, d_const_mul c hf]
  fin_cases i
  · change ∂[1] (fun x => reducedElectricField B₀ χ ψ t x 2) x -
      ∂[2] (fun x => reducedElectricField B₀ χ ψ t x 1) x = _
    simp only [reducedElectricField, reducedMagneticField, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val]
    rw [e _ _ _ (hd 2) hψt, e' _ _ (hd 1), hc, d_comm hχt 1 2]
    ring
  · change ∂[2] (fun x => reducedElectricField B₀ χ ψ t x 0) x -
      ∂[0] (fun x => reducedElectricField B₀ χ ψ t x 2) x = _
    simp only [reducedElectricField, reducedMagneticField, Fin.isValue, Fin.mk_one,
      Matrix.cons_val]
    rw [e _ _ _ (hd 2) hψt, e' _ _ (hd 0), hneg, hc, d_comm hχt 2 0]
    ring
  · change ∂[0] (fun x => reducedElectricField B₀ χ ψ t x 1) x -
      ∂[1] (fun x => reducedElectricField B₀ χ ψ t x 0) x = _
    simp only [reducedElectricField, reducedMagneticField, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val]
    rw [e' _ _ (hd 1), e' _ _ (hd 0), d_comm hχt 0 1]
    simp [Time.deriv_eq]

/-!

## D. The equation of motion

-/

/-- The perpendicular components of the inertial force minus the magnetic force. -/
private lemma reducedForce_perp (hχ : ContDiff ℝ 2 ↿χ) (t : Time) (x : Space) :
    reducedForce 𝓕 ρ B₀ χ ψ t x 0 =
        ρ * (-∂[1] (fun x => ∂ₜ (fun t => χ t x) t) x +
          (∂[1] (χ t) x * ∂[0] (∂[1] (χ t)) x - ∂[0] (χ t) x * ∂[1] (∂[1] (χ t)) x)) -
        𝓕.μ₀⁻¹ * (B₀ * ∂[2] (∂[1] (ψ t)) x - ∂[0] (ψ t) x * perpLaplacian (ψ t) x) ∧
      reducedForce 𝓕 ρ B₀ χ ψ t x 1 =
        ρ * (∂[0] (fun x => ∂ₜ (fun t => χ t x) t) x +
          (∂[0] (χ t) x * ∂[1] (∂[0] (χ t)) x - ∂[1] (χ t) x * ∂[0] (∂[0] (χ t)) x)) -
        𝓕.μ₀⁻¹ * (-(B₀ * ∂[2] (∂[0] (ψ t)) x) - ∂[1] (ψ t) x * perpLaplacian (ψ t) x) := by
  have hc (j : Fin 3) : ∂ₜ (fun t => ∂[j] (χ t) x) t = ∂[j] (fun x => ∂ₜ (fun t => χ t x) t) x :=
    time_deriv_comm_space_deriv hχ t x
  have hneg (f : Time → ℝ) : ∂ₜ (fun t => -f t) t = -∂ₜ f t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_neg]
    rfl
  rw [reducedForce, reducedCurrentDensity_eq]
  constructor <;>
  · simp only [PiLp.sub_apply, cross_apply_zero, cross_apply_one, Fin.sum_univ_three,
      reducedVelocity, reducedMagneticField, Fin.isValue, Matrix.cons_val]
    first | rw [hneg, hc, d_neg, d_neg] | rw [hc]
    ring

/-- The first partial derivatives of a function of the class `C²` are differentiable. -/
private lemma differentiable_d {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (∂[i] f) :=
  (contDiff_d (n := 1) hf i).differentiable one_ne_zero

/-- The second partial derivatives of a function of the class `C³` are differentiable. -/
private lemma differentiable_d_d {f : Space → ℝ} (hf : ContDiff ℝ 3 f) (i j : Fin 3) :
    Differentiable ℝ (∂[j] (∂[i] f)) :=
  differentiable_d (contDiff_d (n := 2) hf i) j

/-- The perpendicular Laplacian of a function of the class `C³` is differentiable. -/
private lemma differentiable_perpLaplacian {f : Space → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (perpLaplacian f) :=
  (differentiable_d_d hf 0 0).add (differentiable_d_d hf 1 1)

/-- The partial derivative of the perpendicular Laplacian in terms of third derivatives. -/
private lemma d_perpLaplacian {f : Space → ℝ} (hf : ContDiff ℝ 3 f) (i : Fin 3) (x : Space) :
    ∂[i] (perpLaplacian f) x = ∂[i] (∂[0] (∂[0] f)) x + ∂[i] (∂[1] (∂[1] f)) x :=
  d_add (differentiable_d_d hf 0 0) (differentiable_d_d hf 1 1) i x

/-- The partial derivative of the axial current density `-Δ⊥ f / μ₀`. -/
private lemma d_neg_perpLaplacian_div {f : Space → ℝ} (hf : ContDiff ℝ 3 f) (μ₀ : ℝ) (i : Fin 3)
    (x : Space) :
    ∂[i] (fun x => -(perpLaplacian f x / μ₀)) x = -(μ₀⁻¹ * ∂[i] (perpLaplacian f) x) := by
  have h1 : (fun x => -(perpLaplacian f x / μ₀)) = fun x => -(μ₀⁻¹ * perpLaplacian f x) := by
    funext x
    ring
  rw [h1, d_neg, d_const_mul _ (differentiable_perpLaplacian hf)]

/-- The time derivative commutes with the perpendicular Laplacian. -/
private lemma time_deriv_perpLaplacian (hχ : ContDiff ℝ 3 ↿χ) (t : Time) (x : Space) :
    ∂ₜ (fun t => perpLaplacian (χ t) x) t =
      perpLaplacian (fun x => ∂ₜ (fun t => χ t x) t) x := by
  have s1 (i : Fin 3) : ContDiff ℝ 2 ↿(fun t x => ∂[i] (χ t) x) :=
    contDiff_uncurry_space_deriv (n := 2) hχ i
  have s2 (i : Fin 3) : ContDiff ℝ 1 ↿(fun t x => ∂[i] (fun x => ∂[i] (χ t) x) x) :=
    contDiff_uncurry_space_deriv (n := 1) (s1 i) i
  have hdt (i : Fin 3) : DifferentiableAt ℝ (fun t => ∂[i] (fun x => ∂[i] (χ t) x) x) t :=
    ((s2 i).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hcomm (i : Fin 3) : ∂ₜ (fun t => ∂[i] (fun x => ∂[i] (χ t) x) x) t =
      ∂[i] (∂[i] fun x => ∂ₜ (fun t => χ t x) t) x := by
    rw [time_deriv_comm_space_deriv (f := fun t x => ∂[i] (χ t) x) (s1 i)]
    congr 1
    funext y
    exact time_deriv_comm_space_deriv (hχ.of_le (by norm_num)) t y
  have hadd : ∂ₜ (fun t => perpLaplacian (χ t) x) t =
      ∂ₜ (fun t => ∂[0] (fun x => ∂[0] (χ t) x) x) t +
        ∂ₜ (fun t => ∂[1] (fun x => ∂[1] (χ t) x) x) t := by
    simp only [Time.deriv_eq, perpLaplacian]
    rw [fderiv_fun_add (hdt 0) (hdt 1)]
    rfl
  rw [hadd, hcomm, hcomm]
  rfl

/-- The derivative with respect to `x` of the component of the inertial force minus the magnetic
force in the direction `y`. -/
private lemma d_zero_reducedForce_one (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) (t : Time)
    (x : Space) : ∂[0] (fun x => reducedForce 𝓕 ρ B₀ χ ψ t x 1) x =
    ρ * (∂[0] (∂[0] fun x => ∂ₜ (fun t => χ t x) t) x +
      ((∂[0] (χ t) x * ∂[0] (∂[1] (∂[0] (χ t))) x + ∂[1] (∂[0] (χ t)) x * ∂[0] (∂[0] (χ t)) x) -
      (∂[1] (χ t) x * ∂[0] (∂[0] (∂[0] (χ t))) x +
        ∂[0] (∂[0] (χ t)) x * ∂[0] (∂[1] (χ t)) x))) -
    𝓕.μ₀⁻¹ * (-(B₀ * ∂[0] (∂[2] (∂[0] (ψ t))) x) -
      (∂[1] (ψ t) x * ∂[0] (perpLaplacian (ψ t)) x +
        perpLaplacian (ψ t) x * ∂[0] (∂[1] (ψ t)) x)) := by
  have hχt : ContDiff ℝ 3 (χ t) := contDiff_fixedTime hχ t
  have hψt : ContDiff ℝ 3 (ψ t) := contDiff_fixedTime hψ t
  have dχ1 := differentiable_d (hχt.of_le (by norm_num))
  have dψ1 := differentiable_d (hψt.of_le (by norm_num))
  have dχ2 := differentiable_d_d hχt
  have dψ2 := differentiable_d_d hψt
  have dL := differentiable_perpLaplacian hψt
  have dΦ := differentiable_d (contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 2) hχ) t)
  rw [funext fun x => (reducedForce_perp (𝓕 := 𝓕) (ρ := ρ) (B₀ := B₀) (ψ := ψ)
    (hχ.of_le (by norm_num)) t x).2]
  have m1 := (dχ1 0).fun_mul (dχ2 0 1)
  have m2 := (dχ1 1).fun_mul (dχ2 0 0)
  have m3 := (dψ1 1).fun_mul dL
  have m4 := ((dψ2 0 2).const_mul B₀).fun_neg
  have m5 := (dΦ 0).fun_add (m1.fun_sub m2)
  rw [d_sub (m5.const_mul ρ) ((m4.fun_sub m3).const_mul _), d_const_mul _ m5,
    d_const_mul _ (m4.fun_sub m3), d_add (dΦ 0) (m1.fun_sub m2), d_sub m1 m2, d_sub m4 m3, d_neg,
    d_const_mul _ (dψ2 0 2), d_mul (dχ1 0) (dχ2 0 1), d_mul (dχ1 1) (dχ2 0 0), d_mul (dψ1 1) dL]

/-- The derivative with respect to `y` of the component of the inertial force minus the magnetic
force in the direction `x`. -/
private lemma d_one_reducedForce_zero (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) (t : Time)
    (x : Space) : ∂[1] (fun x => reducedForce 𝓕 ρ B₀ χ ψ t x 0) x =
    ρ * (-∂[1] (∂[1] fun x => ∂ₜ (fun t => χ t x) t) x +
      ((∂[1] (χ t) x * ∂[1] (∂[0] (∂[1] (χ t))) x + ∂[0] (∂[1] (χ t)) x * ∂[1] (∂[1] (χ t)) x) -
      (∂[0] (χ t) x * ∂[1] (∂[1] (∂[1] (χ t))) x +
        ∂[1] (∂[1] (χ t)) x * ∂[1] (∂[0] (χ t)) x))) -
    𝓕.μ₀⁻¹ * (B₀ * ∂[1] (∂[2] (∂[1] (ψ t))) x -
      (∂[0] (ψ t) x * ∂[1] (perpLaplacian (ψ t)) x +
        perpLaplacian (ψ t) x * ∂[1] (∂[0] (ψ t)) x)) := by
  have hχt : ContDiff ℝ 3 (χ t) := contDiff_fixedTime hχ t
  have hψt : ContDiff ℝ 3 (ψ t) := contDiff_fixedTime hψ t
  have dχ1 := differentiable_d (hχt.of_le (by norm_num))
  have dψ1 := differentiable_d (hψt.of_le (by norm_num))
  have dχ2 := differentiable_d_d hχt
  have dψ2 := differentiable_d_d hψt
  have dL := differentiable_perpLaplacian hψt
  have dΦ := differentiable_d (contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 2) hχ) t)
  rw [funext fun x => (reducedForce_perp (𝓕 := 𝓕) (ρ := ρ) (B₀ := B₀) (ψ := ψ)
    (hχ.of_le (by norm_num)) t x).1]
  have m1 := (dχ1 1).fun_mul (dχ2 1 0)
  have m2 := (dχ1 0).fun_mul (dχ2 1 1)
  have m3 := (dψ1 0).fun_mul dL
  have m4 := (dψ2 1 2).const_mul B₀
  have m5 := (dΦ 1).fun_neg.fun_add (m1.fun_sub m2)
  rw [d_sub (m5.const_mul ρ) ((m4.fun_sub m3).const_mul _), d_const_mul _ m5,
    d_const_mul _ (m4.fun_sub m3), d_add (dΦ 1).fun_neg (m1.fun_sub m2), d_sub m1 m2, d_sub m4 m3,
    d_neg, d_const_mul _ (dψ2 1 2), d_mul (dχ1 1) (dχ2 1 0), d_mul (dχ1 0) (dχ2 1 1),
    d_mul (dψ1 0) dL]

/-- The axial component of the curl of the inertial force minus the magnetic force is the difference
of the two sides of the equation of the model for the vorticity. The gradient of the pressure does
not contribute to the curl of the equation of motion. -/
lemma curl_reducedForce_two (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) (t : Time) (x : Space) :
    (∇ ⨯ reducedForce 𝓕 ρ B₀ χ ψ t) x 2 =
      ρ * (∂ₜ (fun t => perpLaplacian (χ t) x) t +
        poissonBracket (χ t) (perpLaplacian (χ t)) x) -
        (B₀ * ∂[2] (fun x => -(perpLaplacian (ψ t) x / 𝓕.μ₀)) x -
          poissonBracket (ψ t) (fun x => -(perpLaplacian (ψ t) x / 𝓕.μ₀)) x) := by
  have hχt := contDiff_fixedTime hχ t
  have hψt := contDiff_fixedTime hψ t
  have cχ (i : Fin 3) : ContDiff ℝ 2 (∂[i] (χ t)) := contDiff_d (n := 2) hχt i
  have cψ (i : Fin 3) : ContDiff ℝ 2 (∂[i] (ψ t)) := contDiff_d (n := 2) hψt i
  change ∂[0] (fun x => reducedForce 𝓕 ρ B₀ χ ψ t x 1) x -
    ∂[1] (fun x => reducedForce 𝓕 ρ B₀ χ ψ t x 0) x = _
  rw [d_zero_reducedForce_one hχ hψ, d_one_reducedForce_zero hχ hψ,
    time_deriv_perpLaplacian hχ, poissonBracket, poissonBracket, d_neg_perpLaplacian_div hψt,
    d_neg_perpLaplacian_div hψt, d_neg_perpLaplacian_div hψt, d_perpLaplacian hχt,
    d_perpLaplacian hχt, d_perpLaplacian hψt 2,
    show perpLaplacian (fun x => ∂ₜ (fun t => χ t x) t) x =
      ∂[0] (∂[0] fun x => ∂ₜ (fun t => χ t x) t) x + ∂[1] (∂[1] fun x => ∂ₜ (fun t => χ t x) t) x
      from rfl, d_comm (hχt.of_le (by norm_num)) 0 1 x,
    d_comm (hψt.of_le (by norm_num)) 0 1 x,
    show ∂[0] (∂[1] (∂[0] (χ t))) x = ∂[1] (∂[0] (∂[0] (χ t))) x from d_comm (cχ 0) 0 1 x,
    show ∂[1] (∂[0] (∂[1] (χ t))) x = ∂[0] (∂[1] (∂[1] (χ t))) x from d_comm (cχ 1) 1 0 x,
    show ∂[0] (∂[2] (∂[0] (ψ t))) x = ∂[2] (∂[0] (∂[0] (ψ t))) x from d_comm (cψ 0) 0 2 x,
    show ∂[1] (∂[2] (∂[1] (ψ t))) x = ∂[2] (∂[1] (∂[1] (ψ t))) x from d_comm (cψ 1) 1 2 x]
  ring

/-- The inertial force has no axial component, and the axial magnetic force is
`-∂_z |∇⊥ψ|² / (2 μ₀)`. -/
lemma reducedForce_two {t : Time} (hψ : ContDiff ℝ 2 (ψ t)) (x : Space) :
    reducedForce 𝓕 ρ B₀ χ ψ t x 2 =
      ∂[2] (fun x => (∂[0] (ψ t) x ^ 2 + ∂[1] (ψ t) x ^ 2) / (2 * 𝓕.μ₀)) x := by
  have hd (i : Fin 3) : Differentiable ℝ (∂[i] (ψ t)) :=
    (contDiff_d (n := 1) hψ i).differentiable one_ne_zero
  have h1 : (fun x => (∂[0] (ψ t) x ^ 2 + ∂[1] (ψ t) x ^ 2) / (2 * 𝓕.μ₀)) =
      fun x => (2 * 𝓕.μ₀)⁻¹ * (∂[0] (ψ t) x * ∂[0] (ψ t) x + ∂[1] (ψ t) x * ∂[1] (ψ t) x) := by
    funext x
    ring
  have m (i : Fin 3) := (hd i).fun_mul (hd i)
  rw [h1, d_const_mul _ ((m 0).fun_add (m 1)), d_add (m 0) (m 1), d_mul (hd 0) (hd 0),
    d_mul (hd 1) (hd 1), reducedForce, reducedCurrentDensity_eq]
  have h0 : ∂ₜ (fun _ : Time => (0 : ℝ)) t = 0 := by simp [Time.deriv_eq]
  simp only [PiLp.sub_apply, cross_apply_two, Fin.sum_univ_three, reducedVelocity,
    reducedMagneticField, Fin.isValue, Matrix.cons_val, h0, d_const]
  have hμ := 𝓕.μ₀_ne_zero
  field_simp
  ring

/-- The equations of reduced magnetohydrodynamics are the axial component of Ohm's law and the axial
component of the curl of the equation of motion of resistive magnetohydrodynamics for the fields of
the model. -/
lemma isReducedMHD_iff_resistive (hχ : ContDiff ℝ 4 ↿χ) (hψ : ContDiff ℝ 4 ↿ψ) :
    IsReducedMHD 𝓕 ρ η B₀ χ ψ ↔ ∀ t x, reducedOhmResidual 𝓕 η B₀ χ ψ t x 2 = 0 ∧
      (∇ ⨯ reducedForce 𝓕 ρ B₀ χ ψ t) x 2 = 0 := by
  simp only [reducedOhmResidual_two,
    curl_reducedForce_two (hχ.of_le (by norm_num)) (hψ.of_le (by norm_num))]
  constructor
  · intro h t x
    exact ⟨by rw [h.flux, sub_self], by rw [h.vorticity, sub_self]⟩
  · intro h
    exact ⟨fun t x => (sub_eq_zero.mp (h t x).1).symm, fun t x => sub_eq_zero.mp (h t x).2,
      hχ.of_le (by norm_num), hψ.of_le (by norm_num)⟩

/-!

## E. The ordering

-/

/-- The point `(x, y, ε z)`. -/
noncomputable def axialScaling (ε : ℝ) (x : Space) : Space := x + ((ε - 1) * x 2) • Space.basis 2

/-- The function `ε f(ε t, x, y, ε z)`, which is small and varies slowly in time and along the
axis. -/
noncomputable def scaledPerturbation (ε : ℝ) (f : Time → Space → ℝ) (t : Time) (x : Space) : ℝ :=
  ε * f (ε • t) (axialScaling ε x)

variable {ε : ℝ}

/-- The scaling of the axial coordinate by `ε` is the inverse of the scaling by `1 / ε`. -/
lemma axialScaling_inv (hε : ε ≠ 0) (x : Space) : axialScaling ε (axialScaling ε⁻¹ x) = x := by
  ext i
  fin_cases i <;> simp [axialScaling, Space.basis_apply]
  linear_combination x 2 * mul_inv_cancel₀ hε

/-- The scaled perturbation has the same number of continuous derivatives. -/
lemma contDiff_scaledPerturbation {n : WithTop ℕ∞} (ε : ℝ) {f : Time → Space → ℝ}
    (hf : ContDiff ℝ n ↿f) : ContDiff ℝ n ↿(scaledPerturbation ε f) := by
  have h1 : ContDiff ℝ n fun q : Time × Space => (ε • q.1, axialScaling ε q.2) := by
    have h2 : ContDiff ℝ n fun q : Time × Space => ε • q.1 := contDiff_fst.const_smul ε
    have h3 : ContDiff ℝ n fun q : Time × Space => (ε - 1) * q.2 2 :=
      contDiff_const.mul (by fun_prop)
    exact h2.prodMk (contDiff_snd.add (h3.smul contDiff_const))
  exact contDiff_const.mul (hf.comp h1)

/-- The partial derivatives of `c f(x, y, ε z)`. -/
private lemma d_scaled (c : ℝ) {f : Space → ℝ} (hf : Differentiable ℝ f) (x : Space) :
    ∂[0] (fun x => c * f (axialScaling ε x)) x = c * ∂[0] f (axialScaling ε x) ∧
      ∂[1] (fun x => c * f (axialScaling ε x)) x = c * ∂[1] f (axialScaling ε x) ∧
      ∂[2] (fun x => c * f (axialScaling ε x)) x = c * ε * ∂[2] f (axialScaling ε x) := by
  have hc : HasFDerivAt (fun x : Space => x 2) (Space.coordCLM 2) x := by
    have h := (Space.coordCLM (d := 3) 2).hasFDerivAt (x := x)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [Space.coordCLM_apply, Space.coord_apply]
  have hs : HasFDerivAt (axialScaling ε)
      (ContinuousLinearMap.id ℝ Space + ((ε - 1) • Space.coordCLM 2).smulRight (Space.basis 2)) x :=
    (hasFDerivAt_id x).fun_add ((hc.const_mul (ε - 1)).smul_const (Space.basis 2))
  have h := ((hf (axialScaling ε x)).hasFDerivAt.comp x hs).const_mul c
  have e (i : Fin 3) : ∂[i] (fun x => c * f (axialScaling ε x)) x =
      c * fderiv ℝ f (axialScaling ε x)
        (Space.basis i + ((ε - 1) * Space.basis i 2) • Space.basis 2) := by
    rw [Space.deriv_eq]
    refine (congrArg (fun L => L (Space.basis i)) h.fderiv).trans ?_
    simp [Space.coordCLM_apply, Space.coord_apply, mul_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Space.deriv_eq]
    simp [Space.basis_apply]
  · rw [e, Space.deriv_eq]
    simp [Space.basis_apply]
  · rw [e, Space.deriv_eq, map_add, map_smul, Space.basis_self, smul_eq_mul]
    ring

/-- The time derivative of `c f(ε t)`. -/
private lemma dt_scaled (c : ℝ) {f : Time → ℝ} (hf : Differentiable ℝ f) (t : Time) :
    ∂ₜ (fun t => c * f (ε • t)) t = c * ε * ∂ₜ f (ε • t) := by
  have h := ((hf (ε • t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_smul ε)).const_mul c
  rw [Time.deriv_eq, Time.deriv_eq]
  refine (congrArg (fun L => L 1) h.fderiv).trans ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

/-- The perpendicular Laplace operator of `c f(x, y, ε z)`. -/
private lemma perpLaplacian_scaled (c : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    perpLaplacian (fun x => c * f (axialScaling ε x)) =
      fun x => c * perpLaplacian f (axialScaling ε x) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd (i : Fin 3) : Differentiable ℝ (∂[i] f) :=
    (contDiff_d (n := 1) hf i).differentiable one_ne_zero
  funext x
  rw [perpLaplacian, funext fun x => (d_scaled (ε := ε) c hf1 x).1,
    funext fun x => (d_scaled (ε := ε) c hf1 x).2.1, (d_scaled c (hd 0) x).1,
    (d_scaled c (hd 1) x).2.1, perpLaplacian]
  ring

/-- The perpendicular Laplace operator of a function of the class `C³` is of the class `C¹`. -/
private lemma perpLaplacian_contDiff {f : Space → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 1 (perpLaplacian f) :=
  (contDiff_d (n := 1) (contDiff_d (n := 2) hf 0) 0).add
    (contDiff_d (n := 1) (contDiff_d (n := 2) hf 1) 1)

/-- All terms of the axial component of Ohm's law are of the order `ε²`. -/
lemma reducedOhmResidual_scaled_two (hχ : ContDiff ℝ 2 ↿χ) (hψ : ContDiff ℝ 2 ↿ψ) (t : Time)
    (x : Space) :
    reducedOhmResidual 𝓕 (ε * η) B₀ (scaledPerturbation ε χ) (scaledPerturbation ε ψ) t x 2 =
      ε ^ 2 * reducedOhmResidual 𝓕 η B₀ χ ψ (ε • t) (axialScaling ε x) 2 := by
  have hc (t : Time) : Differentiable ℝ (χ t) := (contDiff_fixedTime hχ t).differentiable two_ne_zero
  have hp (t : Time) : Differentiable ℝ (ψ t) := (contDiff_fixedTime hψ t).differentiable two_ne_zero
  have hpt : Differentiable ℝ fun t => ψ t (axialScaling ε x) :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero
  have e (f : Time → Space → ℝ) (t : Time) :
      scaledPerturbation ε f t = fun x => ε * f (ε • t) (axialScaling ε x) := rfl
  rw [reducedOhmResidual_two, reducedOhmResidual_two, e, e,
    perpLaplacian_scaled ε (contDiff_fixedTime hψ _), poissonBracket, (d_scaled ε (hc _) x).1,
    (d_scaled ε (hc _) x).2.1, (d_scaled ε (hc _) x).2.2, (d_scaled ε (hp _) x).1,
    (d_scaled ε (hp _) x).2.1,
    show ∂ₜ (fun t => scaledPerturbation ε ψ t x) t = _ from dt_scaled ε hpt t, poissonBracket]
  ring

/-- The error of the perpendicular components of Ohm's law is of the order `ε³`. -/
lemma reducedOhmResidual_scaled_perp (hψ : ContDiff ℝ 2 ↿ψ) (t : Time) (x : Space) :
    reducedOhmResidual 𝓕 (ε * η) B₀ (scaledPerturbation ε χ) (scaledPerturbation ε ψ) t x 0 =
        ε ^ 3 * reducedOhmResidual 𝓕 η B₀ χ ψ (ε • t) (axialScaling ε x) 0 ∧
      reducedOhmResidual 𝓕 (ε * η) B₀ (scaledPerturbation ε χ) (scaledPerturbation ε ψ) t x 1 =
        ε ^ 3 * reducedOhmResidual 𝓕 η B₀ χ ψ (ε • t) (axialScaling ε x) 1 := by
  have hψt := contDiff_fixedTime hψ (ε • t)
  have hp : Differentiable ℝ (ψ (ε • t)) := hψt.differentiable two_ne_zero
  have hd (i : Fin 3) : Differentiable ℝ (∂[i] (ψ (ε • t))) :=
    (contDiff_d (n := 1) hψt i).differentiable one_ne_zero
  have e : scaledPerturbation ε ψ t = fun x => ε * ψ (ε • t) (axialScaling ε x) := rfl
  rw [(reducedOhmResidual_perp t x).1, (reducedOhmResidual_perp t x).2,
    (reducedOhmResidual_perp _ _).1, (reducedOhmResidual_perp _ _).2, e,
    funext fun x => (d_scaled (ε := ε) ε hp x).1, funext fun x => (d_scaled (ε := ε) ε hp x).2.1,
    (d_scaled ε (hd 0) x).2.2, (d_scaled ε (hd 1) x).2.2]
  constructor <;> ring

/-- The neglected axial force is of the order `ε³`. -/
lemma reducedForce_scaled_two (hψ : ContDiff ℝ 2 ↿ψ) (t : Time) (x : Space) :
    reducedForce 𝓕 ρ B₀ (scaledPerturbation ε χ) (scaledPerturbation ε ψ) t x 2 =
      ε ^ 3 * reducedForce 𝓕 ρ B₀ χ ψ (ε • t) (axialScaling ε x) 2 := by
  have hψt := contDiff_fixedTime hψ (ε • t)
  have hp : Differentiable ℝ (ψ (ε • t)) := hψt.differentiable two_ne_zero
  have hs : ContDiff ℝ 2 (scaledPerturbation ε ψ t) := by
    have h2 : ContDiff ℝ 2 (axialScaling ε) := by
      have h3 : ContDiff ℝ 2 fun x : Space => x 2 := by fun_prop
      unfold axialScaling
      exact contDiff_id.add ((contDiff_const.mul h3).smul contDiff_const)
    exact contDiff_const.mul (hψt.comp h2)
  have hd (i : Fin 3) : Differentiable ℝ (∂[i] (ψ (ε • t))) :=
    (contDiff_d (n := 1) hψt i).differentiable one_ne_zero
  have e : scaledPerturbation ε ψ t = fun x => ε * ψ (ε • t) (axialScaling ε x) := rfl
  rw [reducedForce_two hs, reducedForce_two hψt, e,
    funext fun x => (d_scaled (ε := ε) ε hp x).1, funext fun x => (d_scaled (ε := ε) ε hp x).2.1]
  have hq : Differentiable ℝ fun x => (∂[0] (ψ (ε • t)) x ^ 2 + ∂[1] (ψ (ε • t)) x ^ 2) /
      (2 * 𝓕.μ₀) := by
    have h0 := hd 0
    have h1 := hd 1
    fun_prop
  rw [show (fun x => ((ε * ∂[0] (ψ (ε • t)) (axialScaling ε x)) ^ 2 +
      (ε * ∂[1] (ψ (ε • t)) (axialScaling ε x)) ^ 2) / (2 * 𝓕.μ₀)) = fun x => ε ^ 2 *
        ((∂[0] (ψ (ε • t)) (axialScaling ε x) ^ 2 + ∂[1] (ψ (ε • t)) (axialScaling ε x) ^ 2) /
          (2 * 𝓕.μ₀)) by funext x; ring, (d_scaled (ε ^ 2) hq x).2.2]
  ring

/-- The difference of the two sides of the equation of the model for the vorticity is of the order
`ε²` for the scaled perturbations. -/
private lemma reducedVorticity_scaled (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) (t : Time)
    (x : Space) :
    ρ * (∂ₜ (fun t => perpLaplacian (scaledPerturbation ε χ t) x) t +
      poissonBracket (scaledPerturbation ε χ t) (perpLaplacian (scaledPerturbation ε χ t)) x) -
      (B₀ * ∂[2] (fun x => -(perpLaplacian (scaledPerturbation ε ψ t) x / 𝓕.μ₀)) x -
        poissonBracket (scaledPerturbation ε ψ t)
          (fun x => -(perpLaplacian (scaledPerturbation ε ψ t) x / 𝓕.μ₀)) x) =
    ε ^ 2 * (ρ * (∂ₜ (fun t => perpLaplacian (χ t) (axialScaling ε x)) (ε • t) +
      poissonBracket (χ (ε • t)) (perpLaplacian (χ (ε • t))) (axialScaling ε x)) -
      (B₀ * ∂[2] (fun x => -(perpLaplacian (ψ (ε • t)) x / 𝓕.μ₀)) (axialScaling ε x) -
        poissonBracket (ψ (ε • t)) (fun x => -(perpLaplacian (ψ (ε • t)) x / 𝓕.μ₀))
          (axialScaling ε x))) := by
  have hχ2 : ContDiff ℝ 2 ↿χ := hχ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ↿ψ := hψ.of_le (by norm_num)
  have e (f : Time → Space → ℝ) (t : Time) :
      scaledPerturbation ε f t = fun x => ε * f (ε • t) (axialScaling ε x) := rfl
  have hχt := contDiff_fixedTime hχ (ε • t)
  have hψt := contDiff_fixedTime hψ (ε • t)
  have c1 := hχt.differentiable (by norm_num)
  have p1 := hψt.differentiable (by norm_num)
  have c2 := (perpLaplacian_contDiff hχt).differentiable one_ne_zero
  have p2 : Differentiable ℝ fun x => -(perpLaplacian (ψ (ε • t)) x / 𝓕.μ₀) := by
    have h0 := (perpLaplacian_contDiff hψt).differentiable one_ne_zero
    fun_prop
  have ht : Differentiable ℝ fun t => perpLaplacian (χ t) (axialScaling ε x) := by
    have s (i : Fin 3) : Differentiable ℝ fun t =>
        ∂[i] (fun x => ∂[i] (χ t) x) (axialScaling ε x) :=
      ((contDiff_uncurry_space_deriv (n := 1) (contDiff_uncurry_space_deriv (n := 2) hχ i) i).comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    exact (s 0).add (s 1)
  have hLχ (t : Time) : perpLaplacian (scaledPerturbation ε χ t) =
      fun x => ε * perpLaplacian (χ (ε • t)) (axialScaling ε x) :=
    perpLaplacian_scaled ε (contDiff_fixedTime hχ2 _)
  have hJ : (fun x => -(perpLaplacian (scaledPerturbation ε ψ t) x / 𝓕.μ₀)) =
      fun x => ε * -(perpLaplacian (ψ (ε • t)) (axialScaling ε x) / 𝓕.μ₀) := by
    rw [e, perpLaplacian_scaled ε (contDiff_fixedTime hψ2 _)]
    funext x
    ring
  rw [hJ, funext fun t => congrFun (hLχ t) x, hLχ, dt_scaled ε ht t, e, e, poissonBracket,
    poissonBracket, (d_scaled ε c1 x).1, (d_scaled ε c1 x).2.1, (d_scaled ε p1 x).1,
    (d_scaled ε p1 x).2.1, (d_scaled ε c2 x).1, (d_scaled ε c2 x).2.1, (d_scaled ε p2 x).1,
    (d_scaled ε p2 x).2.1, (d_scaled ε p2 x).2.2, poissonBracket, poissonBracket]
  ring

/-- The model is invariant under the scaling. The perturbations `χ` and `ψ` satisfy its equations
with the resistivity `η` if and only if `ε χ(ε t, x, y, ε z)` and `ε ψ(ε t, x, y, ε z)` satisfy them
with the resistivity `ε η`. -/
lemma isReducedMHD_scaled_iff (hε : ε ≠ 0) (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) :
    IsReducedMHD 𝓕 ρ (ε * η) B₀ (scaledPerturbation ε χ) (scaledPerturbation ε ψ) ↔
      IsReducedMHD 𝓕 ρ η B₀ χ ψ := by
  have hχ2 : ContDiff ℝ 2 ↿χ := hχ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ↿ψ := hψ.of_le (by norm_num)
  have hv := reducedVorticity_scaled (𝓕 := 𝓕) (ρ := ρ) (B₀ := B₀) (ε := ε) hχ hψ
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  constructor
  · intro h
    refine ⟨fun t x => ?_, fun t x => ?_, hχ, hψ⟩
    · have h1 := reducedOhmResidual_scaled_two (𝓕 := 𝓕) (ε := ε) (η := η) (B₀ := B₀) hχ2 hψ2
        (ε⁻¹ • t) (axialScaling ε⁻¹ x)
      rw [reducedOhmResidual_two, h.flux, sub_self, smul_inv_smul₀ hε, axialScaling_inv hε,
        reducedOhmResidual_two] at h1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hε2)).symm
    · have h1 := hv (ε⁻¹ • t) (axialScaling ε⁻¹ x)
      rw [h.vorticity, sub_self, smul_inv_smul₀ hε, axialScaling_inv hε] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hε2)
  · intro h
    refine ⟨fun t x => ?_, fun t x => ?_, contDiff_scaledPerturbation ε hχ,
      contDiff_scaledPerturbation ε hψ⟩
    · have h1 := reducedOhmResidual_scaled_two (𝓕 := 𝓕) (ε := ε) (η := η) (B₀ := B₀) hχ2 hψ2 t x
      rw [reducedOhmResidual_two (χ := χ), h.flux, sub_self, mul_zero, reducedOhmResidual_two] at h1
      exact (sub_eq_zero.mp h1).symm
    · refine sub_eq_zero.mp ((hv t x).trans ?_)
      rw [h.vorticity, sub_self, mul_zero]

end Plasma
