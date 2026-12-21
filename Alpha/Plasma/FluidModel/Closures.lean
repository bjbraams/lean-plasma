/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.FluidModel.ConvectiveDerivative
public import Alpha.Plasma.FluidModel.PressureEquation
import Alpha.SpaceAndTime.Space.CrossProduct
/-!

# Closures of the fluid equations

Hypotheses on the pressure tensor and the heat flux that close the moment equations.

## i. Overview

The equations for the density, the mean velocity and the pressure of a species contain moments that
they do not determine. A closure is a hypothesis on these moments. The closures of this module are
independent hypotheses on the pressure tensor `P` and the heat flux `h`.

- Cold: `P = 0`.
- Scalar pressure: `P = p I`.
- Barotropic: `P = p(n) I`, a given function of the density.
- Adiabatic: `P = p I`, where `p / n^γ` is constant in the moving fluid.
- Gyrotropic: `P = p∥ b b + p⊥ (I - b b)`, where `b` is the direction of the magnetic field.
- Heat conducting: `h = -κ ∇ T`, where `T = p / n` is the temperature in units of energy.

A scalar pressure alone gives no equation for `p`. If also the heat flux has no divergence and
collisions give no heat, the species is adiabatic with `γ = 5/3`.

## ii. Key results

- `Plasma.IsBarotropicClosure.isAdiabaticClosure` : A power law of the density is adiabatic.
- `Plasma.IsGyrotropicClosure.pressure_eq` : The scalar pressure is `(p∥ + 2 p⊥) / 3`.
- `KineticTheory.IsKineticSolution.isAdiabaticClosure` : The adiabatic law of a kinetic species.
- `KineticTheory.IsKineticSolution.heat_equation` : The equation for the temperature with heat
  conduction.

## iii. Table of contents

- A. Closures of the pressure tensor
- B. The gyrotropic pressure tensor
- C. The energy equation with a scalar pressure

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on closures of
  the moment equations. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

namespace Plasma

/-!

## A. Closures of the pressure tensor

-/

variable {P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ} {n p : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-- The cold closure. The pressure tensor vanishes. -/
def IsColdClosure (P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ t x, P t x = 0

/-- The closure with scalar pressure `p`. The pressure tensor is `p I`. -/
def IsScalarPressure (P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ) (p : Time → Space → ℝ) : Prop :=
  ∀ t x, P t x = p t x • 1

/-- The barotropic closure. The pressure is a given function `π` of the density. -/
def IsBarotropicClosure (π : ℝ → ℝ) (n : Time → Space → ℝ)
    (P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsScalarPressure P fun t x => π (n t x)

/-- The adiabatic closure with exponent `γ`. The pressure tensor is `p I`, and `p / n^γ` is constant
in the fluid that moves with velocity `u`. -/
structure IsAdiabaticClosure (γ : ℝ) (u : Time → Space → EuclideanSpace ℝ (Fin 3))
    (n p : Time → Space → ℝ) (P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- The pressure tensor is `p I`. -/
  isScalarPressure : IsScalarPressure P p
  /-- The convective derivative of `p / n^γ` vanishes. -/
  convectiveDeriv_eq_zero : ∀ t x, convectiveDeriv u (fun t x => p t x * n t x ^ (-γ)) t x = 0

/-- The closure with Fourier's law of heat conduction. The heat flux is `-κ ∇ T`, where `T = p / n`
is the temperature in units of energy. -/
structure IsHeatConducting (κ : ℝ) (n p : Time → Space → ℝ)
    (h : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Fourier's law. -/
  equation : ∀ t x, h t x = -κ • (∇ fun x => p t x / n t x) x
  /-- The temperature is a differentiable function of position. -/
  differentiable_temperature : ∀ t, Differentiable ℝ fun x => p t x / n t x

/-- The divergence of a pressure tensor `p I` is the gradient of `p`. -/
lemma IsScalarPressure.sum_deriv (h : IsScalarPressure P p) (t : Time) (x : Space) (i : Fin 3) :
    ∑ j, ∂[j] (fun x => P t x i j) x = ∂[i] (p t) x := by
  have hP (j : Fin 3) : (fun x => P t x i j) = if i = j then p t else 0 := by
    funext x
    rw [h t x]
    by_cases hij : i = j <;> simp [hij]
  simp only [hP]
  fin_cases i <;> simp [Fin.sum_univ_three, Space.deriv_eq]

/-- In a barotropic fluid the force of the pressure is `π'(n) ∇ n`. -/
lemma IsBarotropicClosure.sum_deriv {π : ℝ → ℝ} {π' : ℝ} {t : Time} {x : Space}
    (h : IsBarotropicClosure π n P) (hπ : HasDerivAt π π' (n t x))
    (hn : DifferentiableAt ℝ (n t) x) (i : Fin 3) :
    ∑ j, ∂[j] (fun x => P t x i j) x = π' * ∂[i] (n t) x := by
  rw [IsScalarPressure.sum_deriv h, Space.deriv_eq, Space.deriv_eq]
  exact congrArg (fun A => A (basis i)) (hπ.comp_hasFDerivAt x hn.hasFDerivAt).fderiv

/-- A pressure `K n^γ` satisfies the adiabatic law for every motion of the fluid. -/
lemma IsBarotropicClosure.isAdiabaticClosure {K γ : ℝ}
    (h : IsBarotropicClosure (fun n => K * n ^ γ) n P) (hn : ∀ t x, 0 < n t x) :
    IsAdiabaticClosure γ u n (fun t x => K * n t x ^ γ) P where
  isScalarPressure := h
  convectiveDeriv_eq_zero t x := by
    have hc : (fun t x => K * n t x ^ γ * n t x ^ (-γ)) = fun _ _ => K := by
      funext t x
      rw [mul_assoc, ← Real.rpow_add (hn t x), add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hc]
    simp [convectiveDeriv, Time.deriv_eq, Space.deriv_eq]

/-!

## B. The gyrotropic pressure tensor

-/

/-- The gyrotropic closure. The pressure tensor is `p∥ b b + p⊥ (I - b b)`, where `b` is the
direction of the magnetic field `B`. The pressures `p∥` along the field and `p⊥` across it are
separate functions. -/
def IsGyrotropicClosure (B : MagneticField) (pPar pPerp : Time → Space → ℝ)
    (P : Time → Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ t x, P t x = Matrix.of fun i j => pPar t x * (B t x i * B t x j / ‖B t x‖ ^ 2) +
    pPerp t x * ((if i = j then 1 else 0) - B t x i * B t x j / ‖B t x‖ ^ 2)

variable {B : MagneticField} {pPar pPerp : Time → Space → ℝ} {t : Time} {x : Space}

/-- The squares of the components of the unit vector along the magnetic field have the sum one. -/
private lemma sum_sq_div (hB : B t x ≠ 0) : B t x 0 * B t x 0 / ‖B t x‖ ^ 2 +
    B t x 1 * B t x 1 / ‖B t x‖ ^ 2 + B t x 2 * B t x 2 / ‖B t x‖ ^ 2 = 1 := by
  have h : ‖B t x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hB)
  rw [← add_div, ← add_div, div_eq_one_iff_eq h, ← real_inner_self_eq_norm_sq, inner_eq_three]

/-- The scalar pressure of a gyrotropic pressure tensor is `(p∥ + 2 p⊥) / 3`. -/
lemma IsGyrotropicClosure.pressure_eq (h : IsGyrotropicClosure B pPar pPerp P) (hB : B t x ≠ 0) :
    (P t x).trace / 3 = (pPar t x + 2 * pPerp t x) / 3 := by
  have hs := sum_sq_div hB
  simp only [h t x, Matrix.trace_fin_three, Matrix.of_apply, ite_true]
  linear_combination (pPar t x - pPerp t x) / 3 * hs

/-- A gyrotropic pressure tensor acts on the magnetic field as multiplication by `p∥`. -/
lemma IsGyrotropicClosure.sum_mul_magneticField (h : IsGyrotropicClosure B pPar pPerp P)
    (hB : B t x ≠ 0) (i : Fin 3) : ∑ j, P t x i j * B t x j = pPar t x * B t x i := by
  have hs := sum_sq_div hB
  have hi : ∑ j, (if i = j then (1 : ℝ) else 0) * B t x j = B t x i := by simp
  simp only [Fin.sum_univ_three] at hi
  simp only [h t x, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination (pPar t x - pPerp t x) * B t x i * hs + pPerp t x * hi

/-- A gyrotropic pressure tensor with equal pressures along and across the field is a scalar
pressure. -/
lemma IsGyrotropicClosure.isScalarPressure (h : IsGyrotropicClosure B p p P) :
    IsScalarPressure P p := by
  intro t x
  ext i j
  rw [h t x, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-!

## C. The energy equation with a scalar pressure

-/

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ} {s : ChargedParticle}
  {E : ElectricField} {B : MagneticField} {p : Time → Space → ℝ}

/-- The function `p` in a scalar pressure tensor is the pressure, a third of the trace. -/
private lemma isScalarPressure_eq
    (hP : IsScalarPressure (fun t x => pressureTensor (f t x) s.mass) p) :
    p = fun t x => pressure (f t x) s.mass := by
  funext t x
  have h : pressureTensor (f t x) s.mass = p t x • 1 := hP t x
  rw [pressure, h, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- The equation for the internal energy of a species with scalar pressure `p`. -/
lemma _root_.KineticTheory.IsKineticSolution.scalarPressure_equation
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0)
    (hP : IsScalarPressure (fun t x => pressureTensor (f t x) s.mass) p) (t : Time) (x : Space) :
    3 / 2 * convectiveDeriv (fun t x => meanVelocity (f t x)) p t x +
      5 / 2 * p t x * (∇ ⬝ fun x => meanVelocity (f t x)) x +
      (∇ ⬝ fun x => heatFlux (f t x) s.mass) x =
    ∫ v, s.mass / 2 * ‖v - meanVelocity (f t x)‖ ^ 2 * C t x v := by
  have he := h.internalEnergy_equation hf hn t x
  have hPt : pressureTensor (f t x) s.mass = p t x • 1 := hP t x
  have hsum : ∑ i, ∑ k, pressureTensor (f t x) s.mass i k *
      ∂[k] (fun x => meanVelocity (f t x) i) x =
        p t x * (∇ ⬝ fun x => meanVelocity (f t x)) x := by
    simp [hPt, Space.div, Fin.sum_univ_three, Matrix.one_apply, mul_add]
  rw [hsum, ← isScalarPressure_eq hP, ← congrFun (congrFun (isScalarPressure_eq hP) t) x] at he
  linear_combination he

/-- A species with scalar pressure is adiabatic with exponent `5/3`, if the heat flux has no
divergence and collisions give no heat. Collisions do not create particles. -/
lemma _root_.KineticTheory.IsKineticSolution.isAdiabaticClosure
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, 0 < density (f t x))
    (hP : IsScalarPressure (fun t x => pressureTensor (f t x) s.mass) p)
    (hq : ∀ t x, (∇ ⬝ fun x => heatFlux (f t x) s.mass) x = 0)
    (hC : ∀ t x, ∫ v, C t x v = 0)
    (hQ : ∀ t x, ∫ v, s.mass / 2 * ‖v - meanVelocity (f t x)‖ ^ 2 * C t x v = 0) :
    IsAdiabaticClosure (5 / 3) (fun t x => meanVelocity (f t x)) (fun t x => density (f t x)) p
      fun t x => pressureTensor (f t x) s.mass where
  isScalarPressure := hP
  convectiveDeriv_eq_zero t x := by
    have hn0 (t : Time) (x : Space) := (hn t x).ne'
    have he := h.scalarPressure_equation hf hn0 hP t x
    have hp (t : Time) (x : Space) : p t x = pressureTensor (f t x) s.mass 0 0 := by
      have h0 : pressureTensor (f t x) s.mass = p t x • 1 := hP t x
      rw [h0]
      simp
    have hpt : DifferentiableAt ℝ (fun t => p t x) t := by
      simp only [hp]
      exact hf.differentiable_pressureTensor_time hn0 s x 0 0 t
    have hpx : DifferentiableAt ℝ (p t) x := by
      rw [funext (hp t)]
      exact hf.differentiable_pressureTensor_space hn0 s t 0 0 x
    have hu : DifferentiableAt ℝ (fun x => meanVelocity (f t x)) x :=
      (differentiable_euclidean.mpr fun i =>
        (hf.differentiable_flux_and_meanVelocity_space hn0 t i).2) x
    have hc := h.continuity hf t x
    simp only [particleFlux_eq (hn0 _ _), hC] at hc
    refine (adiabatic_iff_pressure_equation (hn t x)
      ((hf.differentiable_density_and_meanVelocity_time hn0 x 0).1 t)
      (hf.differentiable_density_space t x) hpt hpx hu hc).mpr ?_
    rw [hq, hQ] at he
    linear_combination 2 / 3 * he

/-- The heat equation of a species with scalar pressure and Fourier's law of heat conduction. The
internal energy changes by compression, heat conduction and the heat gained in collisions. -/
lemma _root_.KineticTheory.IsKineticSolution.heat_equation
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0)
    (hP : IsScalarPressure (fun t x => pressureTensor (f t x) s.mass) p) {κ : ℝ}
    (hκ : IsHeatConducting κ (fun t x => density (f t x)) p fun t x => heatFlux (f t x) s.mass)
    (t : Time) (x : Space) :
    3 / 2 * convectiveDeriv (fun t x => meanVelocity (f t x)) p t x +
      5 / 2 * p t x * (∇ ⬝ fun x => meanVelocity (f t x)) x =
    (∇ ⬝ fun x => κ • (∇ fun x => p t x / density (f t x)) x) x +
      ∫ v, s.mass / 2 * ‖v - meanVelocity (f t x)‖ ^ 2 * C t x v := by
  have he := h.scalarPressure_equation hf hn hP t x
  have hh : (fun x => heatFlux (f t x) s.mass) =
      fun x => -κ • (∇ fun x => p t x / density (f t x)) x := funext (hκ.equation t)
  have hneg : (∇ ⬝ fun x => -κ • (∇ fun x => p t x / density (f t x)) x) x =
      -(∇ ⬝ fun x => κ • (∇ fun x => p t x / density (f t x)) x) x := by
    simp only [Space.div, Space.deriv_eq, neg_smul, PiLp.neg_apply, fderiv_fun_neg,
      _root_.neg_apply, Finset.sum_neg_distrib]
  rw [hh, hneg] at he
  linear_combination he

end ClassicalMechanics.ChargedParticle
