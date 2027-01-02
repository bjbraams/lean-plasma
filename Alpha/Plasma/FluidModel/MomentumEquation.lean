/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.FluidModel.ConvectiveDerivative
public import Alpha.KineticTheory.KineticEquation.MomentEquations
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The momentum equation of a species

Newton's law for the fluid of one species.

## i. Overview

The first velocity moment of the kinetic equation is the balance of momentum of a species. With the
equation of continuity it takes the form of Newton's law for a fluid element,
`m n (∂/∂t + u ⬝ ∇) u = q n (E + u ⨯ B) - ∇ ⬝ P + R`, where `n` is the density, `u` the mean
velocity, `P` the pressure tensor and `R` the momentum gained in collisions.

The equation is exact. It does not determine the pressure tensor.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsKineticSolution.momentum_equation` : The momentum equation
  of a species.

## iii. Table of contents

- A. Derivatives of the density and the mean velocity
- B. The momentum equation

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on moment
  equations. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 36, for the momentum
  equation of a species in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

namespace Plasma

variable {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ}

/-!

## A. Derivatives of the density and the mean velocity

-/

/-- The mean velocity is the particle flux divided by the density. -/
private lemma meanVelocity_eq_div (f : VelocityDistribution) (i : Fin 3) :
    meanVelocity f i = particleFlux f i / density f := rfl

/-- The components of the particle flux and the mean velocity are differentiable functions of
position. -/
lemma _root_.KineticTheory.HasBoundedVelocities.differentiable_flux_and_meanVelocity_space
    (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0) (t : Time) (i : Fin 3) :
    Differentiable ℝ (fun x => particleFlux (f t x) i) ∧
      Differentiable ℝ (fun x => meanVelocity (f t x) i) := by
  have h1 : Differentiable ℝ fun x => density (f t x) := by
    simpa [density] using hf.differentiable_moment_space (g := fun _ => 1) contDiff_const t
  have h2 : Differentiable ℝ fun x => particleFlux (f t x) i :=
    hf.differentiable_moment_space (g := fun v => v i) (by fun_prop) t
  exact ⟨h2, by
    simp only [meanVelocity_eq_div, div_eq_mul_inv]
    exact h2.fun_mul (h1.fun_inv (hn t))⟩

/-- The density and the components of the mean velocity are differentiable functions of time. -/
lemma _root_.KineticTheory.HasBoundedVelocities.differentiable_density_and_meanVelocity_time
    (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0) (x : Space) (i : Fin 3) :
    Differentiable ℝ (fun t => density (f t x)) ∧
      Differentiable ℝ (fun t => meanVelocity (f t x) i) := by
  have h1 : Differentiable ℝ fun t => density (f t x) := by
    simpa [density] using hf.differentiable_moment_time (g := fun _ => 1) contDiff_const x
  have h2 : Differentiable ℝ fun t => particleFlux (f t x) i :=
    hf.differentiable_moment_time (g := fun v => v i) (by fun_prop) x
  exact ⟨h1, by
    simp only [meanVelocity_eq_div, div_eq_mul_inv]
    exact h2.fun_mul (h1.fun_inv fun t => hn t x)⟩

/-!

## B. The momentum equation

-/

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable {s : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ}

/-- The momentum flux as the sum of the flux `m u Γ` of the mean motion, with the particle flux `Γ`,
and the pressure tensor. -/
private lemma momentumFlux_eq_flux (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (t : Time) (x : Space) (i j : Fin 3) :
    momentumFlux (f t x) s.mass i j =
      s.mass * (meanVelocity (f t x) i * particleFlux (f t x) j) +
        pressureTensor (f t x) s.mass i j := by
  have h0 : Integrable (f t x) := by
    simpa using hf.integrable_mul (g := fun _ => 1) continuous_const t x
  rw [momentumFlux_eq s.mass h0 (hf.integrable_mul (by fun_prop) t x) (hn t x),
    particleFlux_eq (hn t x), PiLp.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the momentum flux in position. The part with the mean velocity is
differentiated by the product rule, and the derivative of the pressure tensor remains. -/
private lemma deriv_momentumFlux (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0)
    (t : Time) (x : Space) (i j : Fin 3) :
    ∂[j] (fun x => momentumFlux (f t x) s.mass i j) x =
      s.mass * (meanVelocity (f t x) i * ∂[j] (fun x => particleFlux (f t x) j) x +
        particleFlux (f t x) j * ∂[j] (fun x => meanVelocity (f t x) i) x) +
          ∂[j] (fun x => pressureTensor (f t x) s.mass i j) x := by
  have hu := (hf.differentiable_flux_and_meanVelocity_space hn t i).2 x
  have hΓ := (hf.differentiable_flux_and_meanVelocity_space hn t j).1 x
  have hM : Differentiable ℝ fun x => momentumFlux (f t x) s.mass i j :=
    (hf.differentiable_moment_space (g := fun v => v i * v j) (by fun_prop) t).const_mul _
  have hP : (fun x => pressureTensor (f t x) s.mass i j) = fun x =>
      momentumFlux (f t x) s.mass i j -
      s.mass * (meanVelocity (f t x) i * particleFlux (f t x) j) := by
    funext x
    rw [momentumFlux_eq_flux hf hn]
    ring
  rw [hP]
  simp only [Space.deriv_eq]
  rw [fderiv_fun_sub (hM x) ((hu.fun_mul hΓ).const_mul _), fderiv_const_mul (hu.fun_mul hΓ),
    fderiv_fun_mul hu hΓ]
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  ring

/-- The momentum equation of a species. The acceleration of a fluid element that moves with the mean
velocity is due to the electric and magnetic force, the divergence of the pressure tensor and
collisions that do not create particles. -/
lemma IsKineticSolution.momentum_equation
    (h : s.IsKineticSolution E B C f)
    (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0) (t : Time) (x : Space)
    (hC : ∫ v, C t x v = 0) (i : Fin 3) :
    s.mass * density (f t x) * convectiveDeriv (fun t x => meanVelocity (f t x))
        (fun t x => meanVelocity (f t x) i) t x =
      s.charge * density (f t x) * (E t x i + (meanVelocity (f t x) ⨯ₑ₃ B t x) i) -
        ∑ j, ∂[j] (fun x => pressureTensor (f t x) s.mass i j) x + ∫ v, s.mass * v i * C t x v := by
  have hc := h.continuity (hf.hasDecayingVelocities 5) le_rfl t x
  have hm := h.momentum_balance (hf.hasDecayingVelocities 6) le_rfl t x i
  obtain ⟨hnt, hut⟩ := hf.differentiable_density_and_meanVelocity_time hn x i
  have hΓ (j : Fin 3) : particleFlux (f t x) j = density (f t x) * meanVelocity (f t x) j := by
    rw [particleFlux_eq (hn t x), PiLp.smul_apply, smul_eq_mul]
  have ht : ∂ₜ (fun t => s.mass * particleFlux (f t x) i) t =
      s.mass * (density (f t x) * ∂ₜ (fun t => meanVelocity (f t x) i) t +
        meanVelocity (f t x) i * ∂ₜ (fun t => density (f t x)) t) := by
    have hfun : (fun t => s.mass * particleFlux (f t x) i) =
        fun t => s.mass * (density (f t x) * meanVelocity (f t x) i) := by
      funext t
      rw [particleFlux_eq (hn t x), PiLp.smul_apply, smul_eq_mul]
    simp only [hfun, Time.deriv_eq]
    rw [fderiv_const_mul ((hnt t).fun_mul (hut t)), fderiv_fun_mul (hnt t) (hut t)]
    rfl
  have hcross : (particleFlux (f t x) ⨯ₑ₃ B t x) i =
      density (f t x) * (meanVelocity (f t x) ⨯ₑ₃ B t x) i := by
    rw [particleFlux_eq (hn t x), cross_smul_left]
    rfl
  rw [hC] at hc
  simp only [deriv_momentumFlux hf hn, ht, hcross] at hm
  simp only [Space.div, Fin.sum_univ_three] at hc hm
  simp only [convectiveDeriv, Fin.sum_univ_three]
  rw [hΓ 0, hΓ 1, hΓ 2] at hm
  linear_combination hm - s.mass * meanVelocity (f t x) i * hc

end ClassicalMechanics.ChargedParticle
