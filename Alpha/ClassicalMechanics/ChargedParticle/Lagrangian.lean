/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
public import Alpha.ClassicalMechanics.ChargedParticle.Energy
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The Lagrangian of a charged particle

The Euler–Lagrange equations are Newton's equation with the Lorentz force.

## i. Overview

A particle of mass `m` and charge `q` in the potentials `φ` and `A` has the Lagrangian
`L = m |v|² / 2 + q A ⬝ v - q φ`. The derivative of `L` with respect to the velocity is the
canonical momentum, and the Euler–Lagrange equations are Newton's equation with the Lorentz force.

The potentials `φ - ∂χ/∂t` and `A + ∇ χ` give the same fields as `φ` and `A`, see
`Electromagnetism.magneticFieldOfPotential_gauge` and
`Electromagnetism.electricFieldOfPotentials_gauge`. This gauge
transformation adds to the Lagrangian the derivative of `q χ` along the trajectory, which does not
affect the equation of motion.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.lagrangian` : The Lagrangian.
- `ClassicalMechanics.ChargedParticle.isSolution_iff_eulerLagrange` : Newton's equation with the
  Lorentz force is equivalent to the Euler–Lagrange equations.
- `ClassicalMechanics.ChargedParticle.lagrangian_gauge` : The change of the Lagrangian
  under a gauge transformation is a total time derivative.

## iii. Table of contents

- A. The Lagrangian and its derivatives
- B. The Euler–Lagrange equations
- C. Gauge transformations

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, section 12.1, on the Lagrangian and the
  canonical momentum of a charged particle in given fields, for the relativistic case.
  [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

variable {s : ChargedParticle} {c : SpeedOfLight} {x : Time → Space} {φ χ : Time → Space → ℝ}
  {A : Time → Space → EuclideanSpace ℝ (Fin 3)}

namespace ChargedParticle

/-!

## A. The Lagrangian and its derivatives

-/

variable (s) in
/-- The Lagrangian `m |v|² / 2 + q A ⬝ v - q φ` of a particle of species `s`. -/
noncomputable def lagrangian (φ : Time → Space → ℝ) (A : Time → Space → EuclideanSpace ℝ (Fin 3))
    (t : Time) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.kineticEnergy v + s.charge * ⟪A t x, v⟫_ℝ - s.charge * φ t x

/-- The derivative of the Lagrangian with respect to the velocity is the canonical momentum. -/
lemma fderiv_lagrangian_velocity (t : Time) (x : Space) (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (s.lagrangian φ A t x) v w = ⟪s.canonicalMomentum A t x v, w⟫_ℝ := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ⟪v, v⟫_ℝ)
      ((fderivInnerCLM ℝ (v, v)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) v := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ⟪A t x, v⟫_ℝ)
      (innerSL ℝ (A t x)) v := (innerSL ℝ (A t x)).hasFDerivAt
  have h := (((h1.const_mul (s.mass / 2)).add (h2.const_mul s.charge)).sub_const
    (s.charge * φ t x)).fderiv
  have hL : s.lagrangian φ A t x = fun v =>
      s.mass / 2 * ⟪v, v⟫_ℝ + s.charge * ⟪A t x, v⟫_ℝ - s.charge * φ t x := by
    funext v
    rw [lagrangian, kineticEnergy, ← real_inner_self_eq_norm_sq]
    ring
  rw [hL]
  refine (congrArg (fun L => L w) h).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, canonicalMomentum, momentum, inner_add_left,
    real_inner_smul_left, real_inner_comm w v]
  ring

/-- The derivative of the Lagrangian with respect to a coordinate of the position. -/
lemma deriv_lagrangian_position (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∂[i] (fun x => s.lagrangian φ A t x v) x =
      s.charge * (∑ j, v j * ∂[i] (fun x => A t x j) x - ∂[i] (φ t) x) := by
  have hφx : DifferentiableAt ℝ (φ t) x :=
    (differentiable_fixedTime hφ t) x
  have hAj (j : Fin 3) : DifferentiableAt ℝ (fun x => A t x j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp
      (differentiable_fixedTime hA t)) x
  have hL : (fun x => s.lagrangian φ A t x v) = fun x => s.kineticEnergy v +
      s.charge * (A t x 0 * v 0 + A t x 1 * v 1 + A t x 2 * v 2) - s.charge * φ t x := by
    funext x
    rw [lagrangian, inner_eq_three]
  have h := (((((((hAj 0).hasFDerivAt.mul_const (v 0)).add
    ((hAj 1).hasFDerivAt.mul_const (v 1))).add ((hAj 2).hasFDerivAt.mul_const (v 2))).const_mul
      s.charge).const_add (s.kineticEnergy v)).sub (hφx.hasFDerivAt.const_mul s.charge)).fderiv
  rw [hL, Space.deriv_eq]
  refine (congrArg (fun L => L (basis i)) h).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Space.deriv_eq]
  ring

/-!

## B. The Euler–Lagrange equations

-/

/-- The rate of change of a component of the canonical momentum along any smooth path. -/
private lemma deriv_canonicalMomentum_path (hA : Differentiable ℝ ↿A) (hx : Differentiable ℝ x)
    (hv : Differentiable ℝ (∂ₜᵥ x)) (t : Time) (i : Fin 3) :
    ∂ₜ (fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i) t =
      s.mass * ∂ₜ (∂ₜᵥ x) t i + s.charge * (∂ₜ (fun t' => A t' (x t)) t i +
        ∑ j, ∂ₜᵥ x t j * ∂[j] (fun x => A t x i) (x t)) := by
  have hvi : Differentiable ℝ fun t => ∂ₜᵥ x t i := by fun_prop
  have hAi : Differentiable ℝ ↿(fun t x => A t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA
  have hAx : Differentiable ℝ fun t => A t (x t) i :=
    hAi.comp (differentiable_id.prodMk hx)
  have hAt : Differentiable ℝ fun t' => A t' (x t) :=
    differentiable_fixedPosition hA _
  simp only [canonicalMomentum, momentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Time.deriv_eq, fderiv_fun_add ((hvi t).const_mul _) ((hAx t).const_mul _),
    fderiv_const_mul (hvi t), fderiv_const_mul (hAx t), _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, ← Time.deriv_eq, ← Time.deriv_eq, deriv_field_path hx hAi, smul_eq_mul,
    smul_eq_mul, Time.deriv_euclid hv, Time.deriv_euclid hAt]

/-- A path satisfies Newton's equation with the Lorentz force exactly if it satisfies the
Euler–Lagrange equations: the canonical momentum changes at the rate given by the derivative of the
Lagrangian with respect to the position. -/
lemma isSolution_iff_eulerLagrange (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x)) :
    s.IsSolution ((ElectromagneticPotential.ofPotentials c φ A).electricField c)
        ((ElectromagneticPotential.ofPotentials c φ A).magneticField c) x ↔
      ∀ t i, ∂ₜ (fun t => s.canonicalMomentum A t (x t) (∂ₜᵥ x t) i) t =
        ∂[i] (fun y => s.lagrangian φ A t y (∂ₜᵥ x t)) (x t) := by
  simp only [deriv_lagrangian_position hφ hA]
  refine ⟨fun h t i => h.deriv_canonicalMomentum hA t i, fun h =>
    ⟨hx, hv, fun t => ?_⟩⟩
  rw [ofPotentials_electricField_eq, ofPotentials_magneticField_eq]
  rw [s.deriv_momentum hv]
  ext i
  have hi := h t i
  rw [deriv_canonicalMomentum_path hA hx hv] at hi
  have hgrad : (∇ (φ t) (x t)) i = ∂[i] (φ t) (x t) := rfl
  simp only [lorentzForce, electricFieldOfPotentials, magneticFieldOfPotential, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, cross_curl_apply, smul_eq_mul, hgrad]
  linear_combination hi

end ChargedParticle

/-!

## C. Gauge transformations

-/

/-- A gauge transformation adds to the Lagrangian the derivative of `q χ` along the path of the
particle. -/
lemma ChargedParticle.lagrangian_gauge (hx : Differentiable ℝ x) (hχ : Differentiable ℝ ↿χ)
    (t : Time) :
    s.lagrangian (fun t x => φ t x - ∂ₜ (fun t => χ t x) t) (fun t x => A t x + ∇ (χ t) x)
      t (x t) (∂ₜᵥ x t) = s.lagrangian φ A t (x t) (∂ₜᵥ x t) +
        s.charge * ∂ₜ (fun t => χ t (x t)) t := by
  rw [deriv_field_path hx hχ, ChargedParticle.lagrangian,
    ChargedParticle.lagrangian,
    inner_add_left, grad_inner_eq]
  ring

end ClassicalMechanics
