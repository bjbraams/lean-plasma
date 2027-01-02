/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.LandauTensor
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-!

# Conservation laws of the Landau collision operator

Landau collisions conserve the particles, the momentum and the energy.

## i. Overview

The collisions of the particles of species `a` with those of species `b` change the distribution
function `f_a` at a rate `C_ab`. The Landau operator is the divergence in velocity space of a vector
that depends on both distribution functions. The flux of particles in velocity space is the opposite
of this vector. Its weak form gives the rate of change of the velocity
integral of a test function `h`,
`∫ h C_ab dv = -κ ∬ (∇h(v) / m_a) ⬝ U(v - v') G(v, v') dv dv'`,
with `G(v, v') = f_b(v') ∇f_a(v) / m_a - f_a(v) ∇f_b(v') / m_b`.
Here `U` is the Landau tensor, `m` is the mass, and `κ` is a coefficient that is symmetric in the
two species and contains the charges and the Coulomb logarithm.

In this module the weak form is the definition of the operator. Collisions conserve the number of
particles of each species. The momentum and the energy that species `a` gains in collisions with
species `b` are lost by species `b`. These statements follow from the algebraic properties of the
tensor. They hold for all functions `f_a` and `f_b`, without a condition of smoothness or decay,
because the integrands cancel. If an integral diverges it is zero by convention, and the statement
then has no physical content.

## ii. Key results

- `Plasma.landauFlux` : The vector whose divergence gives the operator.
- `Plasma.landauCollisionRate` : The weak form of the Landau operator.
- `Plasma.landauCollisionRate_const` : The conservation of the number of particles.
- `Plasma.landauCollisionRate_momentum` : The exchange of momentum.
- `Plasma.landauCollisionRate_energy` : The exchange of energy.

## iii. Table of contents

- A. The weak form of the operator
- B. The conservation laws

## iv. References

* L. Landau, Kinetic equation for the Coulomb effect. [ref: landau_1936]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 35, for the collision
  integral in the Landau form in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory

variable (a b : ChargedParticle) (κ : ℝ) (fa fb : EuclideanSpace ℝ (Fin 3) → ℝ)

/-!

## A. The weak form of the operator

-/

/-- The vector `U(v - v') (f_b(v') ∇f_a(v) / m_a - f_a(v) ∇f_b(v') / m_b)` in the velocity space of
species `a` at `v` that is due to the particles of species `b` at `v'`. The collision operator is
the divergence of a positive multiple of its integral over `v'`, so that the flux of particles in
velocity space has the opposite sign. -/
noncomputable def landauFlux (v v' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  landauTensor (v - v') ((fb v' / a.mass) • gradient fa v - (fa v / b.mass) • gradient fb v')

/-- The rate of change by collisions with species `b` of the velocity integral of the test function
`h` weighted with the distribution function of species `a`. -/
noncomputable def landauCollisionRate (h : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  -κ * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    ⟪(1 / a.mass) • gradient h p.1, landauFlux a b fa fb p.1 p.2⟫_ℝ

/-- The flux is antisymmetric under the interchange of the two particles. -/
lemma landauFlux_swap (v v' : EuclideanSpace ℝ (Fin 3)) :
    landauFlux b a fb fa v' v = -landauFlux a b fa fb v v' := by
  rw [landauFlux, landauFlux, ← landauTensor_neg (v' - v), neg_sub, ← map_neg, neg_sub]

/-- The flux is perpendicular to the relative velocity. -/
lemma inner_sub_landauFlux (v v' : EuclideanSpace ℝ (Fin 3)) :
    ⟪v - v', landauFlux a b fa fb v v'⟫_ℝ = 0 :=
  inner_self_landauTensor _ _

/-!

## B. The conservation laws

-/

/-- The integral over two velocities does not change when the velocities are interchanged. -/
private lemma integral_swap_velocities
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ p, g p = ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), g p.swap :=
  (integral_prod_swap (μ := volume) (ν := volume) g).symm

/-- Collisions conserve the number of particles of each species. -/
lemma landauCollisionRate_const (c : ℝ) : landauCollisionRate a b κ fa fb (fun _ => c) = 0 := by
  have h (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun _ : EuclideanSpace ℝ (Fin 3) => c) v = 0 := by
    simp
  simp [landauCollisionRate, h]

/-- The momentum in the direction `e` that species `a` gains in collisions with species `b` is lost
by species `b`. -/
lemma landauCollisionRate_momentum (e : EuclideanSpace ℝ (Fin 3)) :
    landauCollisionRate a b κ fa fb (fun v => a.mass * ⟪e, v⟫_ℝ) +
      landauCollisionRate b a κ fb fa (fun v => b.mass * ⟪e, v⟫_ℝ) = 0 := by
  have hgrad (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun v : EuclideanSpace ℝ (Fin 3) => m * ⟪e, v⟫_ℝ) v = m • e := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine ((innerSL ℝ e).hasFDerivAt.const_mul m).congr_fderiv ?_
    ext w
    simp
  have h1 (s : ChargedParticle) : (1 / s.mass) • s.mass • e = e := by
    rw [smul_smul, one_div, inv_mul_cancel₀ s.mass_ne_zero, one_smul]
  simp only [landauCollisionRate, hgrad, h1]
  rw [integral_swap_velocities fun p => ⟪e, landauFlux b a fb fa p.1 p.2⟫_ℝ]
  simp only [Prod.fst_swap, Prod.snd_swap, landauFlux_swap a b fa fb, inner_neg_right,
    integral_neg]
  ring

/-- The kinetic energy that species `a` gains in collisions with species `b` is lost by
species `b`. -/
lemma landauCollisionRate_energy :
    landauCollisionRate a b κ fa fb (fun v => a.mass * ‖v‖ ^ 2 / 2) +
      landauCollisionRate b a κ fb fa (fun v => b.mass * ‖v‖ ^ 2 / 2) = 0 := by
  have hgrad (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun v : EuclideanSpace ℝ (Fin 3) => m * ‖v‖ ^ 2 / 2) v = m • v := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul m).mul_const (2⁻¹)).congr_fderiv ?_
    ext w
    simp only [smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, map_smul,
      toDual_apply_apply]
    ring
  have h1 (s : ChargedParticle) (v : EuclideanSpace ℝ (Fin 3)) : (1 / s.mass) • s.mass • v = v := by
    rw [smul_smul, one_div, inv_mul_cancel₀ s.mass_ne_zero, one_smul]
  have h2 (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ⟪p.2, landauFlux a b fa fb p.1 p.2⟫_ℝ = ⟪p.1, landauFlux a b fa fb p.1 p.2⟫_ℝ := by
    have h := inner_sub_landauFlux a b fa fb p.1 p.2
    rw [inner_sub_left] at h
    linarith
  simp only [landauCollisionRate, hgrad, h1]
  rw [integral_swap_velocities fun p => ⟪p.1, landauFlux b a fb fa p.1 p.2⟫_ℝ]
  simp only [Prod.fst_swap, Prod.snd_swap, landauFlux_swap a b fa fb, inner_neg_right,
    integral_neg, h2]
  ring

end Plasma
