/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.Maxwellian.RelativeVelocity
public import Alpha.Plasma.Fusion.Reactivity
public import Alpha.ClassicalMechanics.ChargedParticle.Basic
/-!

# The reaction rate of two Maxwellian species

The rate of reactions as an integral over the relative velocity.

## i. Overview

The number of reactions of two species per unit of volume and time is an integral over both
velocities of the cross section, the relative speed and the two distribution functions. For
Maxwellians with the same temperature and the same mean velocity the relative velocity has the
Maxwellian distribution of a particle with the reduced mass. The rate is therefore the product of
the densities and the reactivity, which is an integral over the relative velocity only.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.gaussianDistribution_relative_eq` : The distribution of the
  relative velocity.
- `ClassicalMechanics.ChargedParticle.reactionRate_eq_reactivity` : The reaction rate for equal
  temperatures.

## iii. Table of contents

- A. The reaction rate

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal reactivities.
  [ref: bosch_hale_1992]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open MeasureTheory ProbabilityTheory InnerProductSpace KineticTheory.VelocityDistribution
open scoped NNReal

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (a b : ChargedParticle) (kB : BoltzmannConstant)

/-!

## A. The reaction rate

-/

/-- For equal temperatures and equal mean velocities the distribution of the relative velocity is
the Maxwellian with the reduced mass. -/
lemma gaussianDistribution_relative_eq {T : Temperature} (hT : 0 < (T : ℝ))
    (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianDistribution 1 0
        (fun _ => velocityVariance a.mass kB T + velocityVariance b.mass kB T) v =
      relativeMaxwellian (reducedMass a.mass b.mass) (kB * T) ‖v‖ := by
  have hm := reducedMass_pos a.mass_pos b.mass_pos
  have hkT : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hw := velocityVariance_add a.mass_pos b.mass_pos kB T
  set m := reducedMass a.mass b.mass
  set θ := kB * (T : ℝ)
  have hπ := Real.pi_pos
  simp only [gaussianDistribution, gaussianPDFReal_def, NNReal.coe_add, hw, one_mul]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, relativeMaxwellian]
  congr 1
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← pow_mul, mul_comm 3 2, pow_mul, inv_pow,
      Real.sq_sqrt (by positivity)]
    norm_num
    congr 1
    field_simp
  · congr 1
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    field_simp

/-- For two species with the same temperature and the same mean velocity the integral of the product
of the cross section, the relative speed and the two distributions is `n_a n_b` times the
reactivity. -/
lemma reactionRate_eq_reactivity {T : Temperature} (hT : 0 < (T : ℝ)) (n₁ n₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {σ : ℝ → ℝ} (hσ : Measurable σ)
    (hint : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      σ (reducedMass a.mass b.mass * ‖v‖ ^ 2 / 2) * ‖v‖ *
      relativeMaxwellian (reducedMass a.mass b.mass) (kB * T) ‖v‖) :
    ∫ v', ∫ v, σ (reducedMass a.mass b.mass * ‖v - v'‖ ^ 2 / 2) * ‖v - v'‖ *
        maxwellian a.mass kB T n₁ u v * maxwellian b.mass kB T n₂ u v' =
      n₁ * n₂ * reactivity σ (reducedMass a.mass b.mass) (kB * T) := by
  have h := integral_relative_maxwellian a.mass_pos b.mass_pos kB hT hT (n₁ := n₁) (n₂ := n₂)
    (u₁ := u) (u₂ := u)
    (g := fun v => σ (reducedMass a.mass b.mass * ‖v‖ ^ 2 / 2) * ‖v‖)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by simpa only [sub_self, a.gaussianDistribution_relative_eq b kB hT] using hint)
  simp only [sub_self, a.gaussianDistribution_relative_eq b kB hT] at h
  exact h

end ClassicalMechanics.ChargedParticle
