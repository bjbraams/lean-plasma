/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Fusion.Reactivity
public import Plasma.VelocityDistribution.RelativeVelocity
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

- `Plasma.Species.gaussianDistribution_relative_eq` : The distribution of the relative velocity.
- `Plasma.Species.reactionRate_eq_reactivity` : The reaction rate for equal temperatures.

## iii. Table of contents

- A. The reaction rate

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal reactivities.
  [ref: bosch_hale_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open MeasureTheory ProbabilityTheory InnerProductSpace VelocityDistribution
open scoped NNReal

namespace Species

variable (a b : Species) (kB : BoltzmannConstant)

/-!

## A. The reaction rate

-/

/-- For equal temperatures and equal mean velocities the distribution of the relative velocity is
the Maxwellian with the reduced mass. -/
lemma gaussianDistribution_relative_eq {T : Temperature} (hT : 0 < (T : ℝ))
    (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianDistribution 1 0 (fun _ => a.velocityVariance kB T + b.velocityVariance kB T) v =
      relativeMaxwellian (a.reducedMass b) (kB * T) ‖v‖ := by
  have hm := a.reducedMass_pos b
  have hkT : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hw := a.velocityVariance_add b kB T
  set m := a.reducedMass b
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
    (hint : Integrable fun v : EuclideanSpace ℝ (Fin 3) => σ (a.reducedMass b * ‖v‖ ^ 2 / 2) * ‖v‖ *
      relativeMaxwellian (a.reducedMass b) (kB * T) ‖v‖) :
    ∫ v', ∫ v, σ (a.reducedMass b * ‖v - v'‖ ^ 2 / 2) * ‖v - v'‖ *
        a.maxwellian kB T n₁ u v * b.maxwellian kB T n₂ u v' =
      n₁ * n₂ * reactivity σ (a.reducedMass b) (kB * T) := by
  have h := a.integral_relative_maxwellian b kB hT hT (n₁ := n₁) (n₂ := n₂) (u₁ := u) (u₂ := u)
    (g := fun v => σ (a.reducedMass b * ‖v‖ ^ 2 / 2) * ‖v‖)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by simpa only [sub_self, a.gaussianDistribution_relative_eq b kB hT] using hint)
  simp only [sub_self, a.gaussianDistribution_relative_eq b kB hT] at h
  exact h

end Species

end Plasma
