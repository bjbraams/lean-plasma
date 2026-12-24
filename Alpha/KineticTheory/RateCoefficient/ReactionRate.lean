/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.Maxwellian.RelativeVelocity
public import Alpha.KineticTheory.RateCoefficient.Reactivity
/-!

# The reaction rate of two species

The number of reactions per unit volume and time of particles with given velocity distributions.

## i. Overview

The number of reactions of two species per unit volume and time is an integral over both velocities
of the cross section, the relative speed and the two velocity distributions. The cross section is a
function of the kinetic energy of the relative motion.

For Maxwellians with the same temperature and the same mean velocity the relative velocity has the
Maxwellian distribution of a particle with the reduced mass. The rate is then the product of the two
densities and the reactivity. At fixed total density it is largest for equal densities.

The two species are different. For reactions among the particles of one species the integral counts
each pair twice, and the rate is half of the integral.

## ii. Key results

- `KineticTheory.reactionRate` : The reaction rate of two species.
- `KineticTheory.reactionRate_maxwellian` : The reaction rate of two Maxwellians.
- `KineticTheory.reactionRate_maxwellian_le` : At fixed total density an equal mixture has the
  largest reaction rate.

## iii. Table of contents

- A. The reaction rate
- B. The reaction rate of two Maxwellians
- C. The optimal mixture

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, section 3.3, page 44, for the reaction rate as
  an integral over both velocities, and equation (3.15) for the factor one half in reactions of like
  particles. [ref: freidberg_2007]
* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition, section
  5.3, equation (5.3, 1) on page 89, for the distribution of the relative speed in collisions.
  [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory VelocityDistribution

/-!

## A. The reaction rate

-/

/-- The number of reactions per unit volume and time of two different species with the particle
masses `m₁` and `m₂` and the velocity distributions `f₁` and `f₂`. The cross section `σ` is a
function of the kinetic energy of the relative motion. -/
noncomputable def reactionRate (m₁ m₂ : ℝ) (σ : ℝ → ℝ) (f₁ f₂ : VelocityDistribution) : ℝ :=
  ∫ v', ∫ v, σ (reducedMass m₁ m₂ * ‖v - v'‖ ^ 2 / 2) * ‖v - v'‖ * f₁ v * f₂ v'

/-!

## B. The reaction rate of two Maxwellians

-/

variable {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (kB : BoltzmannConstant) {T : Temperature}
  (hT : 0 < (T : ℝ)) (n₁ n₂ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {σ : ℝ → ℝ} (hσ : Measurable σ)
  (hint : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
    σ (reducedMass m₁ m₂ * ‖v‖ ^ 2 / 2) * ‖v‖ * maxwellian (reducedMass m₁ m₂) kB T 1 0 v)

include hm₁ hm₂ hT hσ hint

/-- For two Maxwellians with the same temperature and the same mean velocity the reaction rate is
the product of the densities and the reactivity for the reduced mass. -/
lemma reactionRate_maxwellian :
    reactionRate m₁ m₂ σ (maxwellian m₁ kB T n₁ u) (maxwellian m₂ kB T n₂ u) =
      n₁ * n₂ * reactivity (reducedMass m₁ m₂) kB T σ := by
  have h := integral_relative_maxwellian_reducedMass hm₁ hm₂ kB hT (n₁ := n₁) (n₂ := n₂)
    (u₁ := u) (u₂ := u) (g := fun v => σ (reducedMass m₁ m₂ * ‖v‖ ^ 2 / 2) * ‖v‖)
    (Measurable.aestronglyMeasurable (by fun_prop)) (by simpa only [sub_self] using hint)
  rw [sub_self] at h
  exact h

/-!

## C. The optimal mixture

-/

/-- Among all mixtures of two Maxwellian species with the same total density the equal mixture has
the largest reaction rate. -/
lemma reactionRate_maxwellian_le (hσ0 : ∀ ε, 0 ≤ ε → 0 ≤ σ ε) :
    reactionRate m₁ m₂ σ (maxwellian m₁ kB T n₁ u) (maxwellian m₂ kB T n₂ u) ≤
      reactionRate m₁ m₂ σ (maxwellian m₁ kB T ((n₁ + n₂) / 2) u)
        (maxwellian m₂ kB T ((n₁ + n₂) / 2) u) := by
  rw [reactionRate_maxwellian hm₁ hm₂ kB hT _ _ u hσ hint,
    reactionRate_maxwellian hm₁ hm₂ kB hT _ _ u hσ hint]
  refine mul_le_mul_of_nonneg_right ?_ (reactivity_nonneg (reducedMass_pos hm₁ hm₂) kB hT hσ0)
  linarith [sq_nonneg (n₁ - n₂)]

/-- If the reactivity is not zero then only the equal mixture attains the largest reaction rate at
fixed total density. -/
lemma reactionRate_maxwellian_eq_iff (hne : reactivity (reducedMass m₁ m₂) kB T σ ≠ 0) :
    reactionRate m₁ m₂ σ (maxwellian m₁ kB T n₁ u) (maxwellian m₂ kB T n₂ u) =
      reactionRate m₁ m₂ σ (maxwellian m₁ kB T ((n₁ + n₂) / 2) u)
        (maxwellian m₂ kB T ((n₁ + n₂) / 2) u) ↔ n₁ = n₂ := by
  rw [reactionRate_maxwellian hm₁ hm₂ kB hT _ _ u hσ hint,
    reactionRate_maxwellian hm₁ hm₂ kB hT _ _ u hσ hint, mul_left_inj' hne,
    ← sub_eq_zero (a := n₁), ← sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

end KineticTheory
