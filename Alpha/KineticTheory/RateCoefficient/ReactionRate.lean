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

- `KineticTheory.TwoBodyReaction` : A reaction of two species with its cross section.
- `KineticTheory.TwoBodyReaction.rate` : The reaction rate.
- `KineticTheory.TwoBodyReaction.rate_maxwellian` : The reaction rate of two Maxwellians.
- `KineticTheory.TwoBodyReaction.rate_maxwellian_le` : At fixed total density an equal mixture has
  the largest reaction rate.

## iii. Table of contents

- A. Reactions of two species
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

## A. Reactions of two species

-/

/-- A reaction of two different species of particles, given by their masses and the cross section.
The cross section is a function of the kinetic energy of the relative motion. -/
structure TwoBodyReaction where
  /-- The mass of a particle of the first species. -/
  mass₁ : ℝ
  /-- The mass of a particle of the second species. -/
  mass₂ : ℝ
  /-- The cross section as a function of the kinetic energy of the relative motion. -/
  crossSection : ℝ → ℝ
  /-- The mass of a particle of the first species is positive. -/
  mass₁_pos : 0 < mass₁
  /-- The mass of a particle of the second species is positive. -/
  mass₂_pos : 0 < mass₂
  /-- The cross section is a measurable function of the energy. -/
  measurable_crossSection : Measurable crossSection
  /-- The cross section is not negative. -/
  crossSection_nonneg : ∀ ε, 0 ≤ ε → 0 ≤ crossSection ε

namespace TwoBodyReaction

variable (r : TwoBodyReaction)

/-- The reduced mass of the two particles. -/
noncomputable def reducedMass : ℝ := ClassicalMechanics.reducedMass r.mass₁ r.mass₂

/-- The reduced mass is positive. -/
lemma reducedMass_pos : 0 < r.reducedMass :=
  ClassicalMechanics.reducedMass_pos r.mass₁_pos r.mass₂_pos

/-- The number of reactions per unit volume and time of particles with the velocity distributions
`f₁` and `f₂`. -/
noncomputable def rate (f₁ f₂ : VelocityDistribution) : ℝ :=
  ∫ v', ∫ v, r.crossSection (r.reducedMass * ‖v - v'‖ ^ 2 / 2) * ‖v - v'‖ * f₁ v * f₂ v'

/-- The reactivity `⟨σ v⟩` of two Maxwellian species with the temperature `T` and the same mean
velocity. -/
noncomputable def reactivity (kB : BoltzmannConstant) (T : Temperature) : ℝ :=
  KineticTheory.reactivity r.reducedMass kB T r.crossSection

/-- The reactivity is not negative. -/
lemma reactivity_nonneg (kB : BoltzmannConstant) {T : Temperature} (hT : 0 < (T : ℝ)) :
    0 ≤ r.reactivity kB T :=
  KineticTheory.reactivity_nonneg r.reducedMass_pos kB hT r.crossSection_nonneg

/-!

## B. The reaction rate of two Maxwellians

-/

variable (kB : BoltzmannConstant) {T : Temperature} (hT : 0 < (T : ℝ)) (n₁ n₂ : ℝ)
  (u : EuclideanSpace ℝ (Fin 3)) (hint : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
    r.crossSection (r.reducedMass * ‖v‖ ^ 2 / 2) * ‖v‖ * maxwellian r.reducedMass kB T 1 0 v)

include hT hint

/-- For two Maxwellians with the same temperature and the same mean velocity the reaction rate is
the product of the densities and the reactivity. -/
lemma rate_maxwellian :
    r.rate (maxwellian r.mass₁ kB T n₁ u) (maxwellian r.mass₂ kB T n₂ u) =
      n₁ * n₂ * r.reactivity kB T := by
  have hσ := r.measurable_crossSection
  have h := integral_relative_maxwellian_reducedMass r.mass₁_pos r.mass₂_pos kB hT (n₁ := n₁)
    (n₂ := n₂) (u₁ := u) (u₂ := u)
    (g := fun v => r.crossSection (r.reducedMass * ‖v‖ ^ 2 / 2) * ‖v‖)
    (Measurable.aestronglyMeasurable (by fun_prop)) (by simp only [sub_self]; exact hint)
  rw [sub_self] at h
  exact h

/-!

## C. The optimal mixture

-/

/-- Among all mixtures of two Maxwellian species with the same total density the equal mixture has
the largest reaction rate. -/
lemma rate_maxwellian_le :
    r.rate (maxwellian r.mass₁ kB T n₁ u) (maxwellian r.mass₂ kB T n₂ u) ≤
      r.rate (maxwellian r.mass₁ kB T ((n₁ + n₂) / 2) u)
        (maxwellian r.mass₂ kB T ((n₁ + n₂) / 2) u) := by
  rw [r.rate_maxwellian kB hT _ _ u hint, r.rate_maxwellian kB hT _ _ u hint]
  refine mul_le_mul_of_nonneg_right ?_ (r.reactivity_nonneg kB hT)
  linarith [sq_nonneg (n₁ - n₂)]

/-- If the reactivity is not zero then only the equal mixture attains the largest reaction rate at
fixed total density. -/
lemma rate_maxwellian_eq_iff (hne : r.reactivity kB T ≠ 0) :
    r.rate (maxwellian r.mass₁ kB T n₁ u) (maxwellian r.mass₂ kB T n₂ u) =
      r.rate (maxwellian r.mass₁ kB T ((n₁ + n₂) / 2) u)
        (maxwellian r.mass₂ kB T ((n₁ + n₂) / 2) u) ↔ n₁ = n₂ := by
  rw [r.rate_maxwellian kB hT _ _ u hint, r.rate_maxwellian kB hT _ _ u hint, mul_left_inj' hne,
    ← sub_eq_zero (a := n₁), ← sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

end TwoBodyReaction

end KineticTheory
