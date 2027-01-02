/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Basic
/-!

# The particle flux of a velocity distribution

The first moment of a velocity distribution.

## i. Overview

The particle flux `∫ v f dv` is the number of particles that cross a unit area per unit time. It is
defined for every distribution, whereas the mean velocity needs a density that is not zero.

## ii. Key results

- `KineticTheory.VelocityDistribution.particleFlux` : The particle flux `∫ v f dv`.
- `KineticTheory.VelocityDistribution.particleFlux_eq` : It is the density times the mean velocity.

## iii. Table of contents

- A. The particle flux

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 5.1,
  equation (5.1.5) on page 149 for the average velocity.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

namespace VelocityDistribution

/-!

## A. The particle flux

-/

/-- The particle flux `∫ v f dv`, defined by components. -/
noncomputable def particleFlux (f : VelocityDistribution) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ v, v i * f v

/-- The particle flux is the product of the density and the mean velocity. -/
lemma particleFlux_eq {f : VelocityDistribution} (hn : density f ≠ 0) :
    particleFlux f = density f • meanVelocity f := by
  ext i
  exact integral_apply_mul hn i

end VelocityDistribution

end KineticTheory
