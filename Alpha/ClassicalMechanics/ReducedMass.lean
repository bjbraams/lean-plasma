/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# The reduced mass

The reduced mass of two particles.

## i. Overview

The relative motion of two particles with the masses `m₁` and `m₂` that act on each other is that of
one particle with the reduced mass `m₁ m₂ / (m₁ + m₂)`.

## ii. Key results

- `ClassicalMechanics.reducedMass` : The reduced mass of two particles.

## iii. Table of contents

- A. The definition

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

/-!

## A. The definition

-/

/-- The reduced mass `m₁ m₂ / (m₁ + m₂)` of two particles with the masses `m₁` and `m₂`. -/
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

/-- The reduced mass of two particles of positive mass is positive. -/
lemma reducedMass_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : 0 < reducedMass m₁ m₂ :=
  div_pos (mul_pos hm₁ hm₂) (add_pos hm₁ hm₂)

end ClassicalMechanics
