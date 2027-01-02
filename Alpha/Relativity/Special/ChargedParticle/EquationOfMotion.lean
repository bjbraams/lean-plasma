/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Relativity.Special.ChargedParticle.EquationOfMotion
/-!

# Relativistic motion in a set of times

Solutions of the relativistic equation of motion at the times in a given set.

## i. Overview

`ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory` describes motion at all times. Some
motion cannot be continued to all times, for example that of a particle that radiates with the
Landau–Lifshitz force, followed backward in time. This module defines the corresponding notion for a
set of times.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectoryOn` : Solutions at the times in a
  given set.

## iii. Table of contents

- A. Solutions in a set of times

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 12.1, equation
  (12.1) on page 579 for the equation of motion. Gaussian units are used there. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open Time Space

/-!

## A. Solutions in a set of times

-/

/-- The position `x` and the momentum `p` are a relativistic trajectory of the particle `s`
under the force `F t x v` at the times in the set `I`. This is needed for motion that cannot be
continued to all times. -/
structure IsRelativisticTrajectoryOn (s : ChargedParticle) (c : SpeedOfLight)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (I : Set Time)
    (x : Time → Space) (p : Time → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiableAt_position : ∀ t ∈ I, DifferentiableAt ℝ x t
  /-- The momentum is a differentiable function of time. -/
  differentiableAt_momentum : ∀ t ∈ I, DifferentiableAt ℝ p t
  /-- The rate of change of the position is the velocity `p / (γ m)`. -/
  velocity_eq : ∀ t ∈ I, ∂ₜᵥ x t = s.relativisticVelocity c (p t)
  /-- The rate of change of the momentum is the force. -/
  newton_second_law : ∀ t ∈ I, ∂ₜ p t = F t (x t) (∂ₜᵥ x t)

/-- A relativistic trajectory is a relativistic trajectory at all times. -/
lemma isRelativisticTrajectoryOn_univ {s : ChargedParticle} {c : SpeedOfLight}
    {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)} :
    s.IsRelativisticTrajectoryOn c F Set.univ x p ↔ s.IsRelativisticTrajectory c F x p :=
  ⟨fun h => ⟨fun t => h.1 t trivial, fun t => h.2 t trivial, fun t => h.3 t trivial,
    fun t => h.4 t trivial⟩, fun h => ⟨fun t _ => h.1 t, fun t _ => h.2 t, fun t _ => h.3 t,
    fun t _ => h.4 t⟩⟩

end ClassicalMechanics.ChargedParticle
