/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Reconnection.MagneticIsland
/-!

# The overlap of magnetic islands

The ratio of island widths to the distance between neighbouring resonances.

## i. Overview

Two perturbations that are resonant at the neighbouring radii `r₁ < r₂` open islands with the half
widths `w₁` and `w₂`. The Chirikov parameter `(w₁ + w₂) / (r₂ - r₁)` compares the sum of the half
widths with the distance between the resonances. It is at least one exactly if the radial ranges of
the two islands, each computed without the other, have a common point.

That the surfaces between the islands are destroyed in this case, so that the field lines become
stochastic, is a heuristic criterion.

## ii. Key results

- `Plasma.chirikovParameter` : The Chirikov parameter.
- `Plasma.one_le_chirikovParameter_iff` : The overlap of the radial ranges.
- `Plasma.chirikovParameter_island` : The parameter for the widths of the separatrices.

## iii. Table of contents

- A. The Chirikov parameter

## iv. References

* B. V. Chirikov, A universal instability of many-dimensional oscillator systems.
  [ref: chirikov_1979]
-/

@[expose] public section

namespace Plasma

variable {r₁ r₂ w₁ w₂ : ℝ}

/-!

## A. The Chirikov parameter

-/

/-- The Chirikov parameter `(w₁ + w₂) / (r₂ - r₁)` of two islands with the half widths `w₁` and `w₂`
at the radii `r₁` and `r₂`. -/
noncomputable def chirikovParameter (r₁ r₂ w₁ w₂ : ℝ) : ℝ := (w₁ + w₂) / (r₂ - r₁)

/-- The Chirikov parameter is at least one if and only if the radial ranges of the islands have a
common point. -/
lemma one_le_chirikovParameter_iff (hr : r₁ < r₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    1 ≤ chirikovParameter r₁ r₂ w₁ w₂ ↔
      (Set.Icc (r₁ - w₁) (r₁ + w₁) ∩ Set.Icc (r₂ - w₂) (r₂ + w₂)).Nonempty := by
  rw [chirikovParameter, one_le_div (sub_pos.mpr hr)]
  constructor
  · intro h
    refine ⟨max (r₁ - w₁) (r₂ - w₂), ⟨le_max_left _ _, max_le ?_ ?_⟩, ⟨le_max_right _ _,
      max_le ?_ ?_⟩⟩ <;> linarith
  · rintro ⟨x, ⟨_, h1⟩, ⟨h2, _⟩⟩
    linarith

/-- The Chirikov parameter of the islands with the functions `a₁ x² / 2 - b₁ cos α` and
`a₂ x² / 2 - b₂ cos α`. -/
lemma chirikovParameter_island (r₁ r₂ a₁ b₁ a₂ b₂ : ℝ) :
    chirikovParameter r₁ r₂ (islandHalfWidth a₁ b₁) (islandHalfWidth a₂ b₂) =
      2 * (√(b₁ / a₁) + √(b₂ / a₂)) / (r₂ - r₁) := by
  rw [chirikovParameter, islandHalfWidth, islandHalfWidth, mul_add]

end Plasma
