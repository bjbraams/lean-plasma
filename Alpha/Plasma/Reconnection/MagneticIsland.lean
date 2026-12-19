/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
/-!

# The width of a magnetic island

The distance between the separatrices around a resonant magnetic surface.

## i. Overview

Near a resonant magnetic surface a small helical perturbation of the magnetic field opens a chain of
magnetic islands. The field lines lie on the level sets of `a x² / 2 - b cos α`, where `x` is a
flux label measured from the resonant surface and `α` is the helical angle. The constant `a`
expresses the magnetic shear and `b` the amplitude of the perturbation. The separatrix passes
through the X-points at `x = 0`, `α = π` and encloses the islands. Its full width in `x` is
`4 √(b / a)`, so that the width grows with the square root of the perturbation.

## ii. Key results

- `Plasma.islandFunction` : The function that is constant along field lines.
- `Plasma.islandFunction_eq_separatrix_iff` : The shape of the separatrix.
- `Plasma.range_separatrix` : The values of `x` on the separatrix fill an interval of length
  `4 √(b / a)`.

## iii. Table of contents

- A. The separatrix
- B. The width

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

/-!

## A. The separatrix

-/

/-- The function `a x² / 2 - b cos α` that is constant along the field lines near a resonant
surface. -/
noncomputable def islandFunction (a b x α : ℝ) : ℝ := a * x ^ 2 / 2 - b * Real.cos α

/-- The half-width `2 √(b / a)` of the separatrix. -/
noncomputable def islandHalfWidth (a b : ℝ) : ℝ := 2 * √(b / a)

variable {a b : ℝ}

/-- The squared half-width of the separatrix is `4 b / a`. -/
lemma islandHalfWidth_sq (ha : 0 < a) (hb : 0 < b) : islandHalfWidth a b ^ 2 = 4 * b / a := by
  rw [islandHalfWidth, mul_pow, Real.sq_sqrt (div_pos hb ha).le]
  ring

/-- The separatrix, which is the level set through the X-point at `x = 0` and `α = π`, is given by
`x = ± w cos (α / 2)` with the half-width `w`. -/
lemma islandFunction_eq_separatrix_iff (ha : 0 < a) (hb : 0 < b) (x α : ℝ) :
    islandFunction a b x α = islandFunction a b 0 Real.pi ↔
      x ^ 2 = (islandHalfWidth a b * Real.cos (α / 2)) ^ 2 := by
  have hα : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ α two_ne_zero]
  rw [mul_pow, islandHalfWidth_sq ha hb, islandFunction, islandFunction, Real.cos_pi, hα,
    div_mul_eq_mul_div, eq_div_iff ha.ne']
  constructor <;> intro h <;> linarith

/-!

## B. The width

-/

/-- The values of `x` on the separatrix fill the interval between `-w` and `w`, whose length
`4 √(b / a)` is the width of the island. -/
lemma range_separatrix (ha : 0 < a) (hb : 0 < b) :
    {x | ∃ α, islandFunction a b x α = islandFunction a b 0 Real.pi} =
      Set.Icc (-islandHalfWidth a b) (islandHalfWidth a b) := by
  have hw : 0 < islandHalfWidth a b := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hb ha))
  ext x
  simp only [Set.mem_ofPred_eq, islandFunction_eq_separatrix_iff ha hb, Set.mem_Icc]
  constructor
  · rintro ⟨α, h⟩
    apply abs_le.mp
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).mp h, abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (Real.abs_cos_le_one _)
  · rintro ⟨h1, h2⟩
    refine ⟨2 * Real.arccos (x / islandHalfWidth a b), ?_⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos, mul_div_cancel₀ _ hw.ne']
    · rwa [le_div_iff₀ hw, neg_one_mul]
    · rwa [div_le_one hw]

end Plasma
