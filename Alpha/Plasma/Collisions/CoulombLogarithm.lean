/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!

# The Coulomb logarithm

The logarithm of the ratio of the largest to the smallest impact parameter of Coulomb collisions.

## i. Overview

The effect of many distant collisions between charged particles grows with the logarithm of the
range of the impact parameters. The largest impact parameter is of the order of the Debye length,
beyond which the charges are screened. The smallest one is set by collisions with a large deflection
or by quantum mechanics. Here the two values are given, and the logarithm is defined.

## ii. Key results

- `Plasma.CoulombCutoff` : The range of the impact parameters.
- `Plasma.CoulombCutoff.coulombLog` : The Coulomb logarithm.

## iii. Table of contents

- A. The range of the impact parameters

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 34, on the Coulomb
  logarithm. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

/-!

## A. The range of the impact parameters

-/

/-- The range of impact parameters that contribute to Coulomb collisions, from `bMin` to `bMax`. -/
structure CoulombCutoff where
  /-- The smallest impact parameter. -/
  bMin : ℝ
  /-- The largest impact parameter. -/
  bMax : ℝ
  /-- The smallest impact parameter is positive. -/
  bMin_pos : 0 < bMin
  /-- The smallest impact parameter is less than the largest. -/
  bMin_lt_bMax : bMin < bMax

/-- The Coulomb logarithm `log (bMax / bMin)`. -/
noncomputable def CoulombCutoff.coulombLog (b : CoulombCutoff) : ℝ := Real.log (b.bMax / b.bMin)

/-- The Coulomb logarithm is positive. -/
lemma CoulombCutoff.coulombLog_pos (b : CoulombCutoff) : 0 < b.coulombLog :=
  Real.log_pos ((one_lt_div b.bMin_pos).mpr b.bMin_lt_bMax)

end Plasma
