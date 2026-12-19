/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The complete elliptic integral of the second kind

The definition as a function of the parameter and its continuity.

## i. Overview

The complete elliptic integral of the second kind is
`E(k) = ∫ φ in 0..π/2, √(1 - k sin² φ)`. The argument `k` is the parameter, the square of the
modulus, as for `Real.completeEllipticK` in Physlib. TauCeti has the same integral as a function of
the modulus under the name `legendreEc`.

## ii. Key results

- `Real.completeEllipticE` : The complete elliptic integral of the second kind.
- `Real.completeEllipticE_zero` : The value at zero.
- `Real.continuous_completeEllipticE` : Its continuity.

## iii. Table of contents

- A. The complete elliptic integral of the second kind

## iv. References

The definition is standard.
-/

@[expose] public section

namespace Real

/-!

## A. The complete elliptic integral of the second kind

-/

/-- The complete elliptic integral of the second kind as a function of the parameter `k`, which is
the square of the modulus. -/
noncomputable def completeEllipticE (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, √(1 - k * Real.sin φ ^ 2)

/-- The value at zero is `π / 2`. -/
lemma completeEllipticE_zero : completeEllipticE 0 = Real.pi / 2 := by
  simp [completeEllipticE]

/-- The complete elliptic integral of the second kind is continuous. -/
lemma continuous_completeEllipticE : Continuous completeEllipticE :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun k φ => √(1 - k * Real.sin φ ^ 2)) (by fun_prop) _ _

end Real
