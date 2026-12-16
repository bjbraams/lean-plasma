/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!

# Accumulation of impurities in a magnetized plasma

The density profile at which the friction on an impurity vanishes.

## i. Overview

A trace impurity with charge number `Z` collides with hydrogenic ions. The flux of the impurity
across the magnetic field is proportional to the friction between the two species in the direction
perpendicular to the field and to the gradients. In force balance with a common electric field the
difference of the flow velocities in that direction is proportional to the difference of
`p_Z' / (Z n_Z)` and `p_i' / n_i`, where a prime is the derivative along the gradient. The electric
field cancels. The friction also contains a thermal force, which is proportional to the temperature
gradient. The state without friction satisfies
`p_Z' / (Z n_Z) = p_i' / n_i + c T'`,
with a coefficient `c` that is supplied by a theory of the thermal force.

With a common temperature `T` the solution is
`n_Z / n_Z0 = (n_i / n_i0) ^ Z (T / T_0) ^ (Z (1 + c) - 1)`.
At uniform temperature the impurity density is therefore proportional to the power `Z` of the ion
density, and impurities of high charge accumulate at the maximum of the density. If
`Z (1 + c) < 1`, then a temperature that increases toward the centre opposes this accumulation.

## ii. Key results

- `Plasma.IsFrictionalEquilibrium` : The state without friction.
- `Plasma.IsFrictionalEquilibrium.density_ratio` : The impurity density.
- `Plasma.IsFrictionalEquilibrium.density_ratio_isothermal` : The case of uniform temperature.

## iii. Table of contents

- A. The equilibrium of friction
- B. The impurity density

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

/-!

## A. The equilibrium of friction

-/

/-- The densities `nZ` of an impurity with charge number `Z` and `ni` of hydrogenic ions are in
frictional equilibrium at the common temperature `T`, in units of energy. The coefficient of the
thermal force is `c`. The functions depend on one coordinate along the gradients. -/
structure IsFrictionalEquilibrium (Z c : ℝ) (nZ ni T : ℝ → ℝ) : Prop where
  /-- The impurity density is positive. -/
  impurity_pos : ∀ x, 0 < nZ x
  /-- The ion density is positive. -/
  ion_pos : ∀ x, 0 < ni x
  /-- The temperature is positive. -/
  temperature_pos : ∀ x, 0 < T x
  /-- The impurity density is differentiable. -/
  impurity_differentiable : Differentiable ℝ nZ
  /-- The ion density is differentiable. -/
  ion_differentiable : Differentiable ℝ ni
  /-- The temperature is differentiable. -/
  temperature_differentiable : Differentiable ℝ T
  /-- The diamagnetic flows and the thermal force are in balance. -/
  balance : ∀ x, deriv (fun x => nZ x * T x) x / (Z * nZ x) =
    deriv (fun x => ni x * T x) x / ni x + c * deriv T x

namespace IsFrictionalEquilibrium

variable {Z c : ℝ} {nZ ni T : ℝ → ℝ}

/-!

## B. The impurity density

-/

/-- The logarithmic derivatives of the densities and the temperature. -/
lemma logarithmic_balance (h : IsFrictionalEquilibrium Z c nZ ni T) (hZ : Z ≠ 0) (x : ℝ) :
    deriv nZ x / nZ x =
      Z * (deriv ni x / ni x) + (Z * (1 + c) - 1) * (deriv T x / T x) := by
  have h1 := h.balance x
  have hz := (h.impurity_pos x).ne'
  have hi := (h.ion_pos x).ne'
  have ht := (h.temperature_pos x).ne'
  rw [deriv_fun_mul (h.impurity_differentiable x) (h.temperature_differentiable x),
    deriv_fun_mul (h.ion_differentiable x) (h.temperature_differentiable x)] at h1
  field_simp at h1 ⊢
  linarith

/-- The impurity density at two positions in frictional equilibrium. -/
lemma density_ratio (h : IsFrictionalEquilibrium Z c nZ ni T) (hZ : Z ≠ 0) (x x₀ : ℝ) :
    nZ x / nZ x₀ = (ni x / ni x₀) ^ Z * (T x / T x₀) ^ (Z * (1 + c) - 1) := by
  have hd (y : ℝ) : HasDerivAt (fun y => Real.log (nZ y) -
      (Z * Real.log (ni y) + (Z * (1 + c) - 1) * Real.log (T y))) 0 y := by
    have h1 := (h.impurity_differentiable y).hasDerivAt.log (h.impurity_pos y).ne'
    have h2 := (h.ion_differentiable y).hasDerivAt.log (h.ion_pos y).ne'
    have h3 := (h.temperature_differentiable y).hasDerivAt.log (h.temperature_pos y).ne'
    refine (h1.sub ((h2.const_mul Z).add (h3.const_mul _))).congr_deriv ?_
    rw [h.logarithmic_balance hZ y, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv)
    x x₀
  have hz := h.impurity_pos
  have hi := h.ion_pos
  have ht := h.temperature_pos
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (hz x) (hz x₀))) (Set.mem_Ioi.mpr
    (mul_pos (Real.rpow_pos_of_pos (div_pos (hi x) (hi x₀)) _)
      (Real.rpow_pos_of_pos (div_pos (ht x) (ht x₀)) _))) ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos (hi x) (hi x₀)) _).ne'
    (Real.rpow_pos_of_pos (div_pos (ht x) (ht x₀)) _).ne',
    Real.log_rpow (div_pos (hi x) (hi x₀)), Real.log_rpow (div_pos (ht x) (ht x₀)),
    Real.log_div (hz x).ne' (hz x₀).ne', Real.log_div (hi x).ne' (hi x₀).ne',
    Real.log_div (ht x).ne' (ht x₀).ne']
  linarith

/-- At uniform temperature the impurity density is proportional to the power `Z` of the ion
density. -/
lemma density_ratio_isothermal (h : IsFrictionalEquilibrium Z c nZ ni T) (hZ : Z ≠ 0)
    {x x₀ : ℝ} (hT : T x = T x₀) : nZ x / nZ x₀ = (ni x / ni x₀) ^ Z := by
  rw [h.density_ratio hZ, hT, div_self (h.temperature_pos x₀).ne', Real.one_rpow, mul_one]

end IsFrictionalEquilibrium

end Plasma
