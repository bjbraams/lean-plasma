/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!

# A fluid model of the bootstrap current and the Ware pinch

The current driven by the pressure gradient and the inward flux it is related to.

## i. Overview

In the banana regime the trapped electrons cannot follow a parallel flow through the variation of
the magnetic field along the field lines. The collisions of the passing electrons with them act
like a parallel viscosity. In a simple fluid model the mean parallel velocity `u` of the electrons
relative to the ions satisfies the average balance of parallel momentum

`m μ (u + V) + m ν u = -e E`, with the diamagnetic flow `V = -p' / (e n B)`.

Here `ν` is the rate of the friction with the ions, `μ` the rate of viscous damping, `p'` the
pressure gradient, `B` the poloidal magnetic field and `E` the parallel electric field. For the
fraction `f` of trapped electrons the model takes `μ / ν = f / (1 - f)`.

The current density `j = -e n u` is the sum of a conductive part with the conductivity
`(1 - f) e² n / (m ν)` and of the bootstrap current `-f p' / B`.

In an axisymmetric torus the viscosity does not contribute to the average balance of toroidal
momentum, `-e n E - e Γ B - m n ν u = 0`. This determines the radial particle flux `Γ`. Its part
that is proportional to the electric field is the Ware pinch `-f n E / B`. In terms of the forces
`E` and `-p' / n` the coefficients of the bootstrap current and of the Ware pinch have the same
magnitude `f n / B` and opposite signs. Both forces are even under the reversal of time, and the
coefficients are odd in the magnetic field. The result therefore agrees with the reciprocity of
Onsager and Casimir, in which the field is reversed in one of the two coefficients.

The model is a closure. Coefficients that are valid for all collision rates and shapes of the plasma
follow from the kinetic equation, and fitted formulas for them have a limited domain of validity.

## ii. Key results

- `Plasma.IsElectronMomentumBalance` : The two balance equations of the model.
- `Plasma.IsElectronMomentumBalance.current_eq` : The conductive and the bootstrap current.
- `Plasma.IsElectronMomentumBalance.flux_eq` : The Ware pinch and the diffusion.

## iii. Table of contents

- A. The balance of momentum
- B. The current and the radial flux

## iv. References

* R. J. Bickerton, J. W. Connor and J. B. Taylor, Diffusion driven plasma currents and bootstrap
  tokamak. [ref: bickerton_connor_taylor_1971]
* A. A. Ware, Pinch effect for trapped particles in a tokamak. [ref: ware_1970]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

/-!

## A. The balance of momentum

-/

/-- The balance of the parallel and of the toroidal momentum of electrons with the density `n`, the
mass `m` and the charge `-e`. The fraction of trapped electrons is `f`, the collision rate with the
ions `ν`, the poloidal magnetic field `B`, the electric field `E` and the pressure gradient `p'`.
The electrons have the parallel velocity `u` relative to the ions and the radial flux `Γ`. -/
structure IsElectronMomentumBalance (n m e f ν B E p' u Γ : ℝ) : Prop where
  /-- The viscous force, the friction and the electric force along the magnetic field. -/
  parallel : m * (ν * (f / (1 - f))) * (u + -p' / (e * n * B)) + m * ν * u = -(e * E)
  /-- The electric force, the magnetic force and the friction in the toroidal direction. -/
  toroidal : -(e * n * E) - e * Γ * B - m * n * ν * u = 0

namespace IsElectronMomentumBalance

variable {n m e f ν B E p' u Γ : ℝ}

/-!

## B. The current and the radial flux

-/

/-- The current density is the sum of the conductive current, which the trapped electrons reduce by
the factor `1 - f`, and of the bootstrap current `-f p' / B`. -/
lemma current_eq (h : IsElectronMomentumBalance n m e f ν B E p' u Γ) (hn : n ≠ 0) (hm : m ≠ 0)
    (he : e ≠ 0) (hf : 1 - f ≠ 0) (hν : ν ≠ 0) (hB : B ≠ 0) :
    -(e * n * u) = (1 - f) * (e ^ 2 * n / (m * ν)) * E + f * n / B * (-p' / n) := by
  have h1 := h.parallel
  field_simp at h1 ⊢
  linear_combination -h1

/-- The radial flux is the sum of the Ware pinch `-f n E / B` and of the diffusion down the pressure
gradient. -/
lemma flux_eq (h : IsElectronMomentumBalance n m e f ν B E p' u Γ) (hn : n ≠ 0) (hm : m ≠ 0)
    (he : e ≠ 0) (hf : 1 - f ≠ 0) (hν : ν ≠ 0) (hB : B ≠ 0) :
    Γ = -(f * n / B) * E + f * n * m * ν / (e ^ 2 * B ^ 2) * (-p' / n) := by
  have h1 := h.current_eq hn hm he hf hν hB
  have h2 : Γ = (-(e * n * E) + m * ν / e * (-(e * n * u))) / (e * B) := by
    rw [eq_div_iff (mul_ne_zero he hB)]
    have := h.toroidal
    field_simp
    linear_combination -this
  rw [h2, h1]
  field_simp
  ring

end IsElectronMomentumBalance

end Plasma
