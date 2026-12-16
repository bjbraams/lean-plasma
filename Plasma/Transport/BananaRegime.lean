/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
/-!

# Estimates for the banana regime

The width of trapped orbits and the size of the diffusion they cause.

## i. Overview

In a torus with the inverse aspect ratio `ε`, safety factor `q` and major radius `R₀`, particles of
the thermal speed `v` are trapped if their parallel velocity is less than about `√ε v`. Their bounce
time is of the order `q R₀ / (√ε v)`. Scattering by the small angle `√ε` removes a particle from the
trapped region in the time `ε / ν`, where `ν` is the rate of scattering by a large angle. The ratio
of the two times is the collisionality

`ν⋆ = ν q R₀ / (ε^(3/2) v)`.

For `ν⋆ < 1` the trapped particles complete their orbits, which have the width `q ρ / √ε` for the
gyroradius `ρ`. The estimate of a random walk takes the fraction `√ε` of trapped particles, the
width as the step and `ν / ε` as the rate. The result is the diffusion coefficient

`D = q² ρ² ν / ε^(3/2)`,

which is larger than the classical value `ρ² ν` by the factor `q² / ε^(3/2)`. The argument gives the
order of magnitude only. Numerical factors follow from the kinetic equation.

## ii. Key results

- `Plasma.bounceTime`, `Plasma.detrappingTime`, `Plasma.collisionality` : The time scales.
- `Plasma.collisionality_eq` : The collisionality as a ratio of times.
- `Plasma.randomWalkDiffusivity` : The estimate of a random walk.
- `Plasma.bananaDiffusivity_eq` : The diffusion coefficient.

## iii. Table of contents

- A. Time scales
- B. The random walk

## iv. References

* A. A. Galeev and R. Z. Sagdeev, Transport phenomena in a collisionless plasma in a toroidal
  magnetic system. [ref: galeev_sagdeev_1968]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

variable {ε ν q R₀ v ρ : ℝ}

/-!

## A. Time scales

-/

/-- The estimate `q R₀ / (√ε v)` of the bounce time. -/
noncomputable def bounceTime (ε q R₀ v : ℝ) : ℝ := q * R₀ / (√ε * v)

/-- The time `ε / ν` after which collisions remove a particle from the trapped region. -/
noncomputable def detrappingTime (ε ν : ℝ) : ℝ := ε / ν

/-- The collisionality `ν q R₀ / (ε^(3/2) v)`. -/
noncomputable def collisionality (ε ν q R₀ v : ℝ) : ℝ := ν * q * R₀ / (ε * √ε * v)

/-- The collisionality is the ratio of the bounce time and the detrapping time. -/
lemma collisionality_eq (ε ν q R₀ v : ℝ) :
    collisionality ε ν q R₀ v = bounceTime ε q R₀ v / detrappingTime ε ν := by
  rw [collisionality, bounceTime, detrappingTime, div_div_div_eq]
  congr 1 <;> ring

/-- Trapped particles complete their orbits between collisions if and only if the collisionality is
less than one. -/
lemma collisionality_lt_one_iff (hε : 0 < ε) (hν : 0 < ν) :
    collisionality ε ν q R₀ v < 1 ↔ bounceTime ε q R₀ v < detrappingTime ε ν := by
  rw [collisionality_eq]
  exact div_lt_one (div_pos hε hν)

/-!

## B. The random walk

-/

/-- The diffusion coefficient of a random walk in which the fraction `f` of the particles makes
steps of the length `d` at the rate `r`. -/
def randomWalkDiffusivity (f d r : ℝ) : ℝ := f * d ^ 2 * r

/-- The estimate `q ρ / √ε` of the width of a banana orbit. -/
noncomputable def bananaWidth (ε q ρ : ℝ) : ℝ := q * ρ / √ε

/-- The random walk of the trapped fraction `√ε` with the width of the orbit as the step and the
inverse detrapping time as the rate has the diffusion coefficient `q² ρ² ν / ε^(3/2)`. -/
lemma bananaDiffusivity_eq (hε : 0 < ε) :
    randomWalkDiffusivity (√ε) (bananaWidth ε q ρ) (detrappingTime ε ν)⁻¹ =
      q ^ 2 / (ε * √ε) * (ρ ^ 2 * ν) := by
  have h1 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have h2 : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  rw [randomWalkDiffusivity, bananaWidth, detrappingTime, inv_div, div_pow, h1]
  field_simp
  rw [h1]
  ring

end Plasma
