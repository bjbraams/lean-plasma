/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
/-!

# Reconnection in a Sweet–Parker layer

The rate of steady reconnection in a long thin current layer.

## i. Overview

Two regions with opposite magnetic fields are in contact in a thin layer of half-length `L` and
half-thickness `δ`. Plasma enters the layer with the speed `v_in` and leaves it along the layer with
the Alfvén speed `v_A`. In a steady state of an incompressible plasma the conservation of mass
requires `v_in L = v_A δ`. The resistivity balances the inflow of magnetic flux,
`v_in = η / (μ₀ δ)`. Both relations are estimates that assume uniform profiles in the layer. They
give `δ / L = v_in / v_A = S^(-1/2)` with the Lundquist number `S = μ₀ L v_A / η`.

If both balances only hold up to a factor between `1 / r` and `r`, then the results hold up to
the same factor.

## ii. Key results

- `Plasma.lundquistNumber` : The Lundquist number.
- `Plasma.sweetParker_iff` : The thickness of the layer and the inflow speed.
- `Plasma.sweetParker_bounds` : The effect of uncertain factors in the balances.

## iii. Table of contents

- A. The balances of the layer
- B. Uncertain factors

## iv. References

* P. A. Sweet, The neutral point theory of solar flares. [ref: sweet_1958]
* E. N. Parker, Sweet's mechanism for merging magnetic fields in conducting fluids.
  [ref: parker_1957]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

/-- The Lundquist number `μ₀ L v_A / η` for the length `L`, the Alfvén speed `v_A` and the
resistivity `η`. -/
noncomputable def lundquistNumber (𝓕 : FreeSpace) (L vA η : ℝ) : ℝ := 𝓕.μ₀ * L * vA / η

variable {𝓕 : FreeSpace} {L vA η δ vin : ℝ}

/-!

## A. The balances of the layer

-/

/-- With the factors `a` and `b` in the balances of mass and magnetic flux the relative thickness of
the layer is `√(b / a) S^(-1/2)`, and the inflow speed is `√(a b) v_A S^(-1/2)`. -/
lemma sweetParker_factors {a b : ℝ} (hL : 0 < L) (hvA : 0 < vA) (hη : 0 < η)
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hmass : vin * L = a * (vA * δ))
    (hflux : vin = b * (η / (𝓕.μ₀ * δ))) :
    δ / L = √(b / a) / √(lundquistNumber 𝓕 L vA η) ∧
      vin / vA = √(a * b) / √(lundquistNumber 𝓕 L vA η) := by
  have hμ := 𝓕.μ₀_pos
  have hS : 0 < lundquistNumber 𝓕 L vA η := by rw [lundquistNumber]; positivity
  have hvin : 0 < vin := by rw [hflux]; positivity
  have h1 : b * η * L = a * vA * 𝓕.μ₀ * δ ^ 2 := by
    rw [hflux] at hmass
    field_simp at hmass
    linarith
  constructor
  · rw [← Real.sqrt_div (by positivity), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity), lundquistNumber]
    field_simp
    linarith
  · rw [← Real.sqrt_div (by positivity), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity), lundquistNumber, hflux]
    field_simp
    linarith

/-- The balances of mass and magnetic flux hold if and only if the relative thickness of the layer
and the ratio of the inflow speed to the Alfvén speed are both `S^(-1/2)`. -/
lemma sweetParker_iff (hL : 0 < L) (hvA : 0 < vA) (hη : 0 < η) (hδ : 0 < δ) :
    (vin * L = vA * δ ∧ vin = η / (𝓕.μ₀ * δ)) ↔
      δ / L = 1 / √(lundquistNumber 𝓕 L vA η) ∧ vin / vA = 1 / √(lundquistNumber 𝓕 L vA η) := by
  have hμ := 𝓕.μ₀_pos
  constructor
  · rintro ⟨h1, h2⟩
    have h := sweetParker_factors hL hvA hη hδ one_pos one_pos (h1.trans (one_mul _).symm)
      (h2.trans (one_mul _).symm)
    simpa using h
  · rintro ⟨h1, h2⟩
    have hS : 0 < lundquistNumber 𝓕 L vA η := by rw [lundquistNumber]; positivity
    have h3 : vin * L = vA * δ := by
      rw [← h1, div_eq_div_iff hvA.ne' hL.ne'] at h2
      linarith
    refine ⟨h3, ?_⟩
    have h4 : (δ / L) ^ 2 * lundquistNumber 𝓕 L vA η = 1 := by
      rw [h1, div_pow, one_pow, Real.sq_sqrt hS.le, one_div, inv_mul_cancel₀ hS.ne']
    rw [lundquistNumber] at h4
    field_simp at h4
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ hL.ne' ?_
    linear_combination 𝓕.μ₀ * δ * h3 + h4

/-!

## B. Uncertain factors

-/

/-- If the balances of mass and magnetic flux hold up to factors between `1 / r` and `r`, then the
relative thickness of the layer and the relative inflow speed agree with `S^(-1/2)` up to a factor
between `1 / r` and `r`. -/
lemma sweetParker_bounds {a b r : ℝ} (hL : 0 < L) (hvA : 0 < vA) (hη : 0 < η)
    (hδ : 0 < δ) (hr : 0 < r) (ha : a ∈ Set.Icc (1 / r) r) (hb : b ∈ Set.Icc (1 / r) r)
    (hmass : vin * L = a * (vA * δ)) (hflux : vin = b * (η / (𝓕.μ₀ * δ))) :
    δ / L * √(lundquistNumber 𝓕 L vA η) ∈ Set.Icc (1 / r) r ∧
      vin / vA * √(lundquistNumber 𝓕 L vA η) ∈ Set.Icc (1 / r) r := by
  have hμ := 𝓕.μ₀_pos
  have hS : 0 < √(lundquistNumber 𝓕 L vA η) := by rw [lundquistNumber]; positivity
  have hr' : 0 < 1 / r := one_div_pos.mpr hr
  have ha0 : 0 < a := hr'.trans_le ha.1
  have hb0 : 0 < b := hr'.trans_le hb.1
  have ha1 : 1 ≤ a * r := by rw [← div_le_iff₀ hr]; exact ha.1
  have hb1 : 1 ≤ b * r := by rw [← div_le_iff₀ hr]; exact hb.1
  obtain ⟨h1, h2⟩ := sweetParker_factors hL hvA hη hδ ha0 hb0 hmass hflux
  rw [h1, h2, div_mul_cancel₀ _ hS.ne', div_mul_cancel₀ _ hS.ne']
  refine ⟨⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩⟩,
    ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩⟩⟩
  · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) ha0]
    nlinarith [ha.2, hb1]
  · rw [div_le_iff₀ ha0]
    nlinarith [hb.2, ha1]
  · rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul ha1 hb1 zero_le_one (by positivity)]
  · nlinarith [mul_le_mul ha.2 hb.2 hb0.le hr.le]

end Plasma
