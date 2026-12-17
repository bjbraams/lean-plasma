/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Topology.Order.LeftRightNhds
public import Plasma.SpaceAndTime.Space.CrossProductIdentities
import Mathlib.Order.Filter.AtTopBot.Field
/-!

# Diffusion across a magnetic field in a drag model

The particle flux across a magnetic field with a constant collision frequency.

## i. Overview

In the simplest model of collisional transport a particle species moves through a background at rest
and loses momentum at a constant collision frequency `ν`. In a steady state the force per particle
`F`, the magnetic force and the drag are in balance, `F + m Ω u ⨯ b - m ν u = 0`, where `b` is the
direction of the magnetic field and `Ω = q B / m` is the gyrofrequency. The solution is
`u = F∥ / (m ν) + (ν F⊥ + Ω F ⨯ b) / (m (ν² + Ω²))`.

For a pressure gradient at uniform temperature, `F = -T ∇n / n`, the particle flux `n u` is
proportional to the density gradient. The diffusion coefficient is `T / (m ν)` along the field and
`T ν / (m (ν² + Ω²))` across the field. In a strong field the perpendicular coefficient tends to
`T ν / (m Ω²)`, which is proportional to the collision frequency and to `1 / B²`.

Momentum is lost to the background in this model. It does not describe collisions between electrons
and ions, for which the friction depends on the difference of the two velocities.

## ii. Key results

- `Plasma.dragVelocity` : The steady velocity for a given force.
- `Plasma.dragVelocity_iff` : It is the unique solution of the balance of forces.
- `Plasma.parallelDiffusivity`, `Plasma.perpendicularDiffusivity`, `Plasma.hallDiffusivity` : The
  diffusion coefficients.
- `Plasma.smul_dragVelocity_densityGradient` : The particle flux.
- `Plasma.perpendicularDiffusivity_eq_div` : The reduction of the perpendicular coefficient.
- `Plasma.tendsto_perpendicularDiffusivity` : The limit of a strong field.

## iii. Table of contents

- A. The balance of forces
- B. The diffusion coefficients
- C. Strong fields

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 38 and 39, for the
  diffusion coefficient and the conductivities of a weakly ionized plasma. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Filter InnerProductSpace Matrix Space Topology

variable {m ν Ω T n : ℝ} {b F u : EuclideanSpace ℝ (Fin 3)}

/-!

## A. The balance of forces

-/

/-- The steady velocity of a particle of mass `m` under the force `F`, with the collision frequency
`ν` and the gyrofrequency `Ω` in a magnetic field with direction `b`. -/
noncomputable def dragVelocity (m ν Ω : ℝ) (b F : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (m * ν)) • ⟪b, F⟫_ℝ • b + (ν / (m * (ν ^ 2 + Ω ^ 2))) • (F - ⟪b, F⟫_ℝ • b) +
    (Ω / (m * (ν ^ 2 + Ω ^ 2))) • (F ⨯ₑ₃ b)

/-- The balance of the force, the magnetic force and the drag has a unique solution. -/
lemma dragVelocity_iff (hm : m ≠ 0) (hν : ν ≠ 0) (hb : ‖b‖ = 1) :
    F + (m * Ω) • (u ⨯ₑ₃ b) - (m * ν) • u = 0 ↔ u = dragVelocity m ν Ω b F := by
  have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hD : ν ^ 2 + Ω ^ 2 ≠ 0 := by positivity
  have hFb : ⟪F ⨯ₑ₃ b, b⟫_ℝ = 0 := inner_cross_right_self _ _
  constructor
  · intro h
    have h2 : m * ν * ⟪b, u⟫_ℝ = ⟪b, F⟫_ℝ := by
      have h3 := congrArg (fun w => ⟪b, w⟫_ℝ) h
      have h4 : ⟪b, u ⨯ₑ₃ b⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right_self]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h4, inner_zero_right]
        at h3
      linarith
    have h5 : F ⨯ₑ₃ b = (m * ν) • (u ⨯ₑ₃ b) + (m * Ω) • (u - ⟪b, u⟫_ℝ • b) := by
      have h6 : F = (m * ν) • u - (m * Ω) • (u ⨯ₑ₃ b) := by
        rw [← sub_eq_zero, ← h]
        abel
      rw [h6, cross_sub_left, cross_smul_left, cross_smul_left, cross_cross_eq, h1,
        real_inner_comm b u]
      module
    have h6 : F = (m * ν) • u - (m * Ω) • (u ⨯ₑ₃ b) := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [dragVelocity, h5, ← h2]
    nth_rewrite 1 [h6]
    match_scalars <;> field_simp <;> ring
  · rintro rfl
    have h7 : dragVelocity m ν Ω b F ⨯ₑ₃ b =
        (ν / (m * (ν ^ 2 + Ω ^ 2))) • (F ⨯ₑ₃ b) -
          (Ω / (m * (ν ^ 2 + Ω ^ 2))) • (F - ⟪b, F⟫_ℝ • b) := by
      rw [dragVelocity, cross_add_left, cross_add_left, cross_smul_left, cross_smul_left,
        cross_smul_left, cross_smul_left, cross_sub_left, cross_smul_left, cross_self_eq_zero,
        cross_cross_eq, h1, real_inner_comm b F]
      module
    rw [h7, dragVelocity]
    match_scalars <;> field_simp <;> ring

/-!

## B. The diffusion coefficients

-/

/-- The diffusion coefficient along the field, for the temperature `T` in units of energy. -/
noncomputable def parallelDiffusivity (T m ν : ℝ) : ℝ := T / (m * ν)

/-- The diffusion coefficient across the field, for the temperature `T` in units of energy. -/
noncomputable def perpendicularDiffusivity (T m ν Ω : ℝ) : ℝ := T * ν / (m * (ν ^ 2 + Ω ^ 2))

/-- The coefficient of the flux perpendicular to both the density gradient and the field. -/
noncomputable def hallDiffusivity (T m ν Ω : ℝ) : ℝ := T * Ω / (m * (ν ^ 2 + Ω ^ 2))

/-- The particle flux that is driven by the density gradient `G` at uniform temperature. -/
lemma smul_dragVelocity_densityGradient (hn : n ≠ 0) (T m ν Ω : ℝ)
    (b G : EuclideanSpace ℝ (Fin 3)) :
    n • dragVelocity m ν Ω b (-(T / n) • G) =
      -(parallelDiffusivity T m ν • ⟪b, G⟫_ℝ • b +
        perpendicularDiffusivity T m ν Ω • (G - ⟪b, G⟫_ℝ • b) +
          hallDiffusivity T m ν Ω • (G ⨯ₑ₃ b)) := by
  simp only [dragVelocity, real_inner_smul_right, cross_smul_left, parallelDiffusivity,
    perpendicularDiffusivity, hallDiffusivity]
  match_scalars
  · field_simp
    ring
  all_goals field_simp

/-- Without a magnetic field the diffusion is isotropic. -/
lemma perpendicularDiffusivity_zero (hν : ν ≠ 0) (T m : ℝ) :
    perpendicularDiffusivity T m ν 0 = parallelDiffusivity T m ν := by
  rw [perpendicularDiffusivity, parallelDiffusivity]
  field_simp
  ring

/-- The magnetic field reduces the diffusion across the field by the factor `1 + (Ω / ν)²`. -/
lemma perpendicularDiffusivity_eq_div (hν : ν ≠ 0) (T m Ω : ℝ) :
    perpendicularDiffusivity T m ν Ω = parallelDiffusivity T m ν / (1 + (Ω / ν) ^ 2) := by
  rw [perpendicularDiffusivity, parallelDiffusivity]
  have h1 : ν ^ 2 + Ω ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (Ω / ν) ^ 2 ≠ 0 := by positivity
  rw [show 1 + (Ω / ν) ^ 2 = (ν ^ 2 + Ω ^ 2) / ν ^ 2 by field_simp]
  field_simp

/-!

## C. Strong fields

-/

/-- In a strong field the diffusion coefficient across the field, divided by `T ν / (m Ω²)`, tends
to one. -/
lemma tendsto_perpendicularDiffusivity (hT : T ≠ 0) (hm : m ≠ 0) (hν : ν ≠ 0) :
    Tendsto (fun Ω => perpendicularDiffusivity T m ν Ω / (T * ν / (m * Ω ^ 2))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun Ω : ℝ => ((ν / Ω) ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
    have h2 := ((tendsto_const_nhds (x := ν)).div_atTop tendsto_id).pow 2 |>.add_const 1
    have h3 := h2.inv₀ (by norm_num)
    simpa using h3
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Ω hΩ
  have h4 : ν ^ 2 + Ω ^ 2 ≠ 0 := by positivity
  rw [perpendicularDiffusivity, show (ν / Ω) ^ 2 + 1 = (ν ^ 2 + Ω ^ 2) / Ω ^ 2 by field_simp]
  field_simp

/-- In a strong field the diffusion across the field is proportional to the collision frequency, and
it is slower than the diffusion along the field by the factor `(ν / Ω)²` or less. -/
lemma perpendicularDiffusivity_le (hT : 0 ≤ T) (hm : 0 < m) (hν : 0 < ν) (hΩ : Ω ≠ 0) :
    perpendicularDiffusivity T m ν Ω ≤ parallelDiffusivity T m ν * (ν / Ω) ^ 2 := by
  have h0 : parallelDiffusivity T m ν * (ν / Ω) ^ 2 = T * ν / (m * Ω ^ 2) := by
    rw [parallelDiffusivity]
    field_simp
  rw [h0, perpendicularDiffusivity]
  gcongr
  nlinarith [sq_nonneg ν]

end Plasma
