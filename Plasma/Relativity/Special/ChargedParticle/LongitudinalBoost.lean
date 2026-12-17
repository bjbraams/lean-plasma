/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Relativity.Special.ChargedParticle.Momentum
/-!

# The motion along a direction and the motion across it

The momentum and the Lorentz factor of a particle in terms of its velocity along a direction and its
transverse momentum.

## i. Overview

Let `b` be a unit vector, for example the direction of a magnetic field, and let a particle have the
velocity `w` along `b`. In the frame that moves with the velocity `w b` the particle has only a
momentum `q` perpendicular to `b`. A change to this frame does not change the transverse momentum.
In the laboratory frame the Lorentz factor is the product of `Γ = (1 - w² / c²)^(-1/2)` and the
Lorentz factor that belongs to `q`, and the transverse velocity is smaller by the factor `Γ`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.longitudinalBoost` : The momentum in the laboratory frame.
- `ClassicalMechanics.ChargedParticle.lorentzFactor_longitudinalBoost` : The Lorentz factor is a
  product.
- `ClassicalMechanics.ChargedParticle.relativisticVelocity_longitudinalBoost` : The velocity in the
  laboratory frame.
- `ClassicalMechanics.ChargedParticle.longitudinalBoost_eq` : Every momentum has this form.

## iii. Table of contents

- A. The Lorentz factor for the velocity along a direction
- B. The boost along a direction
- C. The decomposition of a momentum

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.4, equation
  (11.31) on page 531 for the transformation of velocities. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma


open InnerProductSpace

namespace ChargedParticle

variable {s : ChargedParticle} {c : SpeedOfLight} {b : EuclideanSpace ℝ (Fin 3)} {w : ℝ}

/-!

## A. The Lorentz factor for the velocity along a direction

-/

/-- A velocity less than the speed of light is less than one in units of the speed of light. -/
private lemma abs_div_lt_one (hw : |w| < c) : |w / c| < 1 := by
  rw [abs_div, abs_of_pos c.pos, div_lt_one c.pos]
  exact hw

/-- The relation `Γ² (1 - w² / c²) = 1`. -/
lemma γ_sq_mul_one_sub (hw : |w| < c) :
    LorentzGroup.γ (w / c) ^ 2 * (1 - (w / c) ^ 2) = 1 := by
  rw [LorentzGroup.γ_sq _ (abs_div_lt_one hw),
    one_div_mul_cancel (LorentzGroup.γ_det_not_zero _ (abs_div_lt_one hw))]

/-- The Lorentz factor `Γ` is positive for a velocity less than the speed of light. -/
lemma γ_pos (hw : |w| < c) : 0 < LorentzGroup.γ (w / c) := by
  have h : (w / c) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (abs_div_lt_one hw)
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr h))

/-- The component of the velocity of a particle along a unit vector is less than the speed of
light. -/
lemma abs_inner_relativisticVelocity_lt (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    |⟪s.relativisticVelocity c p, b⟫_ℝ| < c := by
  refine (abs_real_inner_le_norm _ _).trans_lt ?_
  rw [hb, mul_one]
  exact s.norm_relativisticVelocity_lt c p

/-!

## B. The boost along a direction

-/

variable (s c b) in
/-- The momentum `m w Γ γ(q) b + q` in the laboratory frame of a particle that has the momentum `q`
in the frame with the velocity `w b`. It is used for `q` perpendicular to the unit vector `b`. -/
noncomputable def longitudinalBoost (w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (s.mass * w * (LorentzGroup.γ (w / c) * s.lorentzFactor c q)) • b + q

/-- The Lorentz factor in the laboratory frame is `Γ γ(q)`. -/
lemma lorentzFactor_longitudinalBoost (hb : ‖b‖ = 1) (hw : |w| < c)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ⟪q, b⟫_ℝ = 0) :
    s.lorentzFactor c (s.longitudinalBoost c b w q) =
      LorentzGroup.γ (w / c) * s.lorentzFactor c q := by
  have hm := s.mass_pos
  have hc := c.pos
  have hG := γ_sq_mul_one_sub hw
  have hg := s.lorentzFactor_sq c q
  rw [← sq_eq_sq₀ (s.lorentzFactor_pos c _).le
    (mul_pos (γ_pos hw) (s.lorentzFactor_pos c q)).le, lorentzFactor_sq, longitudinalBoost,
    norm_add_sq_real, real_inner_smul_left, real_inner_comm, hq, norm_smul, hb, mul_one,
    Real.norm_eq_abs, sq_abs, mul_zero, mul_zero, add_zero]
  set G := LorentzGroup.γ (w / c)
  set g := s.lorentzFactor c q
  have h1 : ((s.mass * w * (G * g)) ^ 2 + ‖q‖ ^ 2) / (s.mass * c) ^ 2 =
      (w / c) ^ 2 * (G * g) ^ 2 + ‖q‖ ^ 2 / (s.mass * c) ^ 2 := by field_simp
  rw [h1]
  linear_combination -g ^ 2 * hG - hg

/-- The velocity in the laboratory frame has the component `w` along `b`. The transverse velocity is
smaller than in the moving frame by the factor `Γ`. -/
lemma relativisticVelocity_longitudinalBoost (hb : ‖b‖ = 1) (hw : |w| < c)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ⟪q, b⟫_ℝ = 0) :
    s.relativisticVelocity c (s.longitudinalBoost c b w q) =
      w • b + (LorentzGroup.γ (w / c))⁻¹ • s.relativisticVelocity c q := by
  have hm := s.mass_pos
  have hG := γ_pos hw
  have hg := s.lorentzFactor_pos c q
  rw [relativisticVelocity, lorentzFactor_longitudinalBoost hb hw hq, longitudinalBoost, smul_add,
    smul_smul, relativisticVelocity, smul_smul]
  congr 2 <;> field_simp

/-!

## C. The decomposition of a momentum

-/

/-- The Lorentz factor of a particle is the product of the Lorentz factor `Γ` for its velocity along
the unit vector `b` and the Lorentz factor that belongs to its transverse momentum. -/
lemma lorentzFactor_eq_mul (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p = LorentzGroup.γ (⟪s.relativisticVelocity c p, b⟫_ℝ / c) *
      s.lorentzFactor c (p - ⟪p, b⟫_ℝ • b) := by
  have hm := s.mass_pos
  have hc := c.pos
  have hw := abs_inner_relativisticVelocity_lt (s := s) (c := c) hb p
  have hG := γ_sq_mul_one_sub hw
  have hg := s.lorentzFactor_pos c p
  have hn : ‖p - ⟪p, b⟫_ℝ • b‖ ^ 2 = ‖p‖ ^ 2 - ⟪p, b⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hp : ⟪s.relativisticVelocity c p, b⟫_ℝ = ⟪p, b⟫_ℝ / (s.lorentzFactor c p * s.mass) := by
    rw [relativisticVelocity, real_inner_smul_left, inv_mul_eq_div]
  have h1 : s.lorentzFactor c (p - ⟪p, b⟫_ℝ • b) ^ 2 =
      s.lorentzFactor c p ^ 2 * (1 - (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ^ 2) := by
    have h2 : s.lorentzFactor c p ^ 2 * (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ^ 2 =
        ⟪p, b⟫_ℝ ^ 2 / (s.mass * c) ^ 2 := by
      rw [hp]
      field_simp
    rw [mul_sub, h2, lorentzFactor_sq, lorentzFactor_sq, hn]
    ring
  rw [← sq_eq_sq₀ hg.le (mul_pos (γ_pos hw) (s.lorentzFactor_pos c _)).le, mul_pow, h1]
  linear_combination -s.lorentzFactor c p ^ 2 * hG

/-- The Lorentz factor for the velocity along a direction is at most the Lorentz factor of the
particle. -/
lemma γ_le_lorentzFactor (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    LorentzGroup.γ (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ≤ s.lorentzFactor c p := by
  rw [lorentzFactor_eq_mul hb p]
  exact le_mul_of_one_le_right (γ_pos (abs_inner_relativisticVelocity_lt hb p)).le
    (s.one_le_lorentzFactor c _)

/-- Each momentum is the boost, with the velocity of the particle along the unit vector `b`, of its
transverse part. -/
lemma longitudinalBoost_eq (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    s.longitudinalBoost c b ⟪s.relativisticVelocity c p, b⟫_ℝ (p - ⟪p, b⟫_ℝ • b) = p := by
  have h : s.mass * ⟪s.relativisticVelocity c p, b⟫_ℝ * s.lorentzFactor c p = ⟪p, b⟫_ℝ := by
    conv_rhs => rw [← s.lorentzFactor_mul_mass_smul_relativisticVelocity c p, real_inner_smul_left]
    ring
  rw [longitudinalBoost, ← lorentzFactor_eq_mul hb, h, add_sub_cancel]

end ChargedParticle

end ClassicalMechanics
