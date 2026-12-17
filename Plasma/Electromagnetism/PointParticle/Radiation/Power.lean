/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Plasma.Relativity.Special.ChargedParticle.UniformMagneticField
/-!

# The power radiated in a magnetic field

The Liénard formula and its value for a particle that gyrates in a magnetic field.

## i. Overview

An accelerated charge radiates. For a charge `q` with the velocity `v` and the acceleration `a` in
vacuum the radiated power is, in SI units,
`P = q² γ⁶ / (6 π ε₀ c³) (‖a‖² - ‖v ⨯ a‖² / c²)`. This is the Liénard formula, the relativistic form
of the Larmor formula. It is taken here as the definition of the radiated power. Its derivation from
the fields of a moving charge is not part of this module.

In a magnetic field `B` without an electric field the acceleration is `q v ⨯ B / (γ m)`. The formula
then gives `P = K γ² ‖v ⨯ B‖²` with `K = q⁴ / (6 π ε₀ m² c³)`. In a uniform field this is
`K B² γ² ‖v_⊥‖²`, where `v_⊥` is the velocity perpendicular to the field.

The model is classical and describes one particle in vacuum. A plasma absorbs part of this
radiation.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.radiatedPower` : The radiated power according to the Liénard
  formula.
- `ClassicalMechanics.ChargedParticle.radiationCoefficient` : The coefficient `q⁴ / (6 π ε₀ m² c³)`.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.radiatedPower_of_magnetic` : The
  power radiated along a trajectory in a magnetic field.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.radiatedPower_of_uniformMagnetic` :
  The power radiated in a uniform magnetic field.

## iii. Table of contents

- A. The Liénard formula
- B. The acceleration in a magnetic field
- C. The power radiated in a magnetic field

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 14.2, equation
  (14.26) on page 666, in Gaussian units. The formula in SI units follows with
  `q² → q² / (4 π ε₀)`. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma


open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (𝓕 : FreeSpace)

/-!

## A. The Liénard formula

-/

/-- The power `q² γ⁶ / (6 π ε₀ c³) (‖a‖² - ‖v ⨯ a‖² / c²)`, in SI units, radiated by a particle of
charge `q` with the velocity `v` and the acceleration `a` in vacuum. This is the Liénard formula.
It has a physical meaning for `‖v‖ < c`. -/
noncomputable def radiatedPower (v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.charge ^ 2 * LorentzGroup.γ (‖v‖ / 𝓕.c) ^ 6 / (6 * Real.pi * 𝓕.ε₀ * 𝓕.c ^ 3) *
    (‖a‖ ^ 2 - ‖v ⨯ₑ₃ a‖ ^ 2 / 𝓕.c ^ 2)

/-- The coefficient `K = q⁴ / (6 π ε₀ m² c³)` of the power `K γ² ‖v ⨯ B‖²` that a particle of charge
`q` and rest mass `m` radiates in a magnetic field. -/
noncomputable def radiationCoefficient : ℝ :=
  s.charge ^ 4 / (6 * Real.pi * 𝓕.ε₀ * s.mass ^ 2 * 𝓕.c ^ 3)

/-- The coefficient of the radiated power is positive for a charged particle. -/
lemma radiationCoefficient_pos (hq : s.charge ≠ 0) : 0 < s.radiationCoefficient 𝓕 := by
  have hm := s.mass_pos
  have hε := 𝓕.ε₀_pos
  have hc := 𝓕.c.pos
  rw [radiationCoefficient]
  positivity

/-!

## B. The acceleration in a magnetic field

-/

variable {s 𝓕} {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)}

/-- The acceleration of a relativistic particle in a magnetic field without an electric field is
`q v ⨯ B / (γ m)`. -/
lemma IsRelativisticTrajectory.acceleration_of_magnetic {c : SpeedOfLight} {B : MagneticField}
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t : Time) :
    ∂ₜ (∂ₜᵥ x) t =
      (s.charge / (s.lorentzFactor c (p t) * s.mass)) • (∂ₜᵥ x t ⨯ₑ₃ B t (x t)) := by
  have h1 := (h.isTrajectory_withRelativisticMass t).newton_second_law t
  have hM := (s.withRelativisticMass c (p t)).mass_ne_zero
  rw [← inv_smul_smul₀ hM (∂ₜ (∂ₜᵥ x) t), h1, lorentzForce, Pi.zero_apply, Pi.zero_apply, zero_add,
    smul_smul, inv_mul_eq_div]
  rfl

/-!

## C. The power radiated in a magnetic field

-/

/-- The power radiated by a particle with the momentum `p₀` and the acceleration `q v ⨯ B / (γ m)`
is `K γ² ‖v ⨯ B‖²`. -/
lemma radiatedPower_magnetic (p₀ B : EuclideanSpace ℝ (Fin 3)) :
    s.radiatedPower 𝓕 (s.relativisticVelocity 𝓕.c p₀)
        ((s.charge / (s.lorentzFactor 𝓕.c p₀ * s.mass)) •
          (s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ B)) =
      s.radiationCoefficient 𝓕 *
        (s.lorentzFactor 𝓕.c p₀ ^ 2 * ‖s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ B‖ ^ 2) := by
  have hm := s.mass_pos
  have hε := 𝓕.ε₀_pos
  have hc := 𝓕.c.pos
  have hg := s.lorentzFactor_pos 𝓕.c p₀
  have hβ := s.norm_relativisticVelocity_div_sq 𝓕.c p₀
  set v := s.relativisticVelocity 𝓕.c p₀
  set g := s.lorentzFactor 𝓕.c p₀ with hgdef
  have hcross : ‖v ⨯ₑ₃ (v ⨯ₑ₃ B)‖ ^ 2 = ‖v‖ ^ 2 * ‖v ⨯ₑ₃ B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cross_cross, inner_cross_left_self,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_zero, sub_zero]
  have hv : ‖v‖ ^ 2 = (1 - 1 / g ^ 2) * 𝓕.c ^ 2 := by
    rw [← hβ]
    field_simp
  rw [radiatedPower, ← s.lorentzFactor_eq_γ, ← hgdef, cross_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, hcross, hv, radiationCoefficient, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The power radiated along a relativistic trajectory in a magnetic field without an electric field
is `K γ² ‖v ⨯ B‖²`. -/
lemma IsRelativisticTrajectory.radiatedPower_of_magnetic {B : MagneticField}
    (h : s.IsRelativisticTrajectory 𝓕.c (s.lorentzForce 0 B) x p) (t : Time) :
    s.radiatedPower 𝓕 (∂ₜᵥ x t) (∂ₜ (∂ₜᵥ x) t) =
      s.radiationCoefficient 𝓕 *
        (s.lorentzFactor 𝓕.c (p t) ^ 2 * ‖∂ₜᵥ x t ⨯ₑ₃ B t (x t)‖ ^ 2) := by
  rw [h.acceleration_of_magnetic, h.velocity_eq, radiatedPower_magnetic]

/-- The square of the cross product of a velocity with a uniform magnetic field `B b` is the product
of `B²` and the square of the velocity perpendicular to the field. -/
lemma norm_cross_uniform_sq {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (B : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v ⨯ₑ₃ (B • b)‖ ^ 2 = B ^ 2 * ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 := by
  rw [cross_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_cross_of_norm_eq_one hb]

/-- The power radiated in a uniform magnetic field `B b` is `K B² γ² ‖v_⊥‖²`, where `v_⊥` is the
velocity perpendicular to the field. -/
lemma IsRelativisticTrajectory.radiatedPower_of_uniformMagnetic {b : EuclideanSpace ℝ (Fin 3)}
    {B : ℝ} (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectory 𝓕.c (s.lorentzForce 0 fun _ _ => B • b) x p) (t : Time) :
    s.radiatedPower 𝓕 (∂ₜᵥ x t) (∂ₜ (∂ₜᵥ x) t) =
      s.radiationCoefficient 𝓕 * B ^ 2 *
        (s.lorentzFactor 𝓕.c (p t) ^ 2 * ‖∂ₜᵥ x t - ⟪∂ₜᵥ x t, b⟫_ℝ • b‖ ^ 2) := by
  rw [h.radiatedPower_of_magnetic, norm_cross_uniform_sq hb]
  ring

end ChargedParticle

end ClassicalMechanics
