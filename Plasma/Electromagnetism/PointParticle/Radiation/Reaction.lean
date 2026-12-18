/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Electromagnetism.PointParticle.Radiation.Power
/-!

# The radiation reaction in a magnetic field

The Landau–Lifshitz force in a uniform static magnetic field and its power.

## i. Overview

A particle that radiates loses energy and momentum. The force that describes this loss is the
radiation reaction. The equation of Lorentz, Abraham and Dirac for it contains the derivative of the
acceleration and has solutions that accelerate without an external force. The Landau–Lifshitz force
avoids these. It is obtained when the derivatives of the momentum in the reaction force are
expressed by the external force `F`, and reads
`τ (γ dF/dt - (γ³ / c²) a ⨯ (v ⨯ F))` with `τ = q² / (6 π ε₀ m c³)` and the acceleration `a`.

In a uniform static magnetic field `B` the external force is `F = q v ⨯ B`. To leading order
the acceleration is `a = q v ⨯ B / (γ m)` and `dF/dt = q a ⨯ B`. The reaction force is then
`f = K ((v ⨯ B) ⨯ B - γ² ‖v ⨯ B‖² v / c²)` with `K = q⁴ / (6 π ε₀ m² c³)`. This module takes the
general form as the definition and derives the special one.

The power `⟪f, v⟫` of this force is exactly the negative of the power that the Liénard formula gives
for the acceleration by the magnetic force.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.landauLifshitzForce` : The Landau–Lifshitz force for a given
  external force.
- `ClassicalMechanics.ChargedParticle.magneticReactionForce` : The force in a uniform static
  magnetic field.
- `ClassicalMechanics.ChargedParticle.landauLifshitzForce_magnetic` : The second is the special case
  of the first.
- `ClassicalMechanics.ChargedParticle.inner_magneticReactionForce` : The power of the reaction force
  is the negative of the radiated power.

## iii. Table of contents

- A. The Landau–Lifshitz force
- B. The force in a uniform static magnetic field
- C. The energy balance

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, problem 16.9(b) on
  page 772, in Gaussian units, where `τ = 2 e² / (3 m c³)`. [ref: jackson_1999]
* L. D. Landau and E. M. Lifshitz, The Classical Theory of Fields, fourth edition, Pergamon, 1975,
  section 76, the four-vector of the damping force in equation (76.3) on page 211 and its
  three-dimensional form in problem 2 on page 213. [ref: landau_fields]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (𝓕 : FreeSpace)

/-!

## A. The Landau–Lifshitz force

-/

/-- The Landau–Lifshitz force `τ (γ F' - (γ³ / c²) a ⨯ (v ⨯ F))`, with `τ = q² / (6 π ε₀ m c³)` in
SI units, on a particle of charge `q` and rest mass `m` with the velocity `v` and the acceleration
`a`. Here `F` is the external force and `F'` its rate of change along the motion. -/
noncomputable def landauLifshitzForce (v a F F' : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (s.charge ^ 2 / (6 * Real.pi * 𝓕.ε₀ * s.mass * 𝓕.c ^ 3)) •
    (LorentzGroup.γ (‖v‖ / 𝓕.c) • F' -
      (LorentzGroup.γ (‖v‖ / 𝓕.c) ^ 3 / 𝓕.c ^ 2) • (a ⨯ₑ₃ (v ⨯ₑ₃ F)))

/-!

## B. The force in a uniform static magnetic field

-/

/-- The Landau–Lifshitz force `K ((v ⨯ B) ⨯ B - γ² ‖v ⨯ B‖² v / c²)` in a uniform static magnetic
field `B` on a particle with the velocity `v`, where `K = q⁴ / (6 π ε₀ m² c³)`. -/
noncomputable def magneticReactionForce (B v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  s.radiationCoefficient 𝓕 • ((v ⨯ₑ₃ B) ⨯ₑ₃ B -
    (LorentzGroup.γ (‖v‖ / 𝓕.c) ^ 2 * ‖v ⨯ₑ₃ B‖ ^ 2 / 𝓕.c ^ 2) • v)

variable {s 𝓕}

/-- The Landau–Lifshitz force for the external force `q v ⨯ B` of a uniform static magnetic field,
with the acceleration `a = q v ⨯ B / (γ m)` and the rate of change `q a ⨯ B` of the external
force. -/
lemma landauLifshitzForce_magnetic (B : EuclideanSpace ℝ (Fin 3)) {v a : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ < 𝓕.c) (ha : a = (s.charge / (LorentzGroup.γ (‖v‖ / 𝓕.c) * s.mass)) • (v ⨯ₑ₃ B)) :
    s.landauLifshitzForce 𝓕 v a (s.charge • (v ⨯ₑ₃ B)) (s.charge • (a ⨯ₑ₃ B)) =
      s.magneticReactionForce 𝓕 B v := by
  have hg : 0 < LorentzGroup.γ (‖v‖ / 𝓕.c) := by
    rw [← s.lorentzFactor_relativisticMomentum 𝓕.c hv]
    exact s.lorentzFactor_pos 𝓕.c _
  have hm := s.mass_pos
  have hε := 𝓕.ε₀_pos
  have hc := 𝓕.c.pos
  subst ha
  set g := LorentzGroup.γ (‖v‖ / 𝓕.c) with hgdef
  have hcross : (v ⨯ₑ₃ B) ⨯ₑ₃ (v ⨯ₑ₃ (v ⨯ₑ₃ B)) = ‖v ⨯ₑ₃ B‖ ^ 2 • v := by
    rw [cross_anticomm, cross_cross_eq, real_inner_comm (v ⨯ₑ₃ B) v, inner_cross_left_self,
      real_inner_self_eq_norm_sq,
      zero_smul, zero_sub, neg_neg]
  rw [landauLifshitzForce, magneticReactionForce, ← hgdef, radiationCoefficient, cross_smul_left,
    cross_smul_left, cross_smul_right, cross_smul_right, hcross]
  simp only [smul_sub, smul_smul]
  congr 2 <;> field_simp

/-!

## C. The energy balance

-/

/-- The power of the reaction force in terms of the Lorentz factor is `-K γ² ‖v ⨯ B‖²`. -/
lemma inner_magneticReactionForce_relativisticVelocity (p₀ B : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.magneticReactionForce 𝓕 B (s.relativisticVelocity 𝓕.c p₀),
        s.relativisticVelocity 𝓕.c p₀⟫_ℝ =
      -(s.radiationCoefficient 𝓕 *
        (s.lorentzFactor 𝓕.c p₀ ^ 2 * ‖s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ B‖ ^ 2)) := by
  have hc := 𝓕.c.pos
  have hg := s.lorentzFactor_pos 𝓕.c p₀
  have hβ := s.norm_relativisticVelocity_div_sq 𝓕.c p₀
  rw [magneticReactionForce, ← s.lorentzFactor_eq_γ]
  set v := s.relativisticVelocity 𝓕.c p₀
  set g := s.lorentzFactor 𝓕.c p₀
  have hv : ‖v‖ ^ 2 = (1 - 1 / g ^ 2) * 𝓕.c ^ 2 := by
    rw [← hβ]
    field_simp
  have h1 : ⟪(v ⨯ₑ₃ B) ⨯ₑ₃ B, v⟫_ℝ = -‖v ⨯ₑ₃ B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cross_cross, cross_cross_eq, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm v B]
    ring
  rw [real_inner_smul_left, inner_sub_left, h1, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hv]
  field_simp
  ring

/-- The power of the reaction force is the negative of the power that a particle with the momentum
`p₀` radiates when the magnetic field accelerates it. -/
lemma inner_magneticReactionForce (p₀ B : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.magneticReactionForce 𝓕 B (s.relativisticVelocity 𝓕.c p₀),
        s.relativisticVelocity 𝓕.c p₀⟫_ℝ =
      -s.radiatedPower 𝓕 (s.relativisticVelocity 𝓕.c p₀)
        ((s.charge / (s.lorentzFactor 𝓕.c p₀ * s.mass)) •
          (s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ B)) := by
  rw [inner_magneticReactionForce_relativisticVelocity, radiatedPower_magnetic]

end ChargedParticle

end ClassicalMechanics
