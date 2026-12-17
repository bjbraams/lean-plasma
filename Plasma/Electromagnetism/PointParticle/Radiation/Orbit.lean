/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Plasma.Electromagnetism.PointParticle.Radiation.Decay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Plasma.SpaceAndTime.Time.DerivativeIdentities
/-!

# The orbit of a radiating particle in a uniform magnetic field

The explicit motion under the magnetic force and the radiation reaction, for every initial momentum.

## i. Overview

A charged particle in the uniform static magnetic field `B b` loses energy by radiation. This module
gives its momentum as a function of time and so shows that the equation of motion has a solution for
`t ≥ 0`.

First let the momentum be perpendicular to the field. Its magnitude is then `m c / sinh y` with
`y = t / τ + C`, where `τ` is the decay time. It rotates about the field with the angular frequency
`Ω / γ`, which increases as the particle loses energy. The total angle is
`Ω τ log (cosh y / cosh C)`.

The general case follows from a change of the frame. In the frame that moves along the field with
the constant velocity `w` of the particle the momentum is perpendicular to the field, and the
magnetic field is the same as in the laboratory frame. The transverse momentum at the time `t` in
the laboratory is that of the perpendicular motion at the time `t / Γ`, with
`Γ = (1 - w² / c²)^(-1/2)`. The proof does not use the transformation of the fields. It verifies the
equation of motion in the laboratory frame.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.radiatingMomentum` : The momentum of a particle that moves
  across the field.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_radiatingMomentum` : It satisfies the equation of
  motion.
- `ClassicalMechanics.ChargedParticle.radiatingForce_boostedMomentum` : The force in the
  laboratory frame.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_boostedMomentum` : From a motion across the field
  one obtains a motion with a velocity along the field.
- `ClassicalMechanics.ChargedParticle.exists_radiating_trajectory` : The motion exists for every
  initial position and momentum.

## iii. Table of contents

- A. The force on a particle that moves across the field
- B. The motion across the field
- C. The motion with a velocity along the field
- D. Existence of the motion

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, problem 16.9(b) on page 772
  for the reaction force. The solution is derived here. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma


open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable {s : ChargedParticle} {𝓕 : FreeSpace} {b : EuclideanSpace ℝ (Fin 3)} {B : ℝ}

/-!

## A. The force on a particle that moves across the field

-/

/-- The reaction force on a particle with a momentum perpendicular to the magnetic field is
`-γ p / τ` with the decay time `τ`. -/
lemma magneticReactionForce_of_perpendicular (hb : ‖b‖ = 1) {p₁ : EuclideanSpace ℝ (Fin 3)}
    (hp : ⟪p₁, b⟫_ℝ = 0) :
    s.magneticReactionForce 𝓕 (B • b) (s.relativisticVelocity 𝓕.c p₁) =
      -(s.lorentzFactor 𝓕.c p₁ / s.radiativeDecayTime 𝓕 B) • p₁ := by
  have hc := 𝓕.c.pos
  have hm := s.mass_pos
  have hg := s.lorentzFactor_pos 𝓕.c p₁
  have hv : ⟪s.relativisticVelocity 𝓕.c p₁, b⟫_ℝ = 0 := by
    rw [relativisticVelocity, real_inner_smul_left, hp, mul_zero]
  have h1 : s.lorentzFactor 𝓕.c p₁ ^ 2 * (B ^ 2 * ‖s.relativisticVelocity 𝓕.c p₁‖ ^ 2) /
      𝓕.c ^ 2 = B ^ 2 * (s.lorentzFactor 𝓕.c p₁ ^ 2 - 1) := by
    rw [mul_left_comm, lorentzFactor_sq_mul_norm_velocity_sq]
    field_simp
  rw [magneticReactionForce, ← s.lorentzFactor_eq_γ, norm_cross_uniform_sq hb, hv, zero_smul,
    sub_zero, h1]
  rw [cross_smul_right, cross_smul_right, cross_smul_left, cross_cross_of_norm_eq_one hb,
    hv, zero_smul, zero_sub, relativisticVelocity, radiativeDecayTime]
  simp only [smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  field_simp
  ring

/-- The magnetic force on a particle with the momentum `p₁` is `(Ω / γ) p₁ ⨯ b`, where `Ω` is the
gyrofrequency formed with the rest mass. -/
lemma lorentzForce_uniform_relativisticVelocity {c : SpeedOfLight} (t : Time) (x : Space)
    (p₁ : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzForce 0 (fun _ _ => B • b) t x (s.relativisticVelocity c p₁) =
      (s.gyrofrequency B / s.lorentzFactor c p₁) • (p₁ ⨯ₑ₃ b) := by
  have hm := s.mass_pos
  have hg := s.lorentzFactor_pos c p₁
  rw [lorentzForce, Pi.zero_apply, Pi.zero_apply, zero_add, relativisticVelocity, cross_smul_left,
    cross_smul_right, smul_smul, smul_smul, gyrofrequency]
  congr 1
  field_simp

/-!

## B. The motion across the field

-/

variable (s 𝓕 B) in
/-- The quantity `y = t / τ + C` with `sinh C = m c / ‖p₀‖` for a radiating particle with the
momentum `p₀` at time zero. The Lorentz factor is `coth y`. -/
noncomputable def decayPhase (p₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  t / s.radiativeDecayTime 𝓕 B + Real.arsinh (s.mass * 𝓕.c / ‖p₀‖)

variable (s 𝓕 B) in
/-- The angle `θ = Ω τ log (cosh y / cosh C)`, the integral of `Ω / γ` over time. The momentum of a
radiating particle has rotated about the field through the angle `-θ`. -/
noncomputable def decayAngle (p₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  s.gyrofrequency B * s.radiativeDecayTime 𝓕 B * (Real.log (Real.cosh (s.decayPhase 𝓕 B p₀ t)) -
    Real.log (Real.cosh (s.decayPhase 𝓕 B p₀ 0)))

variable (s 𝓕 b B) in
/-- The momentum at time `t` of a radiating particle with the momentum `p₀` at time zero, where `p₀`
is perpendicular to the magnetic field. Its magnitude is `m c / sinh y` with `y = t / τ + C`, and it
rotates about the field in the same sense as without radiation. -/
noncomputable def radiatingMomentum (p₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sinh (s.decayPhase 𝓕 B p₀ 0) / Real.sinh (s.decayPhase 𝓕 B p₀ t)) •
    (Real.cos (s.decayAngle 𝓕 B p₀ t) • p₀ + Real.sin (s.decayAngle 𝓕 B p₀ t) • (p₀ ⨯ₑ₃ b))

/-- The initial value of the phase satisfies `sinh C = m c / ‖p₀‖`. -/
lemma sinh_decayPhase_zero (p₀ : EuclideanSpace ℝ (Fin 3)) :
    Real.sinh (s.decayPhase 𝓕 B p₀ 0) = s.mass * 𝓕.c / ‖p₀‖ := by
  rw [decayPhase, zero_div, zero_add, Real.sinh_arsinh]

/-- The phase is positive for `t ≥ 0`. -/
lemma decayPhase_pos (hq : s.charge ≠ 0) (hB : B ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < s.decayPhase 𝓕 B p₀ t :=
  add_pos_of_nonneg_of_pos (div_nonneg ht (radiativeDecayTime_pos hq hB).le)
    (Real.arsinh_pos_iff.mpr (div_pos (mul_pos s.mass_pos 𝓕.c.pos) (norm_pos_iff.mpr hp₀)))

/-- The explicit momentum has the prescribed value at time zero. -/
lemma radiatingMomentum_zero {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ≠ 0) :
    s.radiatingMomentum 𝓕 b B p₀ 0 = p₀ := by
  have h : s.mass * (𝓕.c : ℝ) / ‖p₀‖ ≠ 0 :=
    (div_pos (mul_pos s.mass_pos 𝓕.c.pos) (norm_pos_iff.mpr hp₀)).ne'
  rw [radiatingMomentum, decayAngle, sinh_decayPhase_zero, div_self h, sub_self, mul_zero,
    Real.cos_zero, Real.sin_zero, zero_smul, add_zero, one_smul, one_smul]

/-- The explicit momentum is perpendicular to the magnetic field. -/
lemma inner_radiatingMomentum {p₀ : EuclideanSpace ℝ (Fin 3)} (hp : ⟪p₀, b⟫_ℝ = 0) (t : ℝ) :
    ⟪s.radiatingMomentum 𝓕 b B p₀ t, b⟫_ℝ = 0 := by
  simp only [radiatingMomentum, real_inner_smul_left, inner_add_left, hp, inner_cross_right_self,
    mul_zero, add_zero]

/-- The Lorentz factor at the explicit momentum is `coth (t / τ + C)`. -/
lemma lorentzFactor_radiatingMomentum (hb : ‖b‖ = 1) {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ≠ 0)
    (hp : ⟪p₀, b⟫_ℝ = 0) {t : ℝ} (ht : 0 < s.decayPhase 𝓕 B p₀ t) :
    s.lorentzFactor 𝓕.c (s.radiatingMomentum 𝓕 b B p₀ t) =
      Real.cosh (s.decayPhase 𝓕 B p₀ t) / Real.sinh (s.decayPhase 𝓕 B p₀ t) := by
  have hm := s.mass_pos
  have hc := 𝓕.c.pos
  have hn : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  have hcross : ‖p₀ ⨯ₑ₃ b‖ ^ 2 = ‖p₀‖ ^ 2 := by
    rw [norm_cross_of_norm_eq_one hb, hp, zero_smul, sub_zero]
  have hs := Real.sinh_pos_iff.mpr ht
  have hrot (θ : ℝ) : ‖Real.cos θ • p₀ + Real.sin θ • (p₀ ⨯ₑ₃ b)‖ ^ 2 = ‖p₀‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (p₀ ⨯ₑ₃ b) p₀, inner_cross_left_self, norm_smul, norm_smul, mul_pow, mul_pow,
      hcross, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination ‖p₀‖ ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [← sq_eq_sq₀ (s.lorentzFactor_pos 𝓕.c _).le (div_pos (Real.cosh_pos _) hs).le,
    lorentzFactor_sq, radiatingMomentum, norm_smul, mul_pow, hrot, Real.norm_eq_abs, sq_abs,
    div_pow (Real.cosh _), Real.cosh_sq, sinh_decayPhase_zero]
  field_simp

/-- The explicit momentum satisfies the equation of motion as long as the phase `t / τ + C` is
positive. -/
lemma hasDerivAt_radiatingMomentum (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ≠ 0) (hp : ⟪p₀, b⟫_ℝ = 0) {t : ℝ}
    (ht : 0 < s.decayPhase 𝓕 B p₀ t) (t' : Time) (x : Space) :
    HasDerivAt (s.radiatingMomentum 𝓕 b B p₀) (s.radiatingForce 𝓕 b B t' x
      (s.relativisticVelocity 𝓕.c (s.radiatingMomentum 𝓕 b B p₀ t))) t := by
  have hτ := radiativeDecayTime_pos (𝓕 := 𝓕) hq hB
  have hs := Real.sinh_pos_iff.mpr ht
  have hch := Real.cosh_pos (s.decayPhase 𝓕 B p₀ t)
  have hpb : (p₀ ⨯ₑ₃ b) ⨯ₑ₃ b = -p₀ := by
    rw [cross_cross_of_norm_eq_one hb, hp, zero_smul, zero_sub]
  have hy : HasDerivAt (s.decayPhase 𝓕 B p₀) (1 / s.radiativeDecayTime 𝓕 B) t :=
    ((hasDerivAt_id t).div_const _).add_const _
  have hθ : HasDerivAt (s.decayAngle 𝓕 B p₀) (s.gyrofrequency B *
      (Real.sinh (s.decayPhase 𝓕 B p₀ t) / Real.cosh (s.decayPhase 𝓕 B p₀ t))) t := by
    refine (((hy.cosh.log hch.ne').sub_const _).const_mul
      (s.gyrofrequency B * s.radiativeDecayTime 𝓕 B)).congr_deriv ?_
    field_simp
  have hρ : HasDerivAt
      (fun t => Real.sinh (s.decayPhase 𝓕 B p₀ 0) / Real.sinh (s.decayPhase 𝓕 B p₀ t))
      (-(Real.cosh (s.decayPhase 𝓕 B p₀ t) / Real.sinh (s.decayPhase 𝓕 B p₀ t) /
        s.radiativeDecayTime 𝓕 B) *
        (Real.sinh (s.decayPhase 𝓕 B p₀ 0) / Real.sinh (s.decayPhase 𝓕 B p₀ t))) t := by
    simp only [div_eq_mul_inv (Real.sinh (s.decayPhase 𝓕 B p₀ 0))]
    refine ((hy.sinh.fun_inv hs.ne').const_mul _).congr_deriv ?_
    field_simp
  refine (hρ.fun_smul ((hθ.cos.smul_const p₀).fun_add
    (hθ.sin.smul_const (p₀ ⨯ₑ₃ b)))).congr_deriv ?_
  rw [radiatingForce, lorentzForce_uniform_relativisticVelocity,
    magneticReactionForce_of_perpendicular hb (inner_radiatingMomentum hp t),
    lorentzFactor_radiatingMomentum hb hp₀ hp ht, radiatingMomentum, cross_smul_left,
    cross_add_left, cross_smul_left, cross_smul_left, hpb, div_div_eq_mul_div]
  module

/-!

## C. The motion with a velocity along the field

-/

/-- The force on a particle with the velocity `w` along the field. Its transverse part is the force
that belongs to the transverse momentum `q`, divided by `Γ`. Its part along the field is
`-m w (γ(q)² - 1) / τ`. -/
lemma radiatingForce_boostedMomentum (hb : ‖b‖ = 1) {w : ℝ} (hw : |w| < 𝓕.c)
    {q : EuclideanSpace ℝ (Fin 3)} (hqb : ⟪q, b⟫_ℝ = 0) (t : Time) (x : Space) :
    s.radiatingForce 𝓕 b B t x (s.relativisticVelocity 𝓕.c (s.boostedMomentum 𝓕.c b w q)) =
      (LorentzGroup.γ (w / 𝓕.c))⁻¹ •
          s.radiatingForce 𝓕 b B t x (s.relativisticVelocity 𝓕.c q) -
        (s.mass * w * ((s.lorentzFactor 𝓕.c q ^ 2 - 1) / s.radiativeDecayTime 𝓕 B)) • b := by
  have hc := 𝓕.c.pos
  have hm := s.mass_pos
  have hΓ := LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw)
  have hub : ⟪s.relativisticVelocity 𝓕.c q, b⟫_ℝ = 0 := by
    rw [relativisticVelocity, real_inner_smul_left, hqb, mul_zero]
  have hcross : (w • b + (LorentzGroup.γ (w / 𝓕.c))⁻¹ • s.relativisticVelocity 𝓕.c q) ⨯ₑ₃
      (B • b) = (LorentzGroup.γ (w / 𝓕.c))⁻¹ • (s.relativisticVelocity 𝓕.c q ⨯ₑ₃ (B • b)) := by
    rw [cross_add_left, cross_smul_left, cross_smul_right, cross_self_eq_zero, smul_zero,
      smul_zero, zero_add, cross_smul_left]
  have hn : s.lorentzFactor 𝓕.c q ^ 2 * ‖s.relativisticVelocity 𝓕.c q ⨯ₑ₃ (B • b)‖ ^ 2 / 𝓕.c ^ 2 =
      B ^ 2 * (s.lorentzFactor 𝓕.c q ^ 2 - 1) := by
    rw [norm_cross_uniform_sq hb, hub, zero_smul, sub_zero, mul_left_comm,
      lorentzFactor_sq_mul_norm_velocity_sq]
    field_simp
  have hn' : (LorentzGroup.γ (w / 𝓕.c) * s.lorentzFactor 𝓕.c q) ^ 2 *
      ‖(LorentzGroup.γ (w / 𝓕.c))⁻¹ • (s.relativisticVelocity 𝓕.c q ⨯ₑ₃ (B • b))‖ ^ 2 / 𝓕.c ^ 2 =
        B ^ 2 * (s.lorentzFactor 𝓕.c q ^ 2 - 1) := by
    rw [← hn, norm_smul, norm_inv, Real.norm_of_nonneg hΓ.le]
    field_simp
  have hk : s.mass * w * ((s.lorentzFactor 𝓕.c q ^ 2 - 1) / s.radiativeDecayTime 𝓕 B) =
      s.radiationCoefficient 𝓕 * (B ^ 2 * (s.lorentzFactor 𝓕.c q ^ 2 - 1)) * w := by
    rw [radiativeDecayTime]
    field_simp
  rw [hk, radiatingForce, radiatingForce, magneticReactionForce, magneticReactionForce,
    ← s.lorentzFactor_eq_γ, ← s.lorentzFactor_eq_γ, lorentzFactor_boostedMomentum hb hw hqb,
    relativisticVelocity_boostedMomentum hb hw hqb, lorentzForce, lorentzForce, hcross, hn, hn',
    cross_smul_left]
  simp only [Pi.zero_apply, zero_add]
  module

/-- Let the momentum `q` be a solution of the equation of motion that is perpendicular to the
magnetic field. The momentum with the velocity `w` along the field and the transverse part `q` at
the time `t / Γ` is then also a solution. -/
lemma hasDerivAt_boostedMomentum (hb : ‖b‖ = 1) {w : ℝ} (hw : |w| < 𝓕.c)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} (hqb : ∀ t, ⟪q t, b⟫_ℝ = 0) {t : ℝ} (t' : Time) (x : Space)
    (hd : HasDerivAt q (s.radiatingForce 𝓕 b B t' x
      (s.relativisticVelocity 𝓕.c (q (t / LorentzGroup.γ (w / 𝓕.c)))))
        (t / LorentzGroup.γ (w / 𝓕.c))) :
    HasDerivAt (fun t => s.boostedMomentum 𝓕.c b w (q (t / LorentzGroup.γ (w / 𝓕.c))))
      (s.radiatingForce 𝓕 b B t' x (s.relativisticVelocity 𝓕.c
        (s.boostedMomentum 𝓕.c b w (q (t / LorentzGroup.γ (w / 𝓕.c)))))) t := by
  have hc := 𝓕.c.pos
  have hm := s.mass_pos
  have hΓ := LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw)
  rw [radiatingForce_boostedMomentum hb hw (hqb _)]
  set Γ := LorentzGroup.γ (w / 𝓕.c) with hΓdef
  have hline : HasDerivAt (fun t : ℝ => t / Γ) (1 / Γ) t := (hasDerivAt_id t).div_const Γ
  have hq := hd.scomp t hline
  have hg := (hasDerivAt_lorentzFactor (s := s) (c := 𝓕.c) hd).comp t hline
  have hub : ⟪s.relativisticVelocity 𝓕.c (q (t / Γ)), b⟫_ℝ = 0 := by
    rw [relativisticVelocity, real_inner_smul_left, hqb, mul_zero]
  have hpow : ⟪s.radiatingForce 𝓕 b B t' x (s.relativisticVelocity 𝓕.c (q (t / Γ))),
      s.relativisticVelocity 𝓕.c (q (t / Γ))⟫_ℝ / (s.mass * 𝓕.c ^ 2) =
        -((s.lorentzFactor 𝓕.c (q (t / Γ)) ^ 2 - 1) / s.radiativeDecayTime 𝓕 B) := by
    rw [inner_radiatingForce, norm_cross_uniform_sq hb, hub, zero_smul, sub_zero,
      mul_left_comm (_ ^ 2) (B ^ 2), lorentzFactor_sq_mul_norm_velocity_sq, radiativeDecayTime]
    field_simp
  rw [hpow] at hg
  refine (((hg.const_mul Γ).const_mul (s.mass * w)).smul_const b |>.add hq).congr_deriv ?_
  have h1 : s.mass * w * (Γ * (-((s.lorentzFactor 𝓕.c (q (t / Γ)) ^ 2 - 1) /
      s.radiativeDecayTime 𝓕 B) * (1 / Γ))) =
        -(s.mass * w * ((s.lorentzFactor 𝓕.c (q (t / Γ)) ^ 2 - 1) / s.radiativeDecayTime 𝓕 B)) := by
    field_simp
  rw [h1, one_div, neg_smul, neg_add_eq_sub]

/-!

## D. Existence of the motion

-/

/-- A momentum that satisfies the equation of motion as a function of a real variable gives a
trajectory for `t ≥ 0`. The position is the integral of the velocity. -/
private lemma exists_trajectory_of_hasDerivAt (x₀ : Space) {P : ℝ → EuclideanSpace ℝ (Fin 3)}
    {S : Set ℝ} (hSo : IsOpen S) (hSmem : ∀ t, 0 ≤ t → t ∈ S)
    (hPd : ∀ t ∈ S, ∀ (t' : Time) (x : Space), HasDerivAt P
      (s.radiatingForce 𝓕 b B t' x (s.relativisticVelocity 𝓕.c (P t))) t) :
    ∃ x p, s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p ∧
      x 0 = x₀ ∧ p 0 = P 0 := by
  have hV : ∃ V : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn V S ∧
      ∀ t, V t = s.relativisticVelocity 𝓕.c (P t) := by
    refine ⟨_, ?_, fun t => rfl⟩
    have hPc : ContinuousOn P S := fun t ht => (hPd t ht 0 x₀).continuousAt.continuousWithinAt
    have hgc : ContinuousOn (fun t => s.lorentzFactor 𝓕.c (P t)) S := fun t ht =>
      (hasDerivAt_lorentzFactor (hPd t ht 0 x₀)).continuousAt.continuousWithinAt
    exact ((hgc.mul continuousOn_const).inv₀ fun t _ =>
      mul_ne_zero (s.lorentzFactor_ne_zero 𝓕.c _) s.mass_ne_zero).smul hPc
  obtain ⟨V, hVc, hVeq⟩ := hV
  have hX : ∃ X : ℝ → EuclideanSpace ℝ (Fin 3), X 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivAt X (V t) t := by
    refine ⟨fun t => ∫ u in (0 : ℝ)..t, V u, intervalIntegral.integral_same, fun t ht => ?_⟩
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hVc.stronglyMeasurableAtFilter hSo t (hSmem t ht))
      (hVc.continuousAt (hSo.mem_nhds (hSmem t ht)))
    refine (hVc.mono fun u hu => hSmem u ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht] at hu
    exact hu.1
  obtain ⟨X, hX0, hXd⟩ := hX
  have hvel (t : Time) (ht : 0 ≤ t.val) : ∂ₜᵥ (fun t : Time => X t.val +ᵥ x₀) t = V t.val := by
    rw [derivVec_eq_fderiv_vsub _ x₀]
    simp only [vadd_vsub]
    exact Time.deriv_comp_val (hXd t.val ht)
  refine ⟨fun t => X t.val +ᵥ x₀, fun t => P t.val,
    ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => (hvel t ht).trans (hVeq _), fun t ht => ?_⟩,
    by simp [hX0], ?_⟩
  · have h1 : DifferentiableAt ℝ (fun t : Time => X t.val) t :=
      (hXd t.val ht).differentiableAt.comp t (Time.val_differentiable t)
    exact ((Space.vadd_differentiable x₀).differentiableAt).comp t h1
  · exact (hPd t.val (hSmem _ ht) 0 x₀).differentiableAt.comp t (Time.val_differentiable t)
  · rw [hvel t ht, hVeq]
    exact Time.deriv_comp_val (hPd t.val (hSmem _ ht) t _)
  · simp

/-- For every initial position `x₀` and every initial momentum `p₀` there is a trajectory for
`t ≥ 0` of a charged particle that radiates in a uniform magnetic field. -/
lemma exists_radiating_trajectory (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) (x₀ : Space)
    (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ x p, s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p ∧
      x 0 = x₀ ∧ p 0 = p₀ := by
  have hw := abs_inner_relativisticVelocity_lt (s := s) (c := 𝓕.c) hb p₀
  have hp₀ := boostedMomentum_eq (s := s) (c := 𝓕.c) hb p₀
  set w := ⟪s.relativisticVelocity 𝓕.c p₀, b⟫_ℝ
  set q₀ := p₀ - ⟪p₀, b⟫_ℝ • b with hq₀def
  have hqb : ⟪q₀, b⟫_ℝ = 0 := by
    rw [hq₀def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
    ring
  have hΓ := LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw)
  rcases eq_or_ne q₀ 0 with h0 | h0
  · obtain ⟨x, p, h, hx, hp⟩ := exists_trajectory_of_hasDerivAt (s := s) (𝓕 := 𝓕) (b := b) (B := B)
      x₀ (P := fun _ => s.boostedMomentum 𝓕.c b w 0) isOpen_univ (fun t _ => Set.mem_univ t)
      fun t _ t' x => by
        refine hasDerivAt_boostedMomentum hb hw (q := fun _ => 0) (by simp) t' x ?_
        refine (hasDerivAt_const _ _).congr_deriv ?_
        simp [relativisticVelocity, radiatingForce, lorentzForce, magneticReactionForce]
    exact ⟨x, p, h, hx, hp.trans (h0 ▸ hp₀)⟩
  · obtain ⟨x, p, h, hx, hp⟩ := exists_trajectory_of_hasDerivAt (s := s) (𝓕 := 𝓕) (b := b) (B := B)
      x₀ (P := fun t => s.boostedMomentum 𝓕.c b w
        (s.radiatingMomentum 𝓕 b B q₀ (t / LorentzGroup.γ (w / 𝓕.c))))
      (S := {t | 0 < s.decayPhase 𝓕 B q₀ (t / LorentzGroup.γ (w / 𝓕.c))})
      (by
        refine isOpen_lt continuous_const ?_
        unfold decayPhase
        fun_prop)
      (fun t ht => decayPhase_pos hq hB h0 (div_nonneg ht hΓ.le))
      fun t ht t' x => hasDerivAt_boostedMomentum hb hw (inner_radiatingMomentum hqb) t' x
        (hasDerivAt_radiatingMomentum hb hq hB h0 hqb ht t' x)
    refine ⟨x, p, h, hx, hp.trans ?_⟩
    rw [zero_div, radiatingMomentum_zero h0, hp₀]

end ChargedParticle

end ClassicalMechanics
