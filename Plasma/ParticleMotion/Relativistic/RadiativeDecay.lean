/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Plasma.ParticleMotion.Relativistic.RadiationReaction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Plasma.VectorCalculus.TimeDerivative
/-!

# The decay of the energy by radiation in a uniform magnetic field

The motion of a charged particle under the magnetic force and the radiation reaction.

## i. Overview

A particle moves in the uniform static magnetic field `B b` under the Lorentz force and the
Landau–Lifshitz reaction force. The radiation carries energy and momentum away, and the velocity
along the field does not change. The component of the momentum along the field decreases together
with the Lorentz factor.

If the velocity along the field is zero, then the Lorentz factor satisfies `dγ/dt = -(γ² - 1) / τ`
with the decay time `τ = m / (K B²)` and `K = q⁴ / (6 π ε₀ m² c³)`. The solution is
`γ = coth (t / τ + C)`. For large times `γ - 1` decays as `exp (-2 t / τ)`, as the perpendicular
energy does in nonrelativistic mechanics.

The solution becomes infinite at the time `-C τ` in the past. It is therefore a trajectory for
`t ≥ 0` only and cannot be continued to all times. The last section gives the motion explicitly and
so shows that it exists.

## ii. Key results

- `Plasma.Species.radiatingForce` : The sum of the magnetic force and the reaction force.
- `Plasma.Species.radiativeDecayTime` : The decay time `m / (K B²)`.
- `Plasma.Species.IsRelativisticTrajectoryOn.deriv_kineticEnergy_radiating` : The particle loses
  kinetic energy at the rate of the radiated power.
- `Plasma.Species.IsRelativisticTrajectoryOn.inner_velocity_conserved` : The velocity along the
  field is constant.
- `Plasma.Species.IsRelativisticTrajectoryOn.deriv_lorentzFactor_radiating` : The equation
  `dγ/dt = -(γ² - 1) / τ`.
- `Plasma.Species.IsRelativisticTrajectoryOn.lorentzFactor_eq_coth` : The solution
  `γ = coth (t / τ + C)`.
- `Plasma.Species.IsRelativisticTrajectoryOn.tendsto_lorentzFactor_sub_one_mul_exp` : The final
  decay is that of nonrelativistic mechanics.
- `Plasma.Species.exists_radiating_trajectory` : The motion exists for every momentum perpendicular
  to the field.

## iii. Table of contents

- A. The force and the decay time
- B. The energy and the velocity along the field
- C. The decay of the Lorentz factor
- D. Existence of the motion

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, problem 16.9(b) on page 772
  for the reaction force. The solution is derived here. [ref: jackson_1999]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix Filter Topology

namespace Species

variable (s : Species) (𝓕 : FreeSpace) (b : EuclideanSpace ℝ (Fin 3)) (B : ℝ)

/-!

## A. The force and the decay time

-/

/-- The force on a particle in the uniform static magnetic field `B b`, with the radiation reaction
of Landau and Lifshitz. -/
noncomputable def radiatingForce (t : Time) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  s.lorentzForce 0 (fun _ _ => B • b) t x v + s.magneticReactionForce 𝓕 (B • b) v

/-- The decay time `m / (K B²)` with `K = q⁴ / (6 π ε₀ m² c³)`. The energy of slow particles decays
in half of this time by the factor `e`. -/
noncomputable def radiativeDecayTime : ℝ := s.mass / (s.radiationCoefficient 𝓕 * B ^ 2)

variable {s 𝓕 b B}

/-- The decay time is positive for a charged particle in a nonzero magnetic field. -/
lemma radiativeDecayTime_pos (hq : s.charge ≠ 0) (hB : B ≠ 0) : 0 < s.radiativeDecayTime 𝓕 B :=
  div_pos s.mass_pos (mul_pos (s.radiationCoefficient_pos 𝓕 hq) (by positivity))

/-- The power of the magnetic force and the reaction force is the negative of the radiated power
`K γ² ‖v ⨯ B‖²`. -/
lemma inner_radiatingForce (t : Time) (x : Space) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.radiatingForce 𝓕 b B t x (s.relativisticVelocity 𝓕.c p₀), s.relativisticVelocity 𝓕.c p₀⟫_ℝ =
      -(s.radiationCoefficient 𝓕 * (s.lorentzFactor 𝓕.c p₀ ^ 2 *
        ‖s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ (B • b)‖ ^ 2)) := by
  rw [radiatingForce, inner_add_left, inner_lorentzForce_self,
    inner_magneticReactionForce_relativisticVelocity]
  simp

/-- The component of the force along the magnetic field. Only the reaction force contributes. -/
lemma inner_radiatingForce_direction (t : Time) (x : Space) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.radiatingForce 𝓕 b B t x (s.relativisticVelocity 𝓕.c p₀), b⟫_ℝ =
      -(s.radiationCoefficient 𝓕 * (s.lorentzFactor 𝓕.c p₀ ^ 2 *
        ‖s.relativisticVelocity 𝓕.c p₀ ⨯ₑ₃ (B • b)‖ ^ 2)) / 𝓕.c ^ 2 *
          ⟪s.relativisticVelocity 𝓕.c p₀, b⟫_ℝ := by
  rw [radiatingForce, magneticReactionForce, lorentzForce, ← s.lorentzFactor_eq_γ]
  simp only [Pi.zero_apply, zero_add, inner_add_left, inner_sub_left, real_inner_smul_left,
    cross_smul_right, inner_cross_right_self]
  ring

/-!

## B. The energy and the velocity along the field

-/

variable {I : Set Time} {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)}

/-- The Lorentz factor of a radiating particle decreases at the rate of the radiated power in units
of the rest energy. -/
lemma IsRelativisticTrajectoryOn.deriv_lorentzFactor_eq_power
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I) :
    ∂ₜ (fun t => s.lorentzFactor 𝓕.c (p t)) t =
      -(s.radiationCoefficient 𝓕 * (s.lorentzFactor 𝓕.c (p t) ^ 2 *
        ‖s.relativisticVelocity 𝓕.c (p t) ⨯ₑ₃ (B • b)‖ ^ 2)) / (s.mass * 𝓕.c ^ 2) := by
  rw [deriv_lorentzFactor (h.differentiableAt_momentum t ht), h.newton_second_law t ht,
    h.velocity_eq t ht, inner_radiatingForce]

/-- The Lorentz factor is a differentiable function of time if the momentum is. -/
lemma differentiableAt_lorentzFactor {c : SpeedOfLight} {t : Time} (hp : DifferentiableAt ℝ p t) :
    DifferentiableAt ℝ (fun t => s.lorentzFactor c (p t)) t := by
  have h : DifferentiableAt ℝ (fun t => 1 + ‖p t‖ ^ 2 * ((s.mass * c) ^ 2)⁻¹) t :=
    ((hp.norm_sq ℝ).mul_const _).const_add 1
  simp only [← div_eq_mul_inv] at h
  exact h.sqrt (by positivity)

/-- The kinetic energy of a particle decreases at the rate of the power that it radiates when the
magnetic field accelerates it. -/
lemma IsRelativisticTrajectoryOn.deriv_kineticEnergy_radiating
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I) :
    ∂ₜ (fun t => s.relativisticKineticEnergy 𝓕.c (p t)) t =
      -s.radiatedPower 𝓕 (∂ₜᵥ x t)
        ((s.charge / (s.lorentzFactor 𝓕.c (p t) * s.mass)) • (∂ₜᵥ x t ⨯ₑ₃ (B • b))) := by
  have hg := differentiableAt_lorentzFactor (s := s) (c := 𝓕.c) (h.differentiableAt_momentum t ht)
  have hne : s.mass * (𝓕.c : ℝ) ^ 2 ≠ 0 := (mul_pos s.mass_pos (pow_pos 𝓕.c.pos 2)).ne'
  simp only [relativisticKineticEnergy]
  rw [Time.deriv_mul_const _ _ (hg.sub_const 1), Time.deriv_eq, fderiv_sub_const, ← Time.deriv_eq,
    h.deriv_lorentzFactor_eq_power ht, div_mul_cancel₀ _ hne, h.velocity_eq t ht,
    radiatedPower_magnetic]

/-- The component of the velocity along the magnetic field has zero rate of change. The reaction
force reduces the momentum along the field in proportion to the Lorentz factor. -/
lemma IsRelativisticTrajectoryOn.deriv_inner_velocity
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I) :
    DifferentiableAt ℝ (fun t => ⟪s.relativisticVelocity 𝓕.c (p t), b⟫_ℝ) t ∧
      ∂ₜ (fun t => ⟪s.relativisticVelocity 𝓕.c (p t), b⟫_ℝ) t = 0 := by
  have hm := s.mass_pos
  have hc := 𝓕.c.pos
  have hp := h.differentiableAt_momentum t ht
  have hg := differentiableAt_lorentzFactor (s := s) (c := 𝓕.c) hp
  have hgm : DifferentiableAt ℝ (fun t => s.lorentzFactor 𝓕.c (p t) * s.mass) t := hg.mul_const _
  have hpb : DifferentiableAt ℝ (fun t => ⟪p t, b⟫_ℝ) t := hp.inner ℝ (differentiableAt_const b)
  have hne (t : Time) : s.lorentzFactor 𝓕.c (p t) * s.mass ≠ 0 :=
    mul_ne_zero (s.lorentzFactor_ne_zero 𝓕.c _) s.mass_ne_zero
  have heq : (fun t => ⟪s.relativisticVelocity 𝓕.c (p t), b⟫_ℝ) =
      fun t => ⟪p t, b⟫_ℝ / (s.lorentzFactor 𝓕.c (p t) * s.mass) := by
    funext t
    rw [relativisticVelocity, real_inner_smul_left, inv_mul_eq_div]
  have hdb : ∂ₜ (fun t => ⟪p t, b⟫_ℝ) t = ⟪∂ₜ p t, b⟫_ℝ := by
    rw [Time.deriv_inner hp (differentiableAt_const b), Time.deriv_const, inner_zero_right,
      add_zero]
  have hw : ⟪p t, b⟫_ℝ = s.lorentzFactor 𝓕.c (p t) * s.mass *
      ⟪s.relativisticVelocity 𝓕.c (p t), b⟫_ℝ := by
    rw [← real_inner_smul_left, lorentzFactor_mul_mass_smul_relativisticVelocity]
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hpb.fun_mul (hgm.fun_inv (hne t))
  rw [Time.deriv_div hpb hgm (hne t), Time.deriv_mul_const _ _ hg, hdb, h.newton_second_law t ht,
    h.velocity_eq t ht, inner_radiatingForce_direction, h.deriv_lorentzFactor_eq_power ht, hw]
  field_simp
  ring

/-- A real function of time with zero derivative for `t ≥ 0` has its initial value for `t ≥ 0`. -/
private lemma eq_zero_value {f : Time → ℝ} (hf : ∀ t : Time, 0 ≤ t.val → DifferentiableAt ℝ f t)
    (h : ∀ t : Time, 0 ≤ t.val → ∂ₜ f t = 0) {t : Time} (ht : 0 ≤ t.val) : f t = f 0 := by
  have hd (τ : ℝ) (hτ : 0 ≤ τ) : HasDerivAt (fun τ : ℝ => f ⟨τ⟩) 0 τ := by
    have h1 := hasDerivAt_comp_toRealCLE_symm f τ (hf ⟨τ⟩ hτ)
    rw [show ∂ₜ f (toRealCLE.symm τ) = 0 from h ⟨τ⟩ hτ] at h1
    exact h1
  have h2 := constant_of_has_deriv_right_zero (a := 0) (b := t.val)
    (fun τ hτ => (hd τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ hτ.1).hasDerivWithinAt) t.val ⟨ht, le_rfl⟩
  rwa [show (⟨0⟩ : Time) = 0 by ext; simp] at h2

/-- The velocity along the magnetic field is constant although the particle radiates. -/
lemma IsRelativisticTrajectoryOn.inner_velocity_conserved
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {t : Time}
    (ht : 0 ≤ t.val) : ⟪∂ₜᵥ x t, b⟫_ℝ = ⟪∂ₜᵥ x 0, b⟫_ℝ := by
  rw [h.velocity_eq t ht, h.velocity_eq 0 (by simp)]
  exact eq_zero_value (f := fun t => ⟪s.relativisticVelocity 𝓕.c (p t), b⟫_ℝ)
    (fun t ht => (h.deriv_inner_velocity ht).1) (fun t ht => (h.deriv_inner_velocity ht).2) ht

/-!

## C. The decay of the Lorentz factor

-/

/-- The square of `γ v` is `(γ² - 1) c²`. -/
lemma lorentzFactor_sq_mul_norm_velocity_sq (c : SpeedOfLight) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p₀ ^ 2 * ‖s.relativisticVelocity c p₀‖ ^ 2 =
      (s.lorentzFactor c p₀ ^ 2 - 1) * c ^ 2 := by
  have hc := c.pos
  have hg := s.lorentzFactor_pos c p₀
  have hv : ‖s.relativisticVelocity c p₀‖ ^ 2 = (1 - 1 / s.lorentzFactor c p₀ ^ 2) * c ^ 2 := by
    rw [← norm_relativisticVelocity_div_sq]
    field_simp
  rw [hv]
  field_simp

/-- If the velocity along the magnetic field is zero, then the Lorentz factor satisfies
`dγ/dt = -(γ² - 1) / τ` with the decay time `τ`. -/
lemma IsRelativisticTrajectoryOn.deriv_lorentzFactor_radiating (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I)
    (hv : ⟪∂ₜᵥ x t, b⟫_ℝ = 0) :
    ∂ₜ (fun t => s.lorentzFactor 𝓕.c (p t)) t =
      -(s.lorentzFactor 𝓕.c (p t) ^ 2 - 1) / s.radiativeDecayTime 𝓕 B := by
  have hc := 𝓕.c.pos
  rw [h.velocity_eq t ht] at hv
  rw [h.deriv_lorentzFactor_eq_power ht, norm_cross_uniform_sq hb, hv, zero_smul, sub_zero,
    radiativeDecayTime, div_div_eq_mul_div, mul_left_comm (_ ^ 2) (B ^ 2),
    lorentzFactor_sq_mul_norm_velocity_sq]
  field_simp

/-- For a particle without velocity along the magnetic field the ratio `(γ - 1) / (γ + 1)` decays
as `exp (-2 t / τ)`. -/
lemma IsRelativisticTrajectoryOn.lorentzFactor_ratio (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p)
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = 0) {t : Time} (ht : 0 ≤ t.val) :
    (s.lorentzFactor 𝓕.c (p t) - 1) / (s.lorentzFactor 𝓕.c (p t) + 1) =
      (s.lorentzFactor 𝓕.c (p 0) - 1) / (s.lorentzFactor 𝓕.c (p 0) + 1) *
        Real.exp (-(2 * (t.val / s.radiativeDecayTime 𝓕 B))) := by
  set τ := s.radiativeDecayTime 𝓕 B
  set g : Time → ℝ := fun t => s.lorentzFactor 𝓕.c (p t) with hgdef
  have hpos (t : Time) : g t + 1 ≠ 0 := (add_pos (s.lorentzFactor_pos 𝓕.c (p t)) one_pos).ne'
  have hgd (t : Time) (ht : 0 ≤ t.val) : DifferentiableAt ℝ g t :=
    differentiableAt_lorentzFactor (h.differentiableAt_momentum t ht)
  have hg' (t : Time) (ht : 0 ≤ t.val) : ∂ₜ g t = -(g t ^ 2 - 1) / τ :=
    h.deriv_lorentzFactor_radiating hb ht ((h.inner_velocity_conserved ht).trans hv)
  have hexp (t : Time) : HasDerivAt (fun τ' : ℝ => Real.exp (2 * (τ' / τ)))
      (Real.exp (2 * (t.val / τ)) * (2 * (1 / τ))) t.val :=
    ((((hasDerivAt_id t.val).div_const τ).const_mul 2).exp)
  have hexpd (t : Time) : DifferentiableAt ℝ (fun t : Time => Real.exp (2 * (t.val / τ))) t :=
    (hexp t).differentiableAt.comp t (Time.val_differentiable t)
  have hquot (t : Time) (ht : 0 ≤ t.val) :
      DifferentiableAt ℝ (fun t => (g t - 1) / (g t + 1)) t := by
    simp only [div_eq_mul_inv]
    exact ((hgd t ht).sub_const 1).fun_mul (((hgd t ht).add_const 1).fun_inv (hpos t))
  have hconst := eq_zero_value
    (f := fun t => (g t - 1) / (g t + 1) * Real.exp (2 * (t.val / τ)))
    (fun t ht => (hquot t ht).mul (hexpd t)) (fun t ht => ?_) ht
  · simp only [Time.zero_val, zero_div, mul_zero, Real.exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have h1 : ∂ₜ (fun t => g t - 1) t = ∂ₜ g t := by
      rw [Time.deriv_eq, fderiv_sub_const, ← Time.deriv_eq]
    have h2 : ∂ₜ (fun t => g t + 1) t = ∂ₜ g t := by
      rw [Time.deriv_eq, fderiv_add_const, ← Time.deriv_eq]
    have h3 : ∂ₜ (fun t => (g t - 1) / (g t + 1) * Real.exp (2 * (t.val / τ))) t =
        ∂ₜ (fun t => (g t - 1) / (g t + 1)) t * Real.exp (2 * (t.val / τ)) +
          (g t - 1) / (g t + 1) * ∂ₜ (fun t : Time => Real.exp (2 * (t.val / τ))) t := by
      rw [Time.deriv_eq, fderiv_fun_mul (hquot t ht) (hexpd t)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq]
      ring
    have hp0 := hpos t
    rw [h3, Time.deriv_div ((hgd t ht).sub_const 1) ((hgd t ht).add_const 1) hp0, h1, h2,
      Time.deriv_comp_val (hexp t), hg' t ht]
    field_simp
    ring

/-- For a particle without velocity along the magnetic field the Lorentz factor is
`coth (t / τ + C)`, where the constant `C > 0` is determined by the initial value `coth C`. -/
lemma IsRelativisticTrajectoryOn.lorentzFactor_eq_coth (hb : ‖b‖ = 1) (hq : s.charge ≠ 0)
    (hB : B ≠ 0)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p)
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = 0) {C : ℝ} (hC : 0 < C)
    (h0 : s.lorentzFactor 𝓕.c (p 0) = Real.cosh C / Real.sinh C) {t : Time} (ht : 0 ≤ t.val) :
    s.lorentzFactor 𝓕.c (p t) = Real.cosh (t.val / s.radiativeDecayTime 𝓕 B + C) /
      Real.sinh (t.val / s.radiativeDecayTime 𝓕 B + C) := by
  have hτ := radiativeDecayTime_pos (𝓕 := 𝓕) hq hB
  have hr := h.lorentzFactor_ratio hb hv ht
  have key (y : ℝ) (hy : 0 < y) :
      (Real.cosh y / Real.sinh y - 1) / (Real.cosh y / Real.sinh y + 1) = Real.exp (-(2 * y)) := by
    have hs := Real.sinh_pos_iff.mpr hy
    have hch := Real.cosh_pos y
    rw [div_sub_one hs.ne', div_add_one hs.ne', div_div_div_cancel_right₀ hs.ne',
      Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub]
    ring_nf
  set y := t.val / s.radiativeDecayTime 𝓕 B + C with hy
  have hypos : 0 < y := add_pos_of_nonneg_of_pos (div_nonneg ht hτ.le) hC
  rw [h0, key C hC, ← Real.exp_add, ← neg_add, ← mul_add, add_comm C, ← hy, ← key y hypos] at hr
  have hg := s.lorentzFactor_pos 𝓕.c (p t)
  have hcoth : 0 < Real.cosh y / Real.sinh y :=
    div_pos (Real.cosh_pos y) (Real.sinh_pos_iff.mpr hypos)
  rw [div_eq_div_iff (by positivity) (by positivity)] at hr
  linarith

/-- For a particle without velocity along the magnetic field `(γ - 1) exp (2 t / τ)` has the limit
`2 (γ₀ - 1) / (γ₀ + 1)`, where `γ₀` is the initial Lorentz factor. The energy finally decays at the
rate `2 / τ` of nonrelativistic mechanics. -/
lemma IsRelativisticTrajectoryOn.tendsto_lorentzFactor_sub_one_mul_exp (hb : ‖b‖ = 1)
    (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p)
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = 0) :
    Tendsto (fun t : ℝ => (s.lorentzFactor 𝓕.c (p ⟨t⟩) - 1) *
        Real.exp (2 * (t / s.radiativeDecayTime 𝓕 B))) atTop
      (𝓝 (2 * ((s.lorentzFactor 𝓕.c (p 0) - 1) / (s.lorentzFactor 𝓕.c (p 0) + 1)))) := by
  have hτ := radiativeDecayTime_pos (𝓕 := 𝓕) hq hB
  set τ := s.radiativeDecayTime 𝓕 B
  set r := (s.lorentzFactor 𝓕.c (p 0) - 1) / (s.lorentzFactor 𝓕.c (p 0) + 1) with hr
  have hr1 : r < 1 := by
    have := s.lorentzFactor_pos 𝓕.c (p 0)
    rw [hr, div_lt_one (by positivity)]
    linarith
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (s.one_le_lorentzFactor 𝓕.c _))
    (add_pos (s.lorentzFactor_pos 𝓕.c _) one_pos).le
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * (t / τ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.atTop_div_const hτ).const_mul_atTop two_pos)
  have hlim : Tendsto (fun t : ℝ => 2 * r / (1 - r * Real.exp (-(2 * (t / τ))))) atTop
      (𝓝 (2 * r)) := by
    have := (tendsto_const_nhds (x := 2 * r)).div ((hexp.const_mul r).const_sub 1) (by simp)
    rw [mul_zero, sub_zero, div_one] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hratio := h.lorentzFactor_ratio hb hv (t := ⟨t⟩) ht
  change _ = r * Real.exp (-(2 * (t / τ))) at hratio
  have hg := s.lorentzFactor_pos 𝓕.c (p ⟨t⟩)
  have he : Real.exp (-(2 * (t / τ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := div_nonneg ht hτ.le
    linarith
  have hlt : r * Real.exp (-(2 * (t / τ))) < 1 :=
    (mul_le_of_le_one_right hr0 he).trans_lt hr1
  have hee : Real.exp (-(2 * (t / τ))) * Real.exp (2 * (t / τ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_eq_iff (by positivity)] at hratio
  rw [div_eq_iff (by linarith)]
  set e := Real.exp (-(2 * (t / τ)))
  set E := Real.exp (2 * (t / τ))
  set g := s.lorentzFactor 𝓕.c (p ⟨t⟩)
  have h1 : g * (1 - r * e) = 1 + r * e := by linarith
  have h2 : (g - 1) * (1 - r * e) = 2 * (r * e) := by linarith
  calc 2 * r = 2 * r * (e * E) := by rw [hee, mul_one]
    _ = (g - 1) * (1 - r * e) * E := by rw [h2]; ring
    _ = _ := by ring

/-!

## D. Existence of the motion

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
  rw [cross_smul_right, cross_smul_right, cross_smul_left, cross_direction_cross_direction hb,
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
    rw [norm_cross_direction hb, hp, zero_smul, sub_zero]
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
    rw [cross_direction_cross_direction hb, hp, zero_smul, zero_sub]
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

/-- For every position `x₀` and every nonzero momentum `p₀` perpendicular to the magnetic field
there is a trajectory for `t ≥ 0` of a particle that radiates. -/
lemma exists_radiating_trajectory (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) (x₀ : Space)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ≠ 0) (hp : ⟪p₀, b⟫_ℝ = 0) :
    ∃ x p, s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p ∧
      x 0 = x₀ ∧ p 0 = p₀ := by
  set S : Set ℝ := {t | 0 < s.decayPhase 𝓕 B p₀ t}
  have hSo : IsOpen S := by
    refine isOpen_lt continuous_const ?_
    unfold decayPhase
    fun_prop
  have hSmem (t : ℝ) (ht : 0 ≤ t) : t ∈ S := decayPhase_pos hq hB hp₀ ht
  have hPd (t : ℝ) (ht : t ∈ S) (t' : Time) (x : Space) :=
    hasDerivAt_radiatingMomentum (𝓕 := 𝓕) hb hq hB hp₀ hp ht t' x
  have hV : ∃ V : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn V S ∧
      ∀ t, V t = s.relativisticVelocity 𝓕.c (s.radiatingMomentum 𝓕 b B p₀ t) := by
    refine ⟨_, ?_, fun t => rfl⟩
    have hPc : ContinuousOn (s.radiatingMomentum 𝓕 b B p₀) S :=
      fun t ht => (hPd t ht 0 x₀).continuousAt.continuousWithinAt
    have hgc : ContinuousOn (fun t => s.lorentzFactor 𝓕.c (s.radiatingMomentum 𝓕 b B p₀ t)) S := by
      simp only [lorentzFactor]
      exact (((hPc.norm.pow 2).div_const _).const_add 1).sqrt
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
  refine ⟨fun t => X t.val +ᵥ x₀, fun t => s.radiatingMomentum 𝓕 b B p₀ t.val,
    ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => (hvel t ht).trans (hVeq _), fun t ht => ?_⟩,
    by simp [hX0], ?_⟩
  · have h1 : DifferentiableAt ℝ (fun t : Time => X t.val) t :=
      (hXd t.val ht).differentiableAt.comp t (Time.val_differentiable t)
    exact ((Space.vadd_differentiable x₀).differentiableAt).comp t h1
  · exact (hPd t.val (hSmem _ ht) 0 x₀).differentiableAt.comp t (Time.val_differentiable t)
  · rw [hvel t ht, hVeq]
    exact Time.deriv_comp_val (hPd t.val (hSmem _ ht) t _)
  · simpa using radiatingMomentum_zero hp₀

end Species

end Plasma
