/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Plasma.Relativity.Special.ChargedParticle.BoostedMomentum
public import Plasma.Electromagnetism.PointParticle.Radiation.Reaction
import Plasma.SpaceAndTime.Time.DerivativeIdentities
/-!

# The decay of the energy by radiation in a uniform magnetic field

The motion of a charged particle under the magnetic force and the radiation reaction.

## i. Overview

A particle moves in the uniform static magnetic field `B b` under the Lorentz force and the
Landau–Lifshitz reaction force. The radiation carries energy and momentum away, and the velocity `w`
along the field does not change. The component of the momentum along the field decreases together
with the Lorentz factor.

Let `Γ = (1 - w² / c²)^(-1/2)` be the Lorentz factor for the motion along the field. The Lorentz
factor of the particle satisfies `dγ/dt = -(γ² / Γ² - 1) / τ` with the decay time `τ = m / (K B²)`
and `K = q⁴ / (6 π ε₀ m² c³)`. The solution is `γ = Γ coth (t / (Γ τ) + C)`. In the frame that moves
along the field with the particle the Lorentz factor is `γ / Γ` and the decay time is `τ`. In the
laboratory frame this time is dilated by the factor `Γ`.

If `w = 0`, then `γ = coth (t / τ + C)`. For large times `γ - 1` decays as `exp (-2 t / τ)`, as the
perpendicular energy does in nonrelativistic mechanics.

The solution becomes infinite at the time `-C Γ τ` in the past. The results are therefore stated for
`t ≥ 0`. The module `Plasma.Electromagnetism.PointParticle.Radiation.Orbit` shows that the motion
exists.

## ii. Key results

- `ChargedParticle.radiatingForce` : The sum of the magnetic force and the reaction force.
- `ChargedParticle.radiativeDecayTime` : The decay time `m / (K B²)`.
- `ChargedParticle.IsRelativisticTrajectoryOn.deriv_kineticEnergy_radiating` : The particle loses
  kinetic energy at the rate of the radiated power.
- `ChargedParticle.IsRelativisticTrajectoryOn.inner_velocity_conserved` : The velocity along the
  field is constant.
- `ChargedParticle.IsRelativisticTrajectoryOn.deriv_lorentzFactor_radiating` : The equation
  `dγ/dt = -(γ² / Γ² - 1) / τ`.
- `ChargedParticle.IsRelativisticTrajectoryOn.lorentzFactor_eq_coth` : The solution
  `γ = Γ coth (t / (Γ τ) + C)`.
- `ChargedParticle.IsRelativisticTrajectoryOn.tendsto_lorentzFactor_sub_mul_exp` : The final decay.
- `ChargedParticle.IsRelativisticTrajectoryOn.tendsto_lorentzFactor_sub_one_mul_exp` : Without
  velocity along the field the final decay is that of nonrelativistic mechanics.

## iii. Table of contents

- A. The force and the decay time
- B. The energy and the velocity along the field
- C. The decay of the Lorentz factor

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, problem 16.9(b) on page 772
  for the reaction force. The solution is derived here. [ref: jackson_1999]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 58, equation (36), for a
  numerical formula for the time in which an electron loses its energy. [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma


open Time Space InnerProductSpace Electromagnetism Matrix Filter Topology

namespace ChargedParticle

variable (s : ChargedParticle) (𝓕 : FreeSpace) (b : EuclideanSpace ℝ (Fin 3)) (B : ℝ)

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
  rw [radiatingForce, inner_add_left, inner_lorentzForce_velocity,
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

/-- The Lorentz factor of a particle with the velocity `w` along the magnetic field satisfies
`dγ/dt = -(γ² / Γ² - 1) / τ` with the decay time `τ` and `1 / Γ² = 1 - w² / c²`. -/
lemma IsRelativisticTrajectoryOn.deriv_lorentzFactor_radiating (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I)
    {w : ℝ} (hv : ⟪∂ₜᵥ x t, b⟫_ℝ = w) :
    ∂ₜ (fun t => s.lorentzFactor 𝓕.c (p t)) t =
      -(s.lorentzFactor 𝓕.c (p t) ^ 2 * (1 - (w / 𝓕.c) ^ 2) - 1) /
        s.radiativeDecayTime 𝓕 B := by
  have hc := 𝓕.c.pos
  have h1 := lorentzFactor_sq_mul_norm_velocity_sq (s := s) 𝓕.c (p t)
  rw [h.velocity_eq t ht] at hv
  have h2 : ‖s.relativisticVelocity 𝓕.c (p t) - w • b‖ ^ 2 =
      ‖s.relativisticVelocity 𝓕.c (p t)‖ ^ 2 - w ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hv, norm_smul, hb, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have h3 : s.lorentzFactor 𝓕.c (p t) ^ 2 * (B ^ 2 * (‖s.relativisticVelocity 𝓕.c (p t)‖ ^ 2 -
      w ^ 2)) = B ^ 2 * (s.lorentzFactor 𝓕.c (p t) ^ 2 * (1 - (w / 𝓕.c) ^ 2) - 1) * 𝓕.c ^ 2 := by
    have h4 : (w / 𝓕.c) ^ 2 * 𝓕.c ^ 2 = w ^ 2 := by field_simp
    linear_combination B ^ 2 * h1 + B ^ 2 * s.lorentzFactor 𝓕.c (p t) ^ 2 * h4
  rw [h.deriv_lorentzFactor_eq_power ht, norm_cross_uniform_sq hb, hv, h2, h3, radiativeDecayTime,
    div_div_eq_mul_div]
  field_simp

/-- For a particle without velocity along the magnetic field the Lorentz factor satisfies
`dγ/dt = -(γ² - 1) / τ`. -/
lemma IsRelativisticTrajectoryOn.deriv_lorentzFactor_of_perpendicular (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) I x p) {t : Time} (ht : t ∈ I)
    (hv : ⟪∂ₜᵥ x t, b⟫_ℝ = 0) :
    ∂ₜ (fun t => s.lorentzFactor 𝓕.c (p t)) t =
      -(s.lorentzFactor 𝓕.c (p t) ^ 2 - 1) / s.radiativeDecayTime 𝓕 B := by
  simpa using h.deriv_lorentzFactor_radiating hb ht hv

/-- The solution of `dg/dt = -(g² - 1) / T` for `t ≥ 0` in terms of the ratio `(g - 1) / (g + 1)`.
-/
private lemma ratio_of_deriv {g : Time → ℝ} {T : ℝ} (hg : ∀ t, 0 < g t)
    (hgd : ∀ t : Time, 0 ≤ t.val → DifferentiableAt ℝ g t)
    (hg' : ∀ t : Time, 0 ≤ t.val → ∂ₜ g t = -(g t ^ 2 - 1) / T) {t : Time} (ht : 0 ≤ t.val) :
    (g t - 1) / (g t + 1) = (g 0 - 1) / (g 0 + 1) * Real.exp (-(2 * (t.val / T))) := by
  have hpos (t : Time) : g t + 1 ≠ 0 := (add_pos (hg t) one_pos).ne'
  have hexp (t : Time) : HasDerivAt (fun r : ℝ => Real.exp (2 * (r / T)))
      (Real.exp (2 * (t.val / T)) * (2 * (1 / T))) t.val :=
    ((((hasDerivAt_id t.val).div_const T).const_mul 2).exp)
  have hexpd (t : Time) : DifferentiableAt ℝ (fun t : Time => Real.exp (2 * (t.val / T))) t :=
    (hexp t).differentiableAt.comp t (Time.val_differentiable t)
  have hquot (t : Time) (ht : 0 ≤ t.val) :
      DifferentiableAt ℝ (fun t => (g t - 1) / (g t + 1)) t := by
    simp only [div_eq_mul_inv]
    exact ((hgd t ht).sub_const 1).fun_mul (((hgd t ht).add_const 1).fun_inv (hpos t))
  have hconst := eq_zero_value
    (f := fun t => (g t - 1) / (g t + 1) * Real.exp (2 * (t.val / T)))
    (fun t ht => (hquot t ht).mul (hexpd t)) (fun t ht => ?_) ht
  · simp only [Time.zero_val, zero_div, mul_zero, Real.exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have h1 : ∂ₜ (fun t => g t - 1) t = ∂ₜ g t := by
      rw [Time.deriv_eq, fderiv_sub_const, ← Time.deriv_eq]
    have h2 : ∂ₜ (fun t => g t + 1) t = ∂ₜ g t := by
      rw [Time.deriv_eq, fderiv_add_const, ← Time.deriv_eq]
    have h3 : ∂ₜ (fun t => (g t - 1) / (g t + 1) * Real.exp (2 * (t.val / T))) t =
        ∂ₜ (fun t => (g t - 1) / (g t + 1)) t * Real.exp (2 * (t.val / T)) +
          (g t - 1) / (g t + 1) * ∂ₜ (fun t : Time => Real.exp (2 * (t.val / T))) t := by
      rw [Time.deriv_eq, fderiv_fun_mul (hquot t ht) (hexpd t)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq]
      ring
    have hp0 := hpos t
    rw [h3, Time.deriv_div ((hgd t ht).sub_const 1) ((hgd t ht).add_const 1) hp0, h1, h2,
      Time.deriv_comp_val (hexp t), hg' t ht]
    field_simp
    ring

/-- A positive solution with `(g - 1) / (g + 1)` proportional to `exp (-2 t / T)` is a hyperbolic
cotangent. -/
private lemma eq_coth_of_ratio {g g₀ t T C : ℝ} (hg : 0 < g) (hT : 0 < T) (hC : 0 < C) (ht : 0 ≤ t)
    (h0 : g₀ = Real.cosh C / Real.sinh C)
    (hr : (g - 1) / (g + 1) = (g₀ - 1) / (g₀ + 1) * Real.exp (-(2 * (t / T)))) :
    g = Real.cosh (t / T + C) / Real.sinh (t / T + C) := by
  have key (y : ℝ) (hy : 0 < y) :
      (Real.cosh y / Real.sinh y - 1) / (Real.cosh y / Real.sinh y + 1) = Real.exp (-(2 * y)) := by
    have hs := Real.sinh_pos_iff.mpr hy
    have hch := Real.cosh_pos y
    rw [div_sub_one hs.ne', div_add_one hs.ne', div_div_div_cancel_right₀ hs.ne',
      Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub]
    ring_nf
  set y := t / T + C with hy
  have hypos : 0 < y := add_pos_of_nonneg_of_pos (div_nonneg ht hT.le) hC
  rw [h0, key C hC, ← Real.exp_add, ← neg_add, ← mul_add, add_comm C, ← hy, ← key y hypos] at hr
  have hcoth : 0 < Real.cosh y / Real.sinh y :=
    div_pos (Real.cosh_pos y) (Real.sinh_pos_iff.mpr hypos)
  rw [div_eq_div_iff (by positivity) (by positivity)] at hr
  linarith

/-- A solution with `(g - 1) / (g + 1)` proportional to `exp (-2 t / T)` approaches one at the rate
`2 / T`. -/
private lemma tendsto_of_ratio {g : ℝ → ℝ} {T : ℝ} (hg : ∀ t, 0 < g t) (h1 : 1 ≤ g 0) (hT : 0 < T)
    (hratio : ∀ t, 0 ≤ t →
      (g t - 1) / (g t + 1) = (g 0 - 1) / (g 0 + 1) * Real.exp (-(2 * (t / T)))) :
    Tendsto (fun t : ℝ => (g t - 1) * Real.exp (2 * (t / T))) atTop
      (𝓝 (2 * ((g 0 - 1) / (g 0 + 1)))) := by
  set r := (g 0 - 1) / (g 0 + 1) with hr
  have hr1 : r < 1 := by
    have := hg 0
    rw [hr, div_lt_one (by positivity)]
    linarith
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (h1))
    (add_pos (hg 0) one_pos).le
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * (t / T)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.atTop_div_const hT).const_mul_atTop two_pos)
  have hlim : Tendsto (fun t : ℝ => 2 * r / (1 - r * Real.exp (-(2 * (t / T))))) atTop
      (𝓝 (2 * r)) := by
    have := (tendsto_const_nhds (x := 2 * r)).div ((hexp.const_mul r).const_sub 1) (by simp)
    rw [mul_zero, sub_zero, div_one] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hratio := hratio t ht
  have hg := hg t
  have he : Real.exp (-(2 * (t / T))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := div_nonneg ht hT.le
    linarith
  have hlt : r * Real.exp (-(2 * (t / T))) < 1 :=
    (mul_le_of_le_one_right hr0 he).trans_lt hr1
  have hee : Real.exp (-(2 * (t / T))) * Real.exp (2 * (t / T)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_eq_iff (by positivity)] at hratio
  rw [div_eq_iff (by linarith)]
  set e := Real.exp (-(2 * (t / T)))
  set E := Real.exp (2 * (t / T))
  set g := g t
  have h3 : g * (1 - r * e) = 1 + r * e := by linarith
  have h2 : (g - 1) * (1 - r * e) = 2 * (r * e) := by linarith
  calc 2 * r = 2 * r * (e * E) := by rw [hee, mul_one]
    _ = (g - 1) * (1 - r * e) * E := by rw [h2]; ring
    _ = _ := by ring

/-- The Lorentz factor `Γ` for the constant velocity along the magnetic field is positive and at
most the initial Lorentz factor of the particle. -/
private lemma IsRelativisticTrajectoryOn.γ_bounds (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {w : ℝ}
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = w) :
    0 < LorentzGroup.γ (w / 𝓕.c) ∧ LorentzGroup.γ (w / 𝓕.c) ^ 2 * (1 - (w / 𝓕.c) ^ 2) = 1 ∧
      LorentzGroup.γ (w / 𝓕.c) ≤ s.lorentzFactor 𝓕.c (p 0) := by
  rw [h.velocity_eq 0 (by simp)] at hv
  have hw : |w| < 𝓕.c := hv ▸ abs_inner_relativisticVelocity_lt hb (p 0)
  exact ⟨LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw),
    LorentzGroup.γ_sq_mul_one_sub (SpeedOfLight.abs_div_lt_one hw),
    hv ▸ γ_le_lorentzFactor hb (p 0)⟩

/-- The ratio `γ / Γ`, the Lorentz factor in the frame that moves along the magnetic field with the
particle, for the solution of the equation of motion. -/
private lemma IsRelativisticTrajectoryOn.ratio_div (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {w : ℝ}
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = w) {t : Time} (ht : 0 ≤ t.val) :
    (s.lorentzFactor 𝓕.c (p t) / LorentzGroup.γ (w / 𝓕.c) - 1) /
        (s.lorentzFactor 𝓕.c (p t) / LorentzGroup.γ (w / 𝓕.c) + 1) =
      (s.lorentzFactor 𝓕.c (p 0) / LorentzGroup.γ (w / 𝓕.c) - 1) /
        (s.lorentzFactor 𝓕.c (p 0) / LorentzGroup.γ (w / 𝓕.c) + 1) *
          Real.exp (-(2 * (t.val / (LorentzGroup.γ (w / 𝓕.c) * s.radiativeDecayTime 𝓕 B)))) := by
  obtain ⟨hΓ, hΓ2, -⟩ := h.γ_bounds hb hv
  set Γ := LorentzGroup.γ (w / 𝓕.c)
  have hgd (t : Time) (ht : 0 ≤ t.val) :
      DifferentiableAt ℝ (fun t => s.lorentzFactor 𝓕.c (p t)) t :=
    differentiableAt_lorentzFactor (h.differentiableAt_momentum t ht)
  refine ratio_of_deriv (g := fun t => s.lorentzFactor 𝓕.c (p t) / Γ)
    (fun t => div_pos (s.lorentzFactor_pos 𝓕.c _) hΓ) (fun t ht => ?_) (fun t ht => ?_) ht
  · simp only [div_eq_mul_inv]
    exact (hgd t ht).mul_const _
  · have h1 : 1 - (w / 𝓕.c) ^ 2 = 1 / Γ ^ 2 := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact hΓ2
    simp only [div_eq_mul_inv _ Γ]
    rw [Time.deriv_mul_const _ _ (hgd t ht),
      h.deriv_lorentzFactor_radiating hb ht ((h.inner_velocity_conserved ht).trans hv), h1]
    field_simp

/-- For a particle with the velocity `w` along the magnetic field the ratio `(γ - Γ) / (γ + Γ)`
decays as `exp (-2 t / (Γ τ))`, with `Γ = (1 - w² / c²)^(-1/2)`. -/
lemma IsRelativisticTrajectoryOn.lorentzFactor_ratio (hb : ‖b‖ = 1)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {w : ℝ}
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = w) {t : Time} (ht : 0 ≤ t.val) :
    (s.lorentzFactor 𝓕.c (p t) - LorentzGroup.γ (w / 𝓕.c)) /
        (s.lorentzFactor 𝓕.c (p t) + LorentzGroup.γ (w / 𝓕.c)) =
      (s.lorentzFactor 𝓕.c (p 0) - LorentzGroup.γ (w / 𝓕.c)) /
        (s.lorentzFactor 𝓕.c (p 0) + LorentzGroup.γ (w / 𝓕.c)) *
          Real.exp (-(2 * (t.val / (LorentzGroup.γ (w / 𝓕.c) * s.radiativeDecayTime 𝓕 B)))) := by
  have hΓ := (h.γ_bounds hb hv).1.ne'
  have hr := h.ratio_div hb hv ht
  simpa only [div_sub_one hΓ, div_add_one hΓ, div_div_div_cancel_right₀ hΓ] using hr

/-- For a particle with the velocity `w` along the magnetic field the Lorentz factor is
`Γ coth (t / (Γ τ) + C)`, with `Γ = (1 - w² / c²)^(-1/2)`. The constant `C > 0` is determined by the
initial value. The decay time `Γ τ` is the time `τ` in the frame that moves along the field with the
particle, dilated by the factor `Γ`. -/
lemma IsRelativisticTrajectoryOn.lorentzFactor_eq_coth (hb : ‖b‖ = 1) (hq : s.charge ≠ 0)
    (hB : B ≠ 0)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {w : ℝ}
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = w) {C : ℝ} (hC : 0 < C)
    (h0 : s.lorentzFactor 𝓕.c (p 0) = LorentzGroup.γ (w / 𝓕.c) * (Real.cosh C / Real.sinh C))
    {t : Time} (ht : 0 ≤ t.val) :
    s.lorentzFactor 𝓕.c (p t) = LorentzGroup.γ (w / 𝓕.c) *
      (Real.cosh (t.val / (LorentzGroup.γ (w / 𝓕.c) * s.radiativeDecayTime 𝓕 B) + C) /
        Real.sinh (t.val / (LorentzGroup.γ (w / 𝓕.c) * s.radiativeDecayTime 𝓕 B) + C)) := by
  have hΓ := (h.γ_bounds hb hv).1
  rw [mul_comm (LorentzGroup.γ _) (_ / _), ← div_eq_iff hΓ.ne']
  exact eq_coth_of_ratio (div_pos (s.lorentzFactor_pos 𝓕.c _) hΓ)
    (mul_pos hΓ (radiativeDecayTime_pos hq hB)) hC ht
    ((div_eq_iff hΓ.ne').mpr (h0.trans (mul_comm _ _))) (h.ratio_div hb hv ht)

/-- For a particle without velocity along the magnetic field the Lorentz factor is
`coth (t / τ + C)`, where the constant `C > 0` is determined by the initial value `coth C`. -/
lemma IsRelativisticTrajectoryOn.lorentzFactor_eq_coth_of_perpendicular (hb : ‖b‖ = 1)
    (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p)
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = 0) {C : ℝ} (hC : 0 < C)
    (h0 : s.lorentzFactor 𝓕.c (p 0) = Real.cosh C / Real.sinh C) {t : Time} (ht : 0 ≤ t.val) :
    s.lorentzFactor 𝓕.c (p t) = Real.cosh (t.val / s.radiativeDecayTime 𝓕 B + C) /
      Real.sinh (t.val / s.radiativeDecayTime 𝓕 B + C) := by
  simpa using h.lorentzFactor_eq_coth hb hq hB hv hC (by simpa using h0) ht

/-- For a particle with the velocity `w` along the magnetic field `(γ - Γ) exp (2 t / (Γ τ))` has
the limit `2 Γ (γ₀ - Γ) / (γ₀ + Γ)`, where `γ₀` is the initial Lorentz factor. The Lorentz factor
approaches the value `Γ = (1 - w² / c²)^(-1/2)` for motion along the field. -/
lemma IsRelativisticTrajectoryOn.tendsto_lorentzFactor_sub_mul_exp (hb : ‖b‖ = 1)
    (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : s.IsRelativisticTrajectoryOn 𝓕.c (s.radiatingForce 𝓕 b B) {t | 0 ≤ t.val} x p) {w : ℝ}
    (hv : ⟪∂ₜᵥ x 0, b⟫_ℝ = w) :
    Tendsto (fun t : ℝ => (s.lorentzFactor 𝓕.c (p ⟨t⟩) - LorentzGroup.γ (w / 𝓕.c)) *
        Real.exp (2 * (t / (LorentzGroup.γ (w / 𝓕.c) * s.radiativeDecayTime 𝓕 B)))) atTop
      (𝓝 (2 * LorentzGroup.γ (w / 𝓕.c) *
        ((s.lorentzFactor 𝓕.c (p 0) - LorentzGroup.γ (w / 𝓕.c)) /
          (s.lorentzFactor 𝓕.c (p 0) + LorentzGroup.γ (w / 𝓕.c))))) := by
  obtain ⟨hΓ, -, hΓ1⟩ := h.γ_bounds hb hv
  have h00 : (⟨0⟩ : Time) = 0 := by ext; simp
  have hlim := tendsto_of_ratio
    (g := fun t => s.lorentzFactor 𝓕.c (p ⟨t⟩) / LorentzGroup.γ (w / 𝓕.c))
    (fun t => div_pos (s.lorentzFactor_pos 𝓕.c _) hΓ) (by rwa [h00, one_le_div hΓ])
    (mul_pos hΓ (radiativeDecayTime_pos hq hB)) fun t ht => by
      rw [h00]
      exact h.ratio_div hb hv (t := ⟨t⟩) ht
  set Γ := LorentzGroup.γ (w / 𝓕.c)
  have hne := hΓ.ne'
  have hlim2 := hlim.const_mul Γ
  rw [h00, div_sub_one hne, div_add_one hne, div_div_div_cancel_right₀ hne, mul_left_comm,
    ← mul_assoc] at hlim2
  refine hlim2.congr fun t => ?_
  field_simp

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
  simpa using h.tendsto_lorentzFactor_sub_mul_exp hb hq hB hv

end ChargedParticle

end ClassicalMechanics
