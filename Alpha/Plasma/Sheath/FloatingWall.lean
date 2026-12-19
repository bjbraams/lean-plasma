/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.LandauDielectric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The potential of a floating wall

The voltage at which a wall receives equal currents of electrons and ions.

## i. Overview

A wall in contact with a plasma is negative with respect to the plasma. The potential reflects most
of the electrons, so that the electrons and the ions arrive at equal rates. For electrons with a
Maxwellian distribution only those with a kinetic energy of the motion towards the wall above the
potential energy `W` of the wall arrive. Their flux is `n v_T exp (-W / T) / (2 √π)`, with the
temperature `T` in units of energy.

If singly charged ions enter the sheath with the sound speed `√(T / m_i)` at the same density, then
the wall without emission of electrons has the potential energy
`W = (T / 2) log (m_i / (2 π m_e))` for electrons.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.barrierFlux` : The flux of particles over a potential barrier.
- `ClassicalMechanics.ChargedParticle.barrierFlux_eq` : The flux for a Maxwellian distribution.
- `ClassicalMechanics.ChargedParticle.barrierFlux_eq_iff` : The potential for a given flux of ions.
- `ClassicalMechanics.ChargedParticle.floating_wall_iff` : The potential for ions that enter with
  the sound speed.

## iii. Table of contents

- A. The flux over a barrier
- B. The floating wall

## iv. References

* K.-U. Riemann, The Bohm criterion and sheath formation. [ref: riemann_1991]
-/

@[expose] public section

open ClassicalMechanics
open KineticTheory
open Filter MeasureTheory Set Topology

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (kB : BoltzmannConstant) (s : ChargedParticle) (T : Temperature)

/-!

## A. The flux over a barrier

-/

/-- The flux of particles with density `n` and a Maxwellian distribution towards a wall that only
particles with a kinetic energy of the normal motion above `W` reach. -/
noncomputable def barrierFlux (n W : ℝ) : ℝ :=
  ∫ v in Ioi √(2 * W / s.mass), v * s.maxwellianDensity kB T n v

variable {kB s T}

/-- The flux over a barrier is `n v_T exp (-W / (k_B T)) / (2 √π)`. -/
lemma barrierFlux_eq (hT : 0 < (T : ℝ)) (n : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    s.barrierFlux kB T n W =
      n * thermalSpeed s.mass kB T / (2 * √Real.pi) * Real.exp (-(W / (kB * T))) := by
  have hm := s.mass_pos
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have ha2 : thermalSpeed s.mass kB T ^ 2 = 2 * (kB * T) / s.mass := by
    rw [thermalSpeed_sq s.mass_pos, mul_assoc]
  rw [barrierFlux]
  simp only [maxwellianDensity]
  set a := thermalSpeed s.mass kB T
  set v₀ := √(2 * W / s.mass) with hv₀
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => -(a ^ 2 / 2) * (n / (√Real.pi * a)) *
      Real.exp (-(v / a) ^ 2)) (v * (n / (√Real.pi * a) * Real.exp (-(v / a) ^ 2))) v := by
    refine ((((hasDerivAt_id v).div_const a).fun_pow 2).fun_neg.exp.const_mul _).congr_deriv ?_
    simp only [id]
    push_cast
    field_simp
  have hi : Integrable fun v : ℝ => v * (n / (√Real.pi * a) * Real.exp (-(v / a) ^ 2)) := by
    have h := (integrable_mul_exp_neg_mul_sq (b := (a ^ 2)⁻¹) (by positivity)).mul_const
      (n / (√Real.pi * a))
    refine h.congr (Eventually.of_forall fun v => ?_)
    have h1 : -(v / a) ^ 2 = -(a ^ 2)⁻¹ * v ^ 2 := by rw [div_pow]; ring
    simp only [h1]
    ring
  have hlim : Tendsto (fun v : ℝ => -(a ^ 2 / 2) * (n / (√Real.pi * a)) *
      Real.exp (-(v / a) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => -(v / a) ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_id.atTop_div_const ha))
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (-(a ^ 2 / 2) * (n / (√Real.pi * a)))
    rwa [mul_zero] at h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd v₀).continuousAt.continuousWithinAt
    (fun v _ => hd v) hi.integrableOn hlim]
  have h2 : (v₀ / a) ^ 2 = W / (kB * T) := by
    rw [div_pow, hv₀, Real.sq_sqrt (by positivity), ha2]
    field_simp
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h2]
  field_simp
  ring

/-!

## B. The floating wall

-/

/-- The flux of electrons to a wall equals a given flux `Γ` of ions if and only if the potential
energy of the electrons at the wall is `k_B T log (n v_T / (2 √π Γ))`. The flux `Γ` is less than the
flux of the electrons without a barrier. -/
lemma barrierFlux_eq_iff (hT : 0 < (T : ℝ)) {n W Γ : ℝ} (hn : 0 < n) (hW : 0 ≤ W) (hΓ : 0 < Γ) :
    s.barrierFlux kB T n W = Γ ↔
      W = kB * T * Real.log (n * thermalSpeed s.mass kB T / (2 * √Real.pi * Γ)) := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : s.barrierFlux kB T n W = Γ ↔
      Real.exp (W / (kB * T)) = n * thermalSpeed s.mass kB T / (2 * √Real.pi * Γ) := by
    rw [barrierFlux_eq hT n hW, Real.exp_neg, ← div_eq_mul_inv,
      div_eq_iff (Real.exp_pos _).ne', eq_div_iff (by positivity), div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have h2 : 0 < n * thermalSpeed s.mass kB T / (2 * √Real.pi * Γ) := by positivity
  rw [h1, mul_comm _ (Real.log _), ← div_eq_iff hkT.ne']
  constructor
  · intro h
    rw [← h, Real.log_exp]
  · intro h
    rw [h, Real.exp_log h2]

/-- For singly charged ions of mass `M` that enter the sheath with the sound speed `√(k_B T / M)`
and with the density of the electrons, the potential energy of the electrons at a wall without
emission is `(k_B T / 2) log (M / (2 π m))`. -/
lemma floating_wall_iff (hT : 0 < (T : ℝ)) {n W M : ℝ} (hn : 0 < n) (hW : 0 ≤ W) (hM : 0 < M) :
    s.barrierFlux kB T n W = n * √(kB * T / M) ↔
      W = kB * T / 2 * Real.log (M / (2 * Real.pi * s.mass)) := by
  have hm := s.mass_pos
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hπ := Real.pi_pos
  have harg : n * thermalSpeed s.mass kB T / (2 * √Real.pi * (n * √(kB * T / M))) =
      √(M / (2 * Real.pi * s.mass)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, thermalSpeed_sq s.mass_pos, Real.sq_sqrt hπ.le,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2]
    field_simp
  rw [barrierFlux_eq_iff hT hn hW (by positivity), harg, Real.log_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

end ClassicalMechanics.ChargedParticle
