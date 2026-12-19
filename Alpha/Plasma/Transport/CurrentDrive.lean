/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Fusion.SlowingDown
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Current drive by fast ions

The current and the efficiency of an injected beam of fast ions.

## i. Overview

A beam of fast ions that slows down in the plasma carries a parallel current and transfers its
momentum and its energy to the plasma. If `S` particles per unit volume and time are injected at the
speed `v_b` and keep their direction, then `S / |dv/dt|` particles per unit volume and speed have
the speed `v`. The current density, the force density and the power density follow as integrals over
the speed.

In a linear response model the current is the sum of the response to the electric field and of the
current that a source drives at zero electric field. Two different currents reduce the effect of
the beam.

* Fast ions drag the electrons along. Without an electric field the friction between beam and
  electrons balances the friction between electrons and the ions at rest. For an effective charge
  `Z` of all ions the electrons carry the fraction `-Z_b / Z` of the beam current, and the driven
  current is `j_b (1 - Z_b / Z)`.
* When the driven current `I_d` is switched on, the inductance `L` of the plasma keeps the total
  current at first constant. An inductive electric field drives a return current, which decays with
  the time constant `L / R`, where `R` is the resistance.

The scattering of the fast ions into other directions is neglected.

## ii. Key results

- `Plasma.beamCurrentDensity_le` : A bound for the current density of the fast ions.
- `Plasma.beamForceDensity_eq`, `Plasma.beamPowerDensity_eq` : The transfer of momentum and energy.
- `Plasma.drivenCurrent_eq` : The current of the beam and of the electrons that it drags along.
- `Plasma.totalCurrent_eq` : The decay of the induced return current.

## iii. Table of contents

- A. The fast ions
- B. The current of the electrons that the beam drags along
- C. The induced return current

## iv. References

* N. J. Fisch, Theory of current drive in plasmas. [ref: fisch_1987]
* J. D. Gaffey, Energetic ion distribution resulting from neutral beam injection in tokamaks.
  [ref: gaffey_1976]
-/

@[expose] public section

namespace Plasma

open Set

/-!

## A. The fast ions

-/

/-- The number of fast ions per unit volume and speed, for a source of `S` particles per unit volume
and time that slow down from a higher speed. -/
noncomputable def beamSpeedDensity (S τ vc v : ℝ) : ℝ := S / -slowingDownRate τ vc v

/-- The current density of fast ions of the charge `q` that slow down from the speed `vb`
to `v₀`. -/
noncomputable def beamCurrentDensity (q S τ vc v₀ vb : ℝ) : ℝ :=
  ∫ v in v₀..vb, q * v * beamSpeedDensity S τ vc v

/-- The force density of fast ions of the mass `m` on the plasma. -/
noncomputable def beamForceDensity (m S τ vc v₀ vb : ℝ) : ℝ :=
  ∫ v in v₀..vb, m * -slowingDownRate τ vc v * beamSpeedDensity S τ vc v

/-- The heating power density of fast ions of the mass `m`. -/
noncomputable def beamPowerDensity (m S τ vc v₀ vb : ℝ) : ℝ :=
  ∫ v in v₀..vb, m * v * -slowingDownRate τ vc v * beamSpeedDensity S τ vc v

variable {τ vc v₀ vb : ℝ}

/-- The speed of the fast ions decreases. -/
lemma slowingDownRate_neg (hτ : 0 < τ) (hvc : 0 ≤ vc) {v : ℝ} (hv : 0 < v) :
    slowingDownRate τ vc v < 0 := by
  rw [slowingDownRate, neg_div, neg_lt_zero]
  positivity

/-- The current density is `q S τ ∫ v³ / (v³ + v_c³) dv`. -/
lemma beamCurrentDensity_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (q S : ℝ) :
    beamCurrentDensity q S τ vc v₀ vb =
      q * S * τ * ∫ v in v₀..vb, v ^ 3 / (v ^ 3 + vc ^ 3) := by
  rw [beamCurrentDensity, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hb] at hv
  have hv0 := h₀.trans_le hv.1
  have : 0 < v ^ 3 + vc ^ 3 := by positivity
  simp only [beamSpeedDensity, slowingDownRate]
  rw [neg_div, neg_neg]
  field_simp

/-- The current density of the fast ions is at most `q S τ (v_b - v₀)`, the value without drag by
the ions. -/
lemma beamCurrentDensity_le (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) {q S : ℝ}
    (hq : 0 ≤ q) (hS : 0 ≤ S) : beamCurrentDensity q S τ vc v₀ vb ≤ q * S * τ * (vb - v₀) := by
  have hpos (v : ℝ) (hv : v ∈ Icc v₀ vb) : 0 < v ^ 3 + vc ^ 3 := by
    have := h₀.trans_le hv.1
    positivity
  rw [beamCurrentDensity_eq hτ hvc h₀ hb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∫ _ in v₀..vb, (1 : ℝ) = vb - v₀ := by simp
  rw [← h1]
  refine intervalIntegral.integral_mono_on hb (ContinuousOn.intervalIntegrable ?_)
    intervalIntegrable_const fun v hv => (div_le_one (hpos v hv)).mpr ?_
  · rw [uIcc_of_le hb]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => (hpos v hv).ne'
  · linarith [pow_nonneg hvc 3]

/-- The fast ions transfer the momentum `m (v_b - v₀)` each to the plasma. -/
lemma beamForceDensity_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (m S : ℝ) :
    beamForceDensity m S τ vc v₀ vb = S * (m * (vb - v₀)) := by
  have h : ∫ _ in v₀..vb, m * S = S * (m * (vb - v₀)) := by
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [beamForceDensity, ← h]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hb] at hv
  have := (slowingDownRate_neg hτ hvc (h₀.trans_le hv.1)).ne
  simp only [beamSpeedDensity]
  field_simp

/-- The fast ions transfer the energy `m (v_b² - v₀²) / 2` each to the plasma. -/
lemma beamPowerDensity_eq (hτ : 0 < τ) (hvc : 0 ≤ vc) (h₀ : 0 < v₀) (hb : v₀ ≤ vb) (m S : ℝ) :
    beamPowerDensity m S τ vc v₀ vb = S * (m * vb ^ 2 / 2 - m * v₀ ^ 2 / 2) := by
  have h : ∫ v in v₀..vb, m * S * v = S * (m * vb ^ 2 / 2 - m * v₀ ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [beamPowerDensity, ← h]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hb] at hv
  have := (slowingDownRate_neg hτ hvc (h₀.trans_le hv.1)).ne
  simp only [beamSpeedDensity]
  field_simp

/-!

## B. The current of the electrons that the beam drags along

-/

/-- The current of the beam and of the electrons that it drags along is `j_b (1 - Z_b / Z)`. The
beam has the density `nb`, the charge number `Zb` and the velocity `Vb`. The friction of the
electrons with ions is proportional to the density and the square of the charge number of the ions,
so that the sum over all ions is `ne Z` with the effective charge `Z`. The electrons have the
velocity `Ve` at which the total friction is zero. -/
lemma drivenCurrent_eq {e nb Zb Vb ne Z Ve : ℝ} (hZ : Z ≠ 0)
    (hfriction : nb * Zb ^ 2 * (Vb - Ve) + (ne * Z - nb * Zb ^ 2) * (0 - Ve) = 0) :
    e * (Zb * nb * Vb - ne * Ve) = e * Zb * nb * Vb * (1 - Zb / Z) := by
  have h : ne * Ve = nb * Zb ^ 2 * Vb / Z := by
    rw [eq_div_iff hZ]
    linear_combination -hfriction
  rw [h]
  field_simp

/-!

## C. The induced return current

-/

/-- The total current `I` of a plasma with the inductance `L` and the resistance `R` after the
driven current `Id` has been switched on. The second term is the return current that the inductive
electric field drives. -/
lemma totalCurrent_eq {L R Id : ℝ} (hL : L ≠ 0) {I I' : ℝ → ℝ}
    (hI : ∀ t, HasDerivAt I (I' t) t) (h : ∀ t, L * I' t + R * (I t - Id) = 0) (t : ℝ) :
    I t = Id + (I 0 - Id) * Real.exp (-(R / L * t)) := by
  have hd (t : ℝ) : HasDerivAt (fun t => (I t - Id) * Real.exp (R / L * t)) 0 t := by
    refine (((hI t).sub_const Id).fun_mul
      (((hasDerivAt_id t).const_mul (R / L)).exp)).congr_deriv ?_
    have h1 : I' t = -(R / L * (I t - Id)) := by
      have := h t
      field_simp
      linarith
    simp only [id, h1]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

end Plasma
