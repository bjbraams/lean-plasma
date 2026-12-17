/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Physlib.Thermodynamics.Temperature.Basic
/-!

# The Lawson criterion

The density and the confinement time that fusion needs to sustain the plasma temperature.

## i. Overview

A uniform plasma consists of equal parts of deuterium and tritium with total ion density `n`, equal
electron density `n` and a common temperature `T`. Its thermal energy density is `3 n k_B T`. Fusion
reactions occur at the rate `n² ⟨σv⟩ / 4` per unit volume. Each releases the energy `E_f`, of which
the part `E_h` stays in the plasma as heat. The plasma loses energy by transport at the rate
`3 n k_B T / τ`, where `τ` is the energy confinement time for transport alone, and by radiation at
the rate `n² L`.

A gain of at least `Q₀` requires that the external heating power is at most the fusion power divided
by `Q₀`. With such a heating power the losses can be covered, which means that the heating meets or
exceeds them, if and only if `D` is positive and `n τ ≥ 3 k_B T / D`, with
`D = ⟨σv⟩ (E_h + E_f / Q₀) / 4 - L`. Ignition is the case without external heating.

In steady state the heating equals the losses. This requires in addition that the deposited fusion
power does not exceed the losses, since external heating cannot remove energy. Otherwise the plasma
heats up, and the steady state is at a different temperature.

Physically `0 ≤ E_h ≤ E_f`. The results hold without this condition, and the model does not contain
it.

The reactivity and the radiation coefficient enter as values at the temperature considered.

## ii. Key results

- `Plasma.FusionPlasma` : The parameters of the model.
- `Plasma.FusionPlasma.exists_heating_iff` : The Lawson criterion for a gain of at least `Q₀`.
- `Plasma.FusionPlasma.exists_steady_heating_iff` : The criterion for a steady state.
- `Plasma.FusionPlasma.ignition_iff` : The criterion for ignition.
- `Plasma.FusionPlasma.ignition_triple_product_iff` : The criterion for ignition as a condition on
  the triple product `n (k_B T) τ`.
- `Plasma.FusionPlasma.lawson_totalConfinementTime_iff` : The criterion in terms of the confinement
  time that includes radiation losses.

## iii. Table of contents

- A. The power densities
- B. The Lawson criterion
- C. Ignition
- D. The confinement time with radiation

## iv. References

* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain as measured against
  the Lawson criterion, equation (16). [ref: wurzel_hsu_2022]
-/

@[expose] public section

namespace Plasma

/-!

## A. The power densities

-/

/-- The parameters of a uniform plasma of equal parts of deuterium and tritium. -/
structure FusionPlasma where
  /-- The number density of the electrons, equal to that of all ions. -/
  density : ℝ
  /-- The temperature of electrons and ions. -/
  temperature : Temperature
  /-- The energy confinement time for losses by transport. -/
  confinementTime : ℝ
  /-- The reactivity `⟨σv⟩` at the given temperature. -/
  reactivity : ℝ
  /-- The energy released by one reaction. -/
  reactionEnergy : ℝ
  /-- The energy of one reaction that is deposited in the plasma. It is a part of
  `reactionEnergy`. -/
  depositedEnergy : ℝ
  /-- The radiated power density divided by the squared density, at the given temperature. -/
  radiationCoefficient : ℝ
  /-- The density is positive. -/
  density_pos : 0 < density
  /-- The temperature is positive. -/
  temperature_pos : 0 < (temperature : ℝ)
  /-- The confinement time is positive. -/
  confinementTime_pos : 0 < confinementTime
  /-- The reactivity is not negative. -/
  reactivity_nonneg : 0 ≤ reactivity
  /-- The energy released per reaction is not negative. -/
  reactionEnergy_nonneg : 0 ≤ reactionEnergy
  /-- The coefficient of the radiation loss is not negative. -/
  radiationCoefficient_nonneg : 0 ≤ radiationCoefficient

namespace FusionPlasma

variable (F : FusionPlasma) (kB : BoltzmannConstant)

/-- The thermal energy `k_B T`. -/
noncomputable def thermalEnergy : ℝ := kB * F.temperature

/-- The thermal energy is positive. -/
lemma thermalEnergy_pos : 0 < F.thermalEnergy kB := mul_pos kB.val_pos F.temperature_pos

/-- The fusion power density `n² ⟨σv⟩ E_f / 4`. -/
noncomputable def fusionPower : ℝ := F.density ^ 2 / 4 * F.reactivity * F.reactionEnergy

/-- The density of fusion power deposited in the plasma, `n² ⟨σv⟩ E_h / 4`. -/
noncomputable def depositedPower : ℝ := F.density ^ 2 / 4 * F.reactivity * F.depositedEnergy

/-- The power density `3 n k_B T / τ` lost by transport. -/
noncomputable def transportLoss : ℝ :=
  3 * F.density * F.thermalEnergy kB / F.confinementTime

/-- The power density `n² L` lost by radiation. -/
noncomputable def radiationLoss : ℝ := F.density ^ 2 * F.radiationCoefficient

/-- The net heating coefficient `⟨σv⟩ (E_h + g E_f) / 4 - L` if the external heating power is the
fraction `g` of the fusion power. -/
noncomputable def netHeating (g : ℝ) : ℝ :=
  F.reactivity / 4 * (F.depositedEnergy + g * F.reactionEnergy) - F.radiationCoefficient

/-!

## B. The Lawson criterion

-/

/-- The deposited fusion power and external heating at the fraction `g` of the fusion power meet
or exceed the losses exactly when the net heating coefficient is positive and the product of density
and confinement time is large enough. -/
lemma losses_le_iff (g : ℝ) :
    F.transportLoss kB + F.radiationLoss ≤ F.depositedPower + g * F.fusionPower ↔
      0 < F.netHeating g ∧
        3 * F.thermalEnergy kB / F.netHeating g ≤ F.density * F.confinementTime := by
  have hn := F.density_pos
  have hτ := F.confinementTime_pos
  have hT := F.thermalEnergy_pos kB
  have hpower : F.depositedPower + g * F.fusionPower - F.radiationLoss =
      F.density ^ 2 * F.netHeating g := by
    rw [depositedPower, fusionPower, radiationLoss, netHeating]
    ring
  have hiff : F.transportLoss kB + F.radiationLoss ≤ F.depositedPower + g * F.fusionPower ↔
      3 * F.thermalEnergy kB ≤ F.density * F.confinementTime * F.netHeating g := by
    rw [← le_sub_iff_add_le, hpower, transportLoss, div_le_iff₀ hτ]
    constructor <;> intro h
    · refine le_of_mul_le_mul_left ?_ hn
      linarith
    · have := mul_le_mul_of_nonneg_left h hn.le
      linarith
  rw [hiff]
  constructor
  · intro h
    have hD : 0 < F.netHeating g := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hn hτ).le (not_lt.mp hneg)
      linarith
    exact ⟨hD, (div_le_iff₀ hD).mpr h⟩
  · rintro ⟨hD, h⟩
    exact (div_le_iff₀ hD).mp h

/-- **The Lawson criterion.** The losses can be covered by the deposited fusion power together with
an external heating power of at most the fusion power divided by `Q₀` exactly when the net heating
coefficient `D` is positive and `n τ ≥ 3 k_B T / D`. -/
theorem exists_heating_iff {Q₀ : ℝ} (hQ : 0 < Q₀) :
    (∃ Pext, 0 ≤ Pext ∧ Pext ≤ F.fusionPower / Q₀ ∧
      F.transportLoss kB + F.radiationLoss ≤ F.depositedPower + Pext) ↔
      0 < F.netHeating (1 / Q₀) ∧
        3 * F.thermalEnergy kB / F.netHeating (1 / Q₀) ≤ F.density * F.confinementTime := by
  have hP : 0 ≤ F.fusionPower :=
    mul_nonneg (mul_nonneg (by positivity) F.reactivity_nonneg) F.reactionEnergy_nonneg
  rw [← losses_le_iff, one_div_mul_eq_div]
  constructor
  · rintro ⟨Pext, -, hle, hbal⟩
    linarith
  · intro h
    exact ⟨F.fusionPower / Q₀, div_nonneg hP hQ.le, le_rfl, h⟩

/-- The plasma can be in a steady state, with an external heating power of at most the fusion power
divided by `Q₀`, exactly when the Lawson criterion is satisfied and the deposited fusion power does
not exceed the losses. -/
lemma exists_steady_heating_iff {Q₀ : ℝ} (hQ : 0 < Q₀) :
    (∃ Pext, 0 ≤ Pext ∧ Pext ≤ F.fusionPower / Q₀ ∧
      F.transportLoss kB + F.radiationLoss = F.depositedPower + Pext) ↔
      F.depositedPower ≤ F.transportLoss kB + F.radiationLoss ∧
        0 < F.netHeating (1 / Q₀) ∧
          3 * F.thermalEnergy kB / F.netHeating (1 / Q₀) ≤ F.density * F.confinementTime := by
  rw [← F.exists_heating_iff kB hQ]
  constructor
  · rintro ⟨Pext, h0, hle, hbal⟩
    exact ⟨by linarith, Pext, h0, hle, hbal.le⟩
  · rintro ⟨hdep, Pext, -, hle, hbal⟩
    exact ⟨F.transportLoss kB + F.radiationLoss - F.depositedPower, by linarith, by linarith,
      by ring⟩

/-!

## C. Ignition

-/

/-- The deposited fusion power alone meets or exceeds the losses exactly when `⟨σv⟩ E_h / 4` exceeds
the radiation coefficient and `n τ` is at least `3 k_B T` divided by the difference. -/
lemma ignition_iff :
    F.transportLoss kB + F.radiationLoss ≤ F.depositedPower ↔
      0 < F.netHeating 0 ∧
        3 * F.thermalEnergy kB / F.netHeating 0 ≤ F.density * F.confinementTime := by
  rw [← losses_le_iff, zero_mul, add_zero]

/-- The condition for ignition in terms of the triple product of density, thermal energy `k_B T` and
confinement time. -/
lemma ignition_triple_product_iff :
    F.transportLoss kB + F.radiationLoss ≤ F.depositedPower ↔
      0 < F.netHeating 0 ∧ 3 * F.thermalEnergy kB ^ 2 / F.netHeating 0 ≤
        F.density * F.thermalEnergy kB * F.confinementTime := by
  have hT := F.thermalEnergy_pos kB
  have h1 : 3 * F.thermalEnergy kB ^ 2 / F.netHeating 0 =
      F.thermalEnergy kB * (3 * F.thermalEnergy kB / F.netHeating 0) := by ring
  have h2 : F.density * F.thermalEnergy kB * F.confinementTime =
      F.thermalEnergy kB * (F.density * F.confinementTime) := by ring
  rw [ignition_iff, h1, h2, mul_le_mul_iff_right₀ hT]

/-!

## D. The confinement time with radiation

-/

/-- The confinement time formed with the total loss of energy by transport and radiation. -/
noncomputable def totalConfinementTime : ℝ :=
  3 * F.density * F.thermalEnergy kB / (F.transportLoss kB + F.radiationLoss)

/-- In terms of the confinement time that includes radiation losses, the criterion does not contain
the radiation coefficient. Radiation must not be counted again. -/
lemma lawson_totalConfinementTime_iff {g : ℝ}
    (hg : 0 < F.reactivity / 4 * (F.depositedEnergy + g * F.reactionEnergy)) :
    F.transportLoss kB + F.radiationLoss ≤ F.depositedPower + g * F.fusionPower ↔
      3 * F.thermalEnergy kB / (F.reactivity / 4 * (F.depositedEnergy + g * F.reactionEnergy)) ≤
        F.density * F.totalConfinementTime kB := by
  have hn := F.density_pos
  have hT := F.thermalEnergy_pos kB
  have hloss : 0 < F.transportLoss kB + F.radiationLoss :=
    add_pos_of_pos_of_nonneg
      (div_pos (mul_pos (mul_pos three_pos hn) hT) F.confinementTime_pos)
      (mul_nonneg (sq_nonneg _) F.radiationCoefficient_nonneg)
  have hpower : F.depositedPower + g * F.fusionPower =
      F.density ^ 2 * (F.reactivity / 4 * (F.depositedEnergy + g * F.reactionEnergy)) := by
    rw [depositedPower, fusionPower]
    ring
  have hnτ : F.density * F.totalConfinementTime kB =
      3 * F.thermalEnergy kB * F.density ^ 2 / (F.transportLoss kB + F.radiationLoss) := by
    rw [totalConfinementTime]
    ring
  rw [hpower, hnτ, div_le_div_iff₀ hg hloss, mul_assoc (3 * F.thermalEnergy kB),
    mul_le_mul_iff_right₀ (mul_pos three_pos hT)]

end FusionPlasma

end Plasma
