/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Exhaust.FluxTube
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The two-point model of the scrape-off layer

The relation between the plasma upstream and at the target of a divertor.

## i. Overview

A field line outside the separatrix connects an upstream position to a target plate. Heat flows
along it by electron conduction with the flux `q = -κ₀ T^(5/2) dT/dl`. Conduction relates the
temperatures `T_u` and `T_t` upstream and at the target. Two more relations are needed to find
the temperature and density at the target.

* The momentum balance without losses. The plasma reaches the target with the sound speed, so that
  its total pressure there is twice the thermal pressure, and `n_u T_u = 2 n_t T_t`.
* The sheath. It transmits the heat flux `γ n_t T_t c`, with the sound speed `c = √(2 T_t / m)` and
  the transmission factor `γ`, which is a given number.

The temperatures are in units of energy and those of the electrons and the ions are equal. The
result for the target temperature is `T_t = 2 m q² / (γ n_u T_u)²`.

If the cross section `A` of the flux tube changes along the field and a part of the power is
radiated, the total power `Q(l)` decreases by the radiation and the conduction relation holds with
the integral of `Q / A`. The power that crosses the separatrix, the power that arrives at the target
and the load on its inclined surface are different quantities.

## ii. Key results

- `Plasma.IsTwoPointModel` : The relations between the two ends of the field line.
- `Plasma.IsTwoPointModel.target_temperature` : The temperature at the target.
- `Plasma.IsTwoPointModel.target_density` : The density at the target.
- `Plasma.conduction_total_power` : Conduction with variable area and radiation.
- `Plasma.FluxTube.surfaceLoad_target` : The load on the surface of the target.

## iii. Table of contents

- A. The momentum balance and the sheath
- B. Variable area and radiation
- C. The load on the target

## iv. References

* P. C. Stangeby, The Plasma Boundary of Magnetic Fusion Devices. [ref: stangeby_2000]
-/

@[expose] public section

namespace Plasma

open Set

/-!

## A. The momentum balance and the sheath

-/

/-- The speed of sound `√(2 T / m)` of a plasma with equal temperatures `T` of the electrons and of
the ions with the mass `m`. -/
noncomputable def isothermalSoundSpeed (m T : ℝ) : ℝ := √(2 * T / m)

/-- The relations between the densities and temperatures upstream and at the target of a field line
of length `L` that carries the constant heat flux `q` to the sheath. -/
structure IsTwoPointModel (m κ₀ γ L q nu Tu nt Tt : ℝ) : Prop where
  /-- Conduction along the field line. -/
  conduction : Tu ^ (7 / 2 : ℝ) - Tt ^ (7 / 2 : ℝ) = 7 * q * L / (2 * κ₀)
  /-- The balance of momentum for a flow that reaches the target with the sound speed. -/
  momentum : nu * Tu = nt * Tt + m * nt * isothermalSoundSpeed m Tt ^ 2 / 2
  /-- The heat flux that the sheath transmits. -/
  sheath : q = γ * nt * Tt * isothermalSoundSpeed m Tt

namespace IsTwoPointModel

variable {m κ₀ γ L q nu Tu nt Tt : ℝ}

/-- The thermal pressure at the target is half the pressure upstream. -/
lemma pressure_eq (h : IsTwoPointModel m κ₀ γ L q nu Tu nt Tt) (hm : 0 < m) (hTt : 0 ≤ Tt) :
    nu * Tu = 2 * (nt * Tt) := by
  rw [h.momentum, isothermalSoundSpeed, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The temperature at the target is proportional to the square of the heat flux and inversely
proportional to the square of the upstream pressure. -/
lemma target_temperature (h : IsTwoPointModel m κ₀ γ L q nu Tu nt Tt) (hm : 0 < m)
    (hTt : 0 < Tt) (hγ : γ ≠ 0) (hu : nu * Tu ≠ 0) :
    Tt = 2 * m * q ^ 2 / (γ * (nu * Tu)) ^ 2 := by
  have h1 := h.pressure_eq hm hTt.le
  have h2 : isothermalSoundSpeed m Tt ^ 2 = 2 * Tt / m := Real.sq_sqrt (by positivity)
  have h3 : q ^ 2 = γ ^ 2 * (nt * Tt) ^ 2 * (2 * Tt / m) := by
    rw [h.sheath, ← h2]
    ring
  have h4 : (nu * Tu) ^ 2 = 4 * (nt * Tt) ^ 2 := by
    rw [h1]
    ring
  rw [eq_div_iff (by positivity), h3, mul_pow, h4]
  field_simp
  ring

/-- The density at the target is proportional to the third power of the upstream pressure. -/
lemma target_density (h : IsTwoPointModel m κ₀ γ L q nu Tu nt Tt) (hm : 0 < m)
    (hTt : 0 < Tt) (hγ : γ ≠ 0) (hu : nu * Tu ≠ 0) (hq : q ≠ 0) :
    nt = γ ^ 2 * (nu * Tu) ^ 3 / (4 * m * q ^ 2) := by
  have h1 := h.pressure_eq hm hTt.le
  have h2 := h.target_temperature hm hTt hγ hu
  have h3 : nt = nu * Tu / (2 * Tt) := by
    rw [h1]
    field_simp
  rw [h3]
  conv_lhs => rw [h2]
  field_simp
  ring

/-- The upstream temperature is at least the value for a cold target, which does not depend on the
density. -/
lemma upstream_temperature_ge (h : IsTwoPointModel m κ₀ γ L q nu Tu nt Tt) (hκ : 0 < κ₀)
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hTu : 0 ≤ Tu) (hTt : 0 ≤ Tt) :
    (7 * q * L / (2 * κ₀)) ^ (2 / 7 : ℝ) ≤ Tu := by
  have h1 : 7 * q * L / (2 * κ₀) ≤ Tu ^ (7 / 2 : ℝ) := by
    rw [← h.conduction]
    linarith [Real.rpow_nonneg hTt (7 / 2 : ℝ)]
  calc (7 * q * L / (2 * κ₀)) ^ (2 / 7 : ℝ) ≤ (Tu ^ (7 / 2 : ℝ)) ^ (2 / 7 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = Tu := by
        rw [← Real.rpow_mul hTu]
        norm_num

end IsTwoPointModel

/-!

## B. Variable area and radiation

-/

/-- The power through a flux tube at the length `l` is the power that enters at `l = 0` less the
power that is radiated in between, for the radiated power density `P` and the cross section `A`. -/
noncomputable def transmittedPower (Q₀ : ℝ) (A P : ℝ → ℝ) (l : ℝ) : ℝ :=
  Q₀ - ∫ s in (0 : ℝ)..l, A s * P s

/-- The derivative of the transmitted power is the loss by radiation. -/
lemma hasDerivAt_transmittedPower (Q₀ : ℝ) {A P : ℝ → ℝ} (hA : Continuous A) (hP : Continuous P)
    (l : ℝ) : HasDerivAt (transmittedPower Q₀ A P) (-(A l * P l)) l :=
  (intervalIntegral.integral_hasDerivAt_right ((hA.mul hP).intervalIntegrable _ _)
    ((hA.mul hP).stronglyMeasurableAtFilter _ _) (hA.mul hP).continuousAt).const_sub Q₀

/-- The power through a flux tube is the power that enters if its divergence is the radiated
power. -/
lemma eq_transmittedPower {Q A P : ℝ → ℝ} (hA : Continuous A) (hP : Continuous P)
    (h : ∀ l, HasDerivAt Q (-(A l * P l)) l) (l : ℝ) : Q l = transmittedPower (Q 0) A P l := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := l) (fun s _ => h s)
    ((hA.mul hP).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h1
  rw [transmittedPower]
  linarith

/-- The relation between the temperatures at the two ends of a flux tube of length `L` with the
cross section `A` that carries the total power `Q` by conduction. -/
lemma conduction_total_power {T T' Q A : ℝ → ℝ} {κ₀ L : ℝ} (hκ : 0 < κ₀) (hL : 0 ≤ L)
    (hpos : ∀ l ∈ Icc 0 L, 0 < T l) (hT : ∀ l ∈ Icc 0 L, HasDerivAt T (T' l) l)
    (hA : ∀ l ∈ Icc 0 L, 0 < A l) (hAc : ContinuousOn A (Icc 0 L))
    (hQc : ContinuousOn Q (Icc 0 L))
    (hq : ∀ l ∈ Icc 0 L, Q l = A l * (-κ₀ * T l ^ (5 / 2 : ℝ) * T' l)) :
    T 0 ^ (7 / 2 : ℝ) - T L ^ (7 / 2 : ℝ) = 7 / (2 * κ₀) * ∫ l in (0 : ℝ)..L, Q l / A l := by
  have hderiv (l : ℝ) (hl : l ∈ uIcc 0 L) :
      HasDerivAt (fun l => -(2 * κ₀ / 7) * T l ^ (7 / 2 : ℝ)) (Q l / A l) l := by
    rw [uIcc_of_le hL] at hl
    refine (((hT l hl).rpow_const (p := 7 / 2) (Or.inl (hpos l hl).ne')).const_mul
      (-(2 * κ₀ / 7))).congr_deriv ?_
    have hexp : (7 / 2 : ℝ) - 1 = 5 / 2 := by norm_num
    have := (hA l hl).ne'
    rw [hexp, hq l hl]
    field_simp
  have hint : IntervalIntegrable (fun l => Q l / A l) MeasureTheory.volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hL]
    exact hQc.div hAc fun l hl => (hA l hl).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp
  ring

/-!

## C. The load on the target

-/

/-- The part of the power across the separatrix that flux tubes carry to the target after the
fraction `f` has been radiated, for the fraction `s` of the power that flows to this target. -/
def targetPower (Psep s f : ℝ) : ℝ := (1 - f) * (s * Psep)

/-- The load on the target surface in terms of the power that enters the flux tube upstream. It
decreases with the radiated power, the expansion of the flux tube and the inclination of the
surface. -/
lemma FluxTube.surfaceLoad_target (F : FluxTube) {Q₀ : ℝ} {P : ℝ → ℝ} (L α : ℝ) :
    FluxTube.surfaceLoad (transmittedPower Q₀ F.area P L / F.area L) α =
      (Q₀ - ∫ s in (0 : ℝ)..L, F.area s * P s) / F.area 0 * (F.field L / F.field 0) *
        Real.sin α := by
  have h1 := F.area_div_area 0 L
  have h2 := (F.area_pos 0).ne'
  have h3 := (F.area_pos L).ne'
  have h4 := (F.field_pos 0).ne'
  have h5 := (F.field_pos L).ne'
  have h6 : F.field L / F.field 0 = F.area 0 / F.area L := by
    rw [div_eq_div_iff h2 h5] at h1
    rw [div_eq_div_iff h4 h3]
    linear_combination h1
  rw [FluxTube.surfaceLoad, transmittedPower, h6]
  field_simp

end Plasma
