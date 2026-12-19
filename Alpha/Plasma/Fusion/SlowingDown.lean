/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# The slowing down of fast ions

The speed and the heating of the plasma as a fast ion slows down.

## i. Overview

A fast ion from a fusion reaction or an injected beam is slowed down by the electrons and the
ions of the plasma. For speeds between the thermal speeds of the ions and the electrons the speed
satisfies `dv/dt = -(v³ + v_c³) / (τ v²)`. The term with `v³` is the drag by the electrons and
the term with the critical speed `v_c` is the drag by the ions. The energy of the ion goes
mostly to the electrons above the critical speed and mostly to the ions below it.

An isotropic source of `S₀` particles per unit volume and time at the speed `v_b` gives in the
steady state the distribution function `S₀ τ / (4 π (v³ + v_c³))` for speeds below `v_b`. It
carries the constant flux `S₀` of particles through each sphere in velocity space to a sink at
low speed. Diffusion in velocity is neglected.

## ii. Key results

- `Plasma.slowingDown_cube` : The solution of the equation for the speed.
- `Plasma.slowingDown_time` : The slowing-down time.
- `Plasma.slowingDownFlux_eq_iff` : The steady distribution function.
- `Plasma.energyToElectrons_add_energyToIons` : The division of the energy between electrons and
  ions.

## iii. Table of contents

- A. The speed of a fast ion
- B. The steady distribution function
- C. The division of the energy

## iv. References

* J. D. Gaffey, Energetic ion distribution resulting from neutral beam injection in tokamaks.
  [ref: gaffey_1976]
* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

open Set

/-!

## A. The speed of a fast ion

-/

/-- The rate `-(v³ + v_c³) / (τ v²)` at which the speed of a fast ion changes, with the critical
speed `v_c` and the slowing-down time `τ` on electrons. -/
noncomputable def slowingDownRate (τ vc v : ℝ) : ℝ := -(v ^ 3 + vc ^ 3) / (τ * v ^ 2)

variable {τ vc : ℝ}

/-- As long as the ion moves, `v³ + v_c³` decreases exponentially with the rate `3 / τ`. -/
lemma slowingDown_cube {v : ℝ → ℝ} {t : ℝ} (hτ : τ ≠ 0)
    (hv : ∀ s ∈ Icc 0 t, 0 < v s ∧ HasDerivAt v (slowingDownRate τ vc (v s)) s) (ht : 0 ≤ t) :
    v t ^ 3 + vc ^ 3 = (v 0 ^ 3 + vc ^ 3) * Real.exp (-(3 * t / τ)) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun s => (v s ^ 3 + vc ^ 3) * Real.exp (3 * s / τ)) 0 s := by
    have h1 : HasDerivAt (fun s : ℝ => 3 * s / τ) (3 / τ) s := by
      simpa using ((hasDerivAt_id s).const_mul 3).div_const τ
    refine ((((hv s hs).2.fun_pow 3).add_const (vc ^ 3)).fun_mul h1.exp).congr_deriv ?_
    have := (hv s hs).1.ne'
    rw [slowingDownRate]
    push_cast
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun s => (v s ^ 3 + vc ^ 3) * Real.exp (3 * s / τ))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The time in which an ion slows down to the speed `v t` is
`(τ / 3) log ((v₀³ + v_c³) / (v³ + v_c³))`. -/
lemma slowingDown_time {v : ℝ → ℝ} {t : ℝ} (hτ : τ ≠ 0) (hvc : 0 ≤ vc)
    (hv : ∀ s ∈ Icc 0 t, 0 < v s ∧ HasDerivAt v (slowingDownRate τ vc (v s)) s) (ht : 0 ≤ t) :
    t = τ / 3 * Real.log ((v 0 ^ 3 + vc ^ 3) / (v t ^ 3 + vc ^ 3)) := by
  have h0 : 0 < v 0 ^ 3 + vc ^ 3 :=
    add_pos_of_pos_of_nonneg (pow_pos (hv 0 ⟨le_rfl, ht⟩).1 3) (pow_nonneg hvc 3)
  have h : (v 0 ^ 3 + vc ^ 3) / (v t ^ 3 + vc ^ 3) = Real.exp (3 * t / τ) := by
    rw [slowingDown_cube hτ hv ht, div_mul_cancel_left₀ h0.ne', ← Real.exp_neg, neg_neg]
  rw [h, Real.log_exp]
  field_simp

/-!

## B. The steady distribution function

-/

/-- The number of particles per unit volume and time that pass the speed `v` while they slow down,
for an isotropic distribution function with the value `f` at that speed. -/
noncomputable def slowingDownFlux (τ vc f v : ℝ) : ℝ :=
  -(4 * Real.pi * v ^ 2 * f * slowingDownRate τ vc v)

/-- The flux of particles towards low speed equals the strength `S₀` of the source if and only if
the distribution function is `S₀ τ / (4 π (v³ + v_c³))`. -/
lemma slowingDownFlux_eq_iff (hτ : 0 < τ) (hvc : 0 ≤ vc) {v : ℝ} (hv : 0 < v) (S₀ f : ℝ) :
    slowingDownFlux τ vc f v = S₀ ↔ f = S₀ * τ / (4 * Real.pi * (v ^ 3 + vc ^ 3)) := by
  have hπ := Real.pi_ne_zero
  have h : v ^ 3 + vc ^ 3 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hv 3) (pow_nonneg hvc 3)).ne'
  rw [slowingDownFlux, slowingDownRate, eq_div_iff (by positivity)]
  have h1 : -(4 * Real.pi * v ^ 2 * f * (-(v ^ 3 + vc ^ 3) / (τ * v ^ 2))) =
      f * (4 * Real.pi * (v ^ 3 + vc ^ 3)) / τ := by
    field_simp
  rw [h1, div_eq_iff hτ.ne']

/-- A distribution function that is steady between a sink at `v₀` and a source of strength `S₀` at
`v_b` has the form `S₀ τ / (4 π (v³ + v_c³))` there. The flux is constant between the sink and
the source and vanishes above the source, so that it jumps by `S₀` at `v_b`. -/
lemma slowingDown_distribution (hτ : 0 < τ) (hvc : 0 ≤ vc) {v₀ vb S₀ : ℝ} (h₀ : 0 < v₀)
    {f : ℝ → ℝ} (hsteady : ∀ v ∈ Ioo v₀ vb,
      HasDerivAt (fun v => slowingDownFlux τ vc (f v) v) 0 v)
    (hsource : Filter.Tendsto (fun v => slowingDownFlux τ vc (f v) v) (nhdsWithin vb (Iio vb))
      (nhds S₀)) {v : ℝ} (hv : v ∈ Ioo v₀ vb) :
    f v = S₀ * τ / (4 * Real.pi * (v ^ 3 + vc ^ 3)) := by
  rw [← slowingDownFlux_eq_iff hτ hvc (h₀.trans hv.1)]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hsource
  filter_upwards [Ioo_mem_nhdsLT hv.2] with w hw
  refine (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hsteady u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hsteady u hu).deriv) hv ⟨hv.1.trans hw.1, hw.2⟩)

/-!

## C. The division of the energy

-/

/-- The energy that an ion of mass `m` gives to the electrons while it slows down from the speed
`v_b` to `v₀`. -/
noncomputable def energyToElectrons (m vc v₀ vb : ℝ) : ℝ :=
  ∫ v in v₀..vb, m * v * (v ^ 3 / (v ^ 3 + vc ^ 3))

/-- The energy that an ion of mass `m` gives to the ions of the plasma while it slows down from the
speed `v_b` to `v₀`. -/
noncomputable def energyToIons (m vc v₀ vb : ℝ) : ℝ :=
  ∫ v in v₀..vb, m * v * (vc ^ 3 / (v ^ 3 + vc ^ 3))

/-- The energies given to the electrons and the ions and the residual energy at the speed `v₀` add
up to the initial energy. -/
lemma energyToElectrons_add_energyToIons (hvc : 0 ≤ vc) {v₀ vb : ℝ} (h₀ : 0 < v₀) (hb : v₀ ≤ vb)
    (m : ℝ) :
    energyToElectrons m vc v₀ vb + energyToIons m vc v₀ vb + m * v₀ ^ 2 / 2 = m * vb ^ 2 / 2 := by
  have hne : ∀ v ∈ uIcc v₀ vb, v ^ 3 + vc ^ 3 ≠ 0 := fun v hv => by
    rw [uIcc_of_le hb] at hv
    exact (add_pos_of_pos_of_nonneg (pow_pos (h₀.trans_le hv.1) 3) (pow_nonneg hvc 3)).ne'
  have hc1 : ContinuousOn (fun v : ℝ => m * v * (v ^ 3 / (v ^ 3 + vc ^ 3))) (uIcc v₀ vb) :=
    (by fun_prop : ContinuousOn (fun v : ℝ => m * v) _).mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne)
  have hc2 : ContinuousOn (fun v : ℝ => m * v * (vc ^ 3 / (v ^ 3 + vc ^ 3))) (uIcc v₀ vb) :=
    (by fun_prop : ContinuousOn (fun v : ℝ => m * v) _).mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne)
  have h : energyToElectrons m vc v₀ vb + energyToIons m vc v₀ vb = ∫ v in v₀..vb, m * v := by
    rw [energyToElectrons, energyToIons,
      ← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun v hv => ?_
    have := hne v hv
    field_simp
  rw [h, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Above the critical speed the electrons receive more power than the ions, and below it they
receive less. -/
lemma drag_electrons_lt_drag_ions_iff (hvc : 0 ≤ vc) {v : ℝ} (hv : 0 < v) :
    v ^ 3 / (v ^ 3 + vc ^ 3) < vc ^ 3 / (v ^ 3 + vc ^ 3) ↔ v < vc := by
  have h : 0 < v ^ 3 + vc ^ 3 := add_pos_of_pos_of_nonneg (pow_pos hv 3) (pow_nonneg hvc 3)
  rw [div_lt_div_iff_of_pos_right h]
  exact pow_lt_pow_iff_left₀ hv.le hvc three_ne_zero

end Plasma
