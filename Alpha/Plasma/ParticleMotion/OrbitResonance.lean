/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!

# Resonance of fast particles with a wave in a torus

The resonance condition for a periodic orbit and a wave.

## i. Overview

In an axisymmetric torus the motion of a guiding center in the poloidal plane is periodic with a
period `τ`. This is the bounce period for a trapped particle and the transit period for a passing
particle. In one period the toroidal angle increases by `ω_φ τ`, where `ω_φ` is the precession
frequency of a trapped particle and the mean toroidal rotation frequency of a passing particle.

A wave has the frequency `ω` and the toroidal mode number `n`. Along the orbit the particle sees the
amplitude `g(t) exp (i (n φ(t) - ω t))`, where `g` has the period `τ` because it depends only on the
position in the poloidal plane and on the velocity. The effect of successive periods adds up if

`ω = n ω_φ + l ω_b`, `ω_b = 2 π / τ`,

for an integer `l`. The harmonics of the bounce or transit frequency and the precession give the
resonances. The sum grows with the number of periods if the integral over one period is not zero.
Without resonance the sum over many periods is bounded.

For a wave with a fixed frequency and mode number the energy `E` and the canonical toroidal momentum
`P` change together, `n dE = ω dP`, and `n E - ω P` is constant along the motion.

The resonance alone does not determine whether the wave gains or loses energy. This depends on the
gradients of the distribution function in `E` and `P`.

## ii. Key results

- `Plasma.IsOrbitResonance` : The resonance condition.
- `Plasma.orbitPhaseFactor_eq_one_iff` : The condition for successive periods to add up.
- `Plasma.integral_orbit_of_resonance`, `Plasma.norm_integral_orbit_le` : The sum over many periods.
- `Plasma.hasDerivAt_energy_of_phase` : The exchange of energy and momentum with the wave.
- `Plasma.waveInvariant_eq` : The invariant `n E - ω P`.
- `Plasma.exists_resonantPower_sign` : The resonance does not determine the sign of the energy
  transfer.

## iii. Table of contents

- A. The resonance condition
- B. The sum over many periods
- C. The energy transfer
- D. The sign of the energy transfer

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
* M. Kikuchi, K. Lackner and M. Q. Tran (eds.), Fusion Physics. [ref: kikuchi_etal_2012]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Complex

variable {τ ωφ ω : ℝ} {n : ℤ} {φ : ℝ → ℝ} {g : ℝ → ℂ}

/-!

## A. The resonance condition

-/

/-- The resonance condition `ω = n ω_φ + l (2 π / τ)` for some integer `l`. Here `τ` is the bounce
or transit period, `ωφ` the mean toroidal frequency, `n` the toroidal mode number and `ω` the wave
frequency. -/
def IsOrbitResonance (τ ωφ : ℝ) (n : ℤ) (ω : ℝ) : Prop :=
  ∃ l : ℤ, ω = n * ωφ + l * (2 * Real.pi / τ)

/-- The factor by which the phase of the wave at the particle changes in one period. -/
noncomputable def orbitPhaseFactor (τ ωφ : ℝ) (n : ℤ) (ω : ℝ) : ℂ :=
  exp (((n * ωφ - ω) * τ : ℝ) * I)

/-- The phase factor is one exactly at resonance. -/
lemma orbitPhaseFactor_eq_one_iff (hτ : τ ≠ 0) :
    orbitPhaseFactor τ ωφ n ω = 1 ↔ IsOrbitResonance τ ωφ n ω := by
  have hπ := Real.pi_ne_zero
  rw [orbitPhaseFactor, exp_eq_one_iff, IsOrbitResonance]
  have key (m : ℤ) : ((((n : ℝ) * ωφ - ω) * τ : ℝ) : ℂ) * I = m * (2 * Real.pi * I) ↔
      ((n : ℝ) * ωφ - ω) * τ = m * (2 * Real.pi) := by
    rw [show (m : ℂ) * (2 * Real.pi * I) = ((m * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; ring,
      mul_left_inj' I_ne_zero, ofReal_inj]
  simp only [key]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    push_cast
    field_simp
    linarith
  · rintro ⟨l, hl⟩
    refine ⟨-l, ?_⟩
    rw [hl]
    push_cast
    field_simp
    ring

/-- The amplitude of the wave that the particle sees at time `t`. -/
noncomputable def orbitAmplitude (g : ℝ → ℂ) (φ : ℝ → ℝ) (n : ℤ) (ω t : ℝ) : ℂ :=
  g t * exp ((n * φ t - ω * t : ℝ) * I)

/-- After one period the amplitude is multiplied by the phase factor. -/
lemma orbitAmplitude_add_period (hg : Function.Periodic g τ)
    (hφ : ∀ t, φ (t + τ) = φ t + ωφ * τ) (t : ℝ) :
    orbitAmplitude g φ n ω (t + τ) =
      orbitPhaseFactor τ ωφ n ω * orbitAmplitude g φ n ω t := by
  rw [orbitAmplitude, orbitAmplitude, orbitPhaseFactor, hg t, hφ, mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

/-!

## B. The sum over many periods

-/

/-- The time integral over `N` periods is a geometric sum times the integral over one period. -/
lemma integral_orbit_eq_geom_sum (hg : Function.Periodic g τ) (hgc : Continuous g)
    (hφ : ∀ t, φ (t + τ) = φ t + ωφ * τ) (hφc : Continuous φ) (N : ℕ) :
    ∫ t in (0 : ℝ)..N * τ, orbitAmplitude g φ n ω t =
      (∑ j ∈ Finset.range N, orbitPhaseFactor τ ωφ n ω ^ j) *
        ∫ t in (0 : ℝ)..τ, orbitAmplitude g φ n ω t := by
  have hcont : Continuous (orbitAmplitude g φ n ω) := by
    unfold orbitAmplitude
    fun_prop
  have hpow (j : ℕ) (t : ℝ) : orbitAmplitude g φ n ω (t + j * τ) =
      orbitPhaseFactor τ ωφ n ω ^ j * orbitAmplitude g φ n ω t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : t + ((j + 1 : ℕ) : ℝ) * τ = (t + j * τ) + τ := by push_cast; ring
      rw [h1, orbitAmplitude_add_period hg hφ, ih, pow_succ']
      ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := N * τ)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), ih, Finset.sum_range_succ,
      add_mul]
    congr 1
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := τ)
      (orbitAmplitude g φ n ω) ((N : ℝ) * τ)
    rw [zero_add] at h1
    have h2 : ((N + 1 : ℕ) : ℝ) * τ = τ + N * τ := by push_cast; ring
    rw [h2, ← h1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => hpow N t

/-- At resonance the integral over `N` periods is `N` times the integral over one period. -/
lemma integral_orbit_of_resonance (hτ : τ ≠ 0) (hg : Function.Periodic g τ) (hgc : Continuous g)
    (hφ : ∀ t, φ (t + τ) = φ t + ωφ * τ) (hφc : Continuous φ) (h : IsOrbitResonance τ ωφ n ω)
    (N : ℕ) : ∫ t in (0 : ℝ)..N * τ, orbitAmplitude g φ n ω t =
      N * ∫ t in (0 : ℝ)..τ, orbitAmplitude g φ n ω t := by
  rw [integral_orbit_eq_geom_sum hg hgc hφ hφc, (orbitPhaseFactor_eq_one_iff hτ).mpr h]
  simp

/-- Without resonance the integral over `N` periods is bounded independently of `N`. -/
lemma norm_integral_orbit_le (hτ : τ ≠ 0) (hg : Function.Periodic g τ) (hgc : Continuous g)
    (hφ : ∀ t, φ (t + τ) = φ t + ωφ * τ) (hφc : Continuous φ) (h : ¬ IsOrbitResonance τ ωφ n ω)
    (N : ℕ) : ‖∫ t in (0 : ℝ)..N * τ, orbitAmplitude g φ n ω t‖ ≤
      2 / ‖orbitPhaseFactor τ ωφ n ω - 1‖ * ‖∫ t in (0 : ℝ)..τ, orbitAmplitude g φ n ω t‖ := by
  have hz : orbitPhaseFactor τ ωφ n ω ≠ 1 := fun h1 => h ((orbitPhaseFactor_eq_one_iff hτ).mp h1)
  have hz1 : ‖orbitPhaseFactor τ ωφ n ω‖ = 1 := norm_exp_ofReal_mul_I _
  rw [integral_orbit_eq_geom_sum hg hgc hφ hφc, norm_mul, geom_sum_eq hz, norm_div]
  gcongr
  calc ‖orbitPhaseFactor τ ωφ n ω ^ N - 1‖ ≤ ‖orbitPhaseFactor τ ωφ n ω ^ N‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, hz1]
        norm_num

/-!

## C. The energy transfer

-/

/-- Let the Hamiltonian `H(P, χ)` depend on the toroidal angle `φ` and on time only through the
phase `χ = n φ - ω t`. The equations of motion are `dφ/dt = ∂H/∂P` and `dP/dt = -∂H/∂φ = -n h` with
`h = ∂H/∂χ`. The energy `E`, the value of `H` along the motion, then has the rate of change `-ω h`.
The motion in the poloidal plane is left out here, since it does not change the value of `H`. -/
lemma hasDerivAt_energy_of_phase {H : ℝ × ℝ → ℝ} {φ P : ℝ → ℝ} {t HP h n ω : ℝ}
    (hH : HasFDerivAt H (HP • ContinuousLinearMap.fst ℝ ℝ ℝ + h • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (P t, n * φ t - ω * t))
    (hφ : HasDerivAt φ HP t) (hP : HasDerivAt P (-n * h) t) :
    HasDerivAt (fun t => H (P t, n * φ t - ω * t)) (-ω * h) t := by
  have h1 : HasDerivAt (fun t => n * φ t - ω * t) (n * HP - ω) t := by
    simpa using (hφ.const_mul n).fun_sub ((hasDerivAt_id' t).const_mul ω)
  refine (HasFDerivAt.comp_hasDerivAt (f := fun t => (P t, n * φ t - ω * t)) t hH
      (hP.prodMk h1)).congr_deriv ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- For a Hamiltonian that depends on the toroidal angle and on time only through the phase `n φ - ω
t` the combination `n E - ω P` of the energy and the canonical toroidal momentum is constant along
the motion. -/
lemma waveInvariant_eq {H : ℝ × ℝ → ℝ} {φ P HP h : ℝ → ℝ} {n ω : ℝ}
    (hH : ∀ t, HasFDerivAt H (HP t • ContinuousLinearMap.fst ℝ ℝ ℝ +
      h t • ContinuousLinearMap.snd ℝ ℝ ℝ) (P t, n * φ t - ω * t))
    (hφ : ∀ t, HasDerivAt φ (HP t) t) (hP : ∀ t, HasDerivAt P (-n * h t) t) (t t' : ℝ) :
    n * H (P t, n * φ t - ω * t) - ω * P t = n * H (P t', n * φ t' - ω * t') - ω * P t' := by
  have h1 (t : ℝ) : HasDerivAt (fun t => n * H (P t, n * φ t - ω * t) - ω * P t) 0 t := by
    refine (((hasDerivAt_energy_of_phase (hH t) (hφ t) (hP t)).const_mul n).fun_sub
      ((hP t).const_mul ω)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t t'

/-!

## D. The sign of the energy transfer

-/

/-- The power that the resonant particles gain in quasilinear diffusion with the coefficient `D`
along the line with the direction `(ω, n)` in the plane of `E` and `P`. The derivatives of the
distribution with respect to `E` and `P` are `fE` and `fP`. The flux along the line is
`-D (ω fE + n fP)`, and each particle gains the energy `ω` per unit of the parameter. -/
noncomputable def resonantPower (D ω n fE fP : ℝ) : ℝ := -(D * (ω * fE + n * fP)) * ω

/-- For a wave with positive frequency the particles lose energy, and drive the wave, exactly if
`n fP > -ω fE`. -/
lemma resonantPower_neg_iff {D ω n fE fP : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    resonantPower D ω n fE fP < 0 ↔ -(ω * fE) < n * fP := by
  rw [resonantPower, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_right hω,
    mul_pos_iff_of_pos_left hD]
  constructor <;> intro h <;> linarith

/-- For each distribution that decreases with the energy the sign of the power depends on the
gradient in `P`. With `n ≠ 0` there is a gradient for which the particles drive the wave and a
gradient for which they damp it. -/
lemma exists_resonantPower_sign {D ω n fE : ℝ} (hD : 0 < D) (hω : 0 < ω) (hn : n ≠ 0)
    (hfE : fE < 0) : (∃ fP, resonantPower D ω n fE fP < 0) ∧
      ∃ fP, 0 < resonantPower D ω n fE fP := by
  refine ⟨⟨(1 - ω * fE) / n, ?_⟩, 0, ?_⟩
  · rw [resonantPower_neg_iff hD hω, mul_div_cancel₀ _ hn]
    linarith
  · have h1 : ω * fE < 0 := mul_neg_of_pos_of_neg hω hfE
    rw [resonantPower, mul_zero, add_zero]
    exact mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hD h1)) hω

end Plasma
