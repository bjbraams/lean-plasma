/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Plasma.ParticleMotion.UniformField
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!

# Cyclotron resonance

The condition for a steady exchange of energy between a wave and a gyrating particle.

## i. Overview

A particle that moves along its unperturbed orbit in a uniform magnetic field sees a wave with the
wave vector `k` and the frequency `ω` at the phase `k ⬝ x(t) - ω t`. The displacement in one
gyroperiod `T` is along the field, with the parallel velocity `v∥`, so that the phase changes by
`(k∥ v∥ - ω) T` from one gyration to the next.

The effect of the wave on the particle accumulates if this change is a multiple of `2 π`. With the
signed gyrofrequency `Ω` this is the resonance condition

`ω - k∥ v∥ = j Ω`

for an integer `j`. The case `j = 0` is the Landau resonance, in which the particle moves with the
parallel phase velocity. Without resonance the time integral of the phase factor is bounded. With
resonance it grows in proportion to the number of gyrations, unless the integral over a single
gyration is zero.

## ii. Key results

- `Plasma.IsCyclotronResonance` : The resonance condition.
- `Plasma.Species.orbitPhase` : The phase along the orbit.
- `Plasma.Species.orbitPhase_add_gyroperiod` : The change of the phase in one gyroperiod.
- `Plasma.Species.phaseFactor_eq_one_iff` : The phases of successive gyrations agree exactly at
  resonance.
- `Plasma.Species.integral_phase_of_resonance`,
  `Plasma.Species.norm_integral_phase_le` : The time integral with and without resonance.

## iii. Table of contents

- A. The resonance condition
- B. The phase along the orbit
- C. The time integral of the phase factor

## iv. References

* T. H. Stix, Waves in Plasmas. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Matrix

/-!

## A. The resonance condition

-/

/-- The resonance condition `ω - k∥ v∥ = j Ω` for some integer `j`, with the parallel wave number
`kpar` and the parallel velocity `vpar`. -/
def IsCyclotronResonance (ω kpar vpar Ω : ℝ) : Prop := ∃ j : ℤ, ω - kpar * vpar = j * Ω

/-- A particle with the parallel phase velocity of the wave is in resonance, for every
gyrofrequency. -/
lemma isCyclotronResonance_landau (kpar vpar Ω : ℝ) :
    IsCyclotronResonance (kpar * vpar) kpar vpar Ω := ⟨0, by simp⟩

namespace Species

variable {s : Species} {b v₀ k : EuclideanSpace ℝ (Fin 3)} {B ω : ℝ}

/-!

## B. The phase along the orbit

-/

/-- The displacement in one gyroperiod is along the magnetic field if there is no other force. -/
lemma uniformFieldDisplacement_add_gyroperiod (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    s.uniformFieldDisplacement 0 b B v₀ (t + s.gyroperiod B) =
      s.uniformFieldDisplacement 0 b B v₀ t + (⟪v₀, b⟫_ℝ * s.gyroperiod B) • b := by
  have hdrift : s.driftVelocity 0 b B = 0 := by simp [driftVelocity]
  have htrig : Real.cos (s.gyrofrequency B * (t + s.gyroperiod B)) =
        Real.cos (s.gyrofrequency B * t) ∧
      Real.sin (s.gyrofrequency B * (t + s.gyroperiod B)) =
        Real.sin (s.gyrofrequency B * t) := by
    rw [mul_add]
    rcases s.gyrofrequency_mul_gyroperiod hq hB with h | h
    · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
    · rw [h, ← sub_eq_add_neg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
      exact ⟨rfl, rfl⟩
  simp only [uniformFieldDisplacement, hdrift, htrig.1, htrig.2, inner_zero_left, zero_div,
    zero_mul,
    add_zero, smul_zero]
  module

variable (s b B v₀ k ω) in
/-- The phase `k ⬝ (x(t) - x(0)) - ω t` of a wave along the orbit of a particle with the initial
velocity `v₀` in the uniform magnetic field `B b`. -/
noncomputable def orbitPhase (t : ℝ) : ℝ :=
  ⟪k, s.uniformFieldDisplacement 0 b B v₀ t⟫_ℝ - ω * t

/-- The phase changes by `(k∥ v∥ - ω) T` in one gyroperiod `T`. -/
lemma orbitPhase_add_gyroperiod (hq : s.charge ≠ 0) (hB : B ≠ 0) (t : ℝ) :
    s.orbitPhase b v₀ k B ω (t + s.gyroperiod B) =
      s.orbitPhase b v₀ k B ω t + (⟪k, b⟫_ℝ * ⟪v₀, b⟫_ℝ - ω) * s.gyroperiod B := by
  rw [orbitPhase, orbitPhase, uniformFieldDisplacement_add_gyroperiod hq hB, inner_add_right,
    real_inner_smul_right]
  ring

variable (s b B v₀ k ω) in
/-- The factor by which `exp (i (k ⬝ x - ω t))` changes from one gyration to the next. -/
noncomputable def phaseFactor : ℂ :=
  Complex.exp (((⟪k, b⟫_ℝ * ⟪v₀, b⟫_ℝ - ω) * s.gyroperiod B : ℝ) * Complex.I)

/-- The phases of successive gyrations agree if and only if the particle is in resonance. -/
lemma phaseFactor_eq_one_iff (hq : s.charge ≠ 0) (hB : B ≠ 0) :
    s.phaseFactor b v₀ k B ω = 1 ↔
      IsCyclotronResonance ω ⟪k, b⟫_ℝ ⟪v₀, b⟫_ℝ (s.gyrofrequency B) := by
  have hT := (s.gyroperiod_pos hq hB).ne'
  have hiff : s.phaseFactor b v₀ k B ω = 1 ↔ ∃ n : ℤ,
      (⟪k, b⟫_ℝ * ⟪v₀, b⟫_ℝ - ω) * s.gyroperiod B = n * (2 * Real.pi) := by
    rw [phaseFactor, Complex.exp_eq_one_iff]
    refine exists_congr fun n => ?_
    rw [← mul_assoc, mul_left_inj' Complex.I_ne_zero]
    exact_mod_cast Iff.rfl
  rw [hiff, IsCyclotronResonance]
  rcases s.gyrofrequency_mul_gyroperiod hq hB with h | h
  · refine ⟨fun ⟨n, hn⟩ => ⟨-n, mul_right_cancel₀ hT ?_⟩, fun ⟨j, hj⟩ => ⟨-j, ?_⟩⟩
    · push_cast
      linear_combination -hn + n * h
    · push_cast
      linear_combination -s.gyroperiod B * hj - j * h
  · refine ⟨fun ⟨n, hn⟩ => ⟨n, mul_right_cancel₀ hT ?_⟩, fun ⟨j, hj⟩ => ⟨j, ?_⟩⟩
    · linear_combination -hn - n * h
    · linear_combination -s.gyroperiod B * hj - j * h

/-!

## C. The time integral of the phase factor

-/

/-- The integral of the phase factor over `N` gyrations is a geometric sum of the integral over the
first gyration. -/
lemma integral_phase_eq_geom_sum (hq : s.charge ≠ 0) (hB : B ≠ 0) (N : ℕ) :
    ∫ t in (0 : ℝ)..N * s.gyroperiod B, Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I) =
      (∑ j ∈ Finset.range N, s.phaseFactor b v₀ k B ω ^ j) *
        ∫ t in (0 : ℝ)..s.gyroperiod B, Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I) := by
  set T := s.gyroperiod B
  set E : ℝ → ℂ := fun t => Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I)
  have hstep (t : ℝ) : E (t + T) = s.phaseFactor b v₀ k B ω * E t := by
    simp only [E]
    rw [orbitPhase_add_gyroperiod hq hB, phaseFactor, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcont : Continuous E := by
    have h1 : Continuous (s.uniformFieldDisplacement 0 b B v₀) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_uniformFieldDisplacement hq hB v₀ t).continuousAt
    have h2 : Continuous (s.orbitPhase b v₀ k B ω) :=
      (continuous_const.inner h1).sub (by fun_prop)
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  have hshift (j : ℕ) : ∫ t in (j * T)..((j + 1 : ℕ) * T), E t =
      s.phaseFactor b v₀ k B ω ^ j * ∫ t in (0 : ℝ)..T, E t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ∫ t in ((j + 1 : ℕ) * T)..((j + 1 + 1 : ℕ) * T), E t =
          ∫ t in (j * T)..((j + 1 : ℕ) * T), E (t + T) := by
        rw [intervalIntegral.integral_comp_add_right]
        congr 1 <;> (push_cast; ring)
      rw [h1]
      simp only [hstep, intervalIntegral.integral_const_mul]
      rw [ih, pow_succ']
      ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := E) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => j * T) (n := N) fun j _ => hcont.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => hshift j

/-- In resonance the integral over `N` gyrations is `N` times the integral over a single gyration.
-/
lemma integral_phase_of_resonance (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : IsCyclotronResonance ω ⟪k, b⟫_ℝ ⟪v₀, b⟫_ℝ (s.gyrofrequency B)) (N : ℕ) :
    ∫ t in (0 : ℝ)..N * s.gyroperiod B, Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I) =
      N * ∫ t in (0 : ℝ)..s.gyroperiod B,
        Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I) := by
  rw [integral_phase_eq_geom_sum hq hB, (phaseFactor_eq_one_iff hq hB).mpr h]
  simp

/-- Without resonance the integral over any number of gyrations has a common bound. -/
lemma norm_integral_phase_le (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : ¬ IsCyclotronResonance ω ⟪k, b⟫_ℝ ⟪v₀, b⟫_ℝ (s.gyrofrequency B)) (N : ℕ) :
    ‖∫ t in (0 : ℝ)..N * s.gyroperiod B, Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I)‖ ≤
      2 * s.gyroperiod B / ‖s.phaseFactor b v₀ k B ω - 1‖ := by
  set z := s.phaseFactor b v₀ k B ω with hz
  have hz1 : z ≠ 1 := fun h1 => h ((phaseFactor_eq_one_iff hq hB).mp h1)
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hT := s.gyroperiod_pos hq hB
  have hznorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 : ‖∫ t in (0 : ℝ)..s.gyroperiod B,
      Complex.exp (s.orbitPhase b v₀ k B ω t * Complex.I)‖ ≤ s.gyroperiod B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ =>
      (Complex.norm_exp_ofReal_mul_I _).le).trans_eq ?_
    rw [one_mul, sub_zero, abs_of_pos hT]
  have h2 : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
    rw [geom_sum_eq hz1, norm_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) hpos.le
    rw [norm_pow, hznorm, one_pow, norm_one]
    norm_num
  rw [integral_phase_eq_geom_sum hq hB, norm_mul]
  refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Species

end Plasma
