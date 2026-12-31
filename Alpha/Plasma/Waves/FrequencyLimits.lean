/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.ColdPlasma
public import Alpha.Plasma.Waves.CutoffResonance
/-!

# Limits of the cold plasma dispersion relation

Whistler, hybrid and ion cyclotron waves as limits of the cold plasma.

## i. Overview

A cold plasma of electrons and one species of ions has the parameters `ω_p`, the plasma frequency of
the electrons, `Ω`, the gyrofrequency of the electrons without its sign, and `μ`, the ratio of the
gyrofrequencies of ions and electrons. For a neutral plasma the squared plasma frequency of the ions
is `μ ω_p²`. The number `μ` is the mass ratio times the charge number of the ions and is small.

This module finds the permittivity in three limits.

- Whistler waves have a frequency far above the gyrofrequency of the ions and far below that of the
  electrons. The element `R` is nearly `ω_p² / (ω Ω)`, and the element `L` is nearly the opposite of
  this.
- For perpendicular propagation there is a resonance at the lower hybrid frequency. It has the limit
  `ω² = ω_pi² / (1 + ω_p² / Ω²)` for a small mass ratio. The second resonance tends to the upper
  hybrid frequency.
- At a fixed ratio of `ω` to the gyrofrequency of the ions, a small mass ratio gives the
  permittivity for ion cyclotron waves.

## ii. Key results

- `Plasma.coldPermittivity_electronIon` : The permittivity of a neutral plasma with two species.
- `Plasma.tendsto_whistler_R` : The limit for whistler waves.
- `Plasma.S_electronIon_eq_zero_iff` : The two hybrid resonances.
- `Plasma.tendsto_lowerHybrid` : The lower hybrid frequency.
- `Plasma.tendsto_ionCyclotron_L` : The limit for ion cyclotron waves.

## iii. Table of contents

- A. Electrons and one species of ions
- B. Whistler waves
- C. The lower hybrid resonance
- D. Ion cyclotron waves

## iv. References

* T. H. Stix, Waves in Plasmas, on the cold-plasma dispersion relation. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism Filter Topology

/-!

## A. Electrons and one species of ions

-/

/-- The permittivity at frequency `ω` of a neutral cold plasma with electrons and one species of
ions. The squared plasma frequency of the electrons is `p`, their gyrofrequency without its sign is
`Ω`, and `μ` is the ratio of the gyrofrequencies of ions and electrons. -/
noncomputable def electronIonPermittivity (p Ω μ ω : ℝ) : ColdPermittivity where
  R := 1 - p * (1 + μ) / ((ω - Ω) * (ω + μ * Ω))
  L := 1 - p * (1 + μ) / ((ω + Ω) * (ω - μ * Ω))
  P := 1 - p * (1 + μ) / ω ^ 2

/-- The sum of the contributions of the electrons and the ions to a permittivity, over a common
denominator. -/
private lemma one_sub_add_div {ω μ W q : ℝ} (hω : ω ≠ 0) (h₁ : ω + W ≠ 0) (h₂ : ω - μ * W ≠ 0) :
    1 - (q / (ω * (ω + W)) + μ * q / (ω * (ω - μ * W))) =
      1 - q * (1 + μ) / ((ω + W) * (ω - μ * W)) := by
  have h {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : b + μ * a = ω * (1 + μ)) :
      q / (ω * a) + μ * q / (ω * b) = q * (1 + μ) / (a * b) := by
    field_simp
    linear_combination q * hab
  rw [h h₁ h₂ (by ring)]

/-- The permittivity of a neutral cold plasma with electrons `e` and ions `i`. -/
lemma coldPermittivity_electronIon (𝓕 : FreeSpace) {e i : ChargedParticle} {ne ni B ω : ℝ}
    (hne : 0 ≤ ne)
    (hni : 0 ≤ ni) (he : e.charge ≠ 0) (hneutral : ne * e.charge + ni * i.charge = 0) (hω : ω ≠ 0)
    (h₁ : ω + e.gyrofrequency B ≠ 0) (h₂ : ω - e.gyrofrequency B ≠ 0)
    (h₃ : ω + i.gyrofrequency B ≠ 0) (h₄ : ω - i.gyrofrequency B ≠ 0) :
    coldPermittivity 𝓕 ![e, i] ![ne, ni] B ω = electronIonPermittivity
      (e.plasmaFrequency 𝓕 ne ^ 2) (-e.gyrofrequency B)
      (-(i.charge * e.mass) / (e.charge * i.mass)) ω := by
  set μ := -(i.charge * e.mass) / (e.charge * i.mass) with hμ
  have hme := e.mass_ne_zero
  have hmi := i.mass_ne_zero
  have hε := 𝓕.ε₀_ne_zero
  have hg : i.gyrofrequency B = -μ * e.gyrofrequency B := by
    rw [ChargedParticle.gyrofrequency, ChargedParticle.gyrofrequency, hμ]
    field_simp
  have hp : i.plasmaFrequency 𝓕 ni ^ 2 = μ * e.plasmaFrequency 𝓕 ne ^ 2 := by
    rw [ChargedParticle.plasmaFrequency_sq _ _ hni, ChargedParticle.plasmaFrequency_sq _ _ hne, hμ]
    field_simp
    linear_combination i.charge * hneutral
  rw [hg] at h₃ h₄
  have h₃' : ω - μ * e.gyrofrequency B ≠ 0 := fun h => h₃ (by linear_combination h)
  have h₄' : ω - μ * -e.gyrofrequency B ≠ 0 := fun h => h₄ (by linear_combination h)
  have hR := one_sub_add_div (q := e.plasmaFrequency 𝓕 ne ^ 2) hω h₁ h₃'
  have hL := one_sub_add_div (q := e.plasmaFrequency 𝓕 ne ^ 2) (W := -e.gyrofrequency B) hω
    (by rwa [← sub_eq_add_neg]) h₄'
  simp only [coldPermittivity, electronIonPermittivity, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hg, hp, neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hR hL ⊢
  rw [hR, hL]
  congr 1
  ring

variable {p Ω : ℝ}

/-!

## B. Whistler waves

-/

/-- In the limit `ω / Ω → 0` and `Ω_i / ω → 0` the element `R` is `ω_p² / (ω Ω)` to leading order.
The variables are `x = ω / Ω` and `δ = Ω_i / ω`, at fixed `Ω` and `ω_p² = p`. -/
lemma tendsto_whistler_R (hΩ : Ω ≠ 0) (hp : p ≠ 0) :
    Tendsto (fun q : ℝ × ℝ => (electronIonPermittivity p Ω (q.1 * q.2) (q.1 * Ω)).R /
      (p / (q.1 * Ω * Ω))) (𝓝 (0, 0) ⊓ 𝓟 {q | q.1 ≠ 0}) (𝓝 1) := by
  have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 * Ω ^ 2 / p +
      (1 + q.1 * q.2) / ((1 - q.1) * (1 + q.2))) (0, 0) :=
    ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
  have h := hcont.tendsto
  simp only [zero_mul, zero_div, zero_add, add_zero, sub_zero, mul_one, div_one] at h
  refine (h.mono_left inf_le_left).congr' ?_
  have hne : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), 1 - q.1 ≠ 0 ∧ 1 + q.2 ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 1 - q.1) (0, 0)).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 1 + q.2) (0, 0)).eventually_ne (by simp))
  filter_upwards [hne.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)]
    with q ⟨h1, h2⟩ (h3 : q.1 ≠ 0)
  have h4 : (q.1 * Ω - Ω) * (q.1 * Ω + q.1 * q.2 * Ω) =
      -(q.1 * Ω ^ 2 * ((1 - q.1) * (1 + q.2))) := by ring
  simp only [electronIonPermittivity, h4]
  field_simp
  ring

/-- In the limit `ω / Ω → 0` and `Ω_i / ω → 0` the element `L` is `-ω_p² / (ω Ω)` to leading
order. The variables are `x = ω / Ω` and `δ = Ω_i / ω`. -/
lemma tendsto_whistler_L (hΩ : Ω ≠ 0) (hp : p ≠ 0) :
    Tendsto (fun q : ℝ × ℝ => (electronIonPermittivity p Ω (q.1 * q.2) (q.1 * Ω)).L /
      (p / (q.1 * Ω * Ω))) (𝓝 (0, 0) ⊓ 𝓟 {q | q.1 ≠ 0}) (𝓝 (-1)) := by
  have hmap : Tendsto (fun q : ℝ × ℝ => (-q.1, -q.2)) (𝓝 (0, 0) ⊓ 𝓟 {q | q.1 ≠ 0})
      (𝓝 (0, 0) ⊓ 𝓟 {q | q.1 ≠ 0}) := by
    refine Tendsto.inf ?_ (tendsto_principal_principal.mpr fun q hq => neg_ne_zero.mpr hq)
    have h : ContinuousAt (fun q : ℝ × ℝ => (-q.1, -q.2)) (0, 0) := by fun_prop
    simpa using h.tendsto
  refine ((tendsto_whistler_R hΩ hp).comp hmap).neg.congr fun q => ?_
  have h1 : (-q.1 * Ω - Ω) * (-q.1 * Ω + -q.1 * -q.2 * Ω) =
      (q.1 * Ω + Ω) * (q.1 * Ω - q.1 * q.2 * Ω) := by ring
  simp only [Function.comp_def, electronIonPermittivity]
  rw [h1]
  ring

/-!

## C. The lower hybrid resonance

-/

/-- The perpendicular resonances of a plasma with `P = ω_p² / Ω²` in terms of
`y = ω² / (μ Ω²)`, the squared frequency in units of the product of the gyrofrequencies. -/
lemma S_electronIon_eq_zero_iff {P μ ω y : ℝ} (hΩ : Ω ≠ 0) (hP : 0 ≤ P) (hμ : 0 < μ)
    (hω : ω ^ 2 = μ * Ω ^ 2 * y) (h₁ : μ * y ≠ 1) (h₂ : y ≠ μ) :
    (electronIonPermittivity (P * Ω ^ 2) Ω μ ω).S = 0 ↔
      y = finiteRoot μ (1 + P + P * μ + μ ^ 2) (P + μ * (1 + P)) ∨
        y = resonantRoot μ (1 + P + P * μ + μ ^ 2) (P + μ * (1 + P)) := by
  have hd : 0 ≤ (1 + P + P * μ + μ ^ 2) ^ 2 - 4 * μ * (P + μ * (1 + P)) := by
    have h : (1 + P + P * μ + μ ^ 2) ^ 2 - 4 * μ * (P + μ * (1 + P)) =
        (1 + P + P * μ + μ ^ 2 - 2 * μ) ^ 2 + 4 * μ * (1 - μ) ^ 2 := by ring
    rw [h]
    positivity
  rw [← quadratic_iff_finiteRoot_or_resonantRoot hμ.ne' (by positivity) hd]
  have h₁' : μ * y - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂' : y - μ ≠ 0 := sub_ne_zero.mpr h₂
  have e1 : (ω - Ω) * (ω + Ω) = Ω ^ 2 * (μ * y - 1) := by linear_combination hω
  have e2 : (ω - μ * Ω) * (ω + μ * Ω) = μ * Ω ^ 2 * (y - μ) := by linear_combination hω
  have n1 : (ω - Ω) * (ω + Ω) ≠ 0 := by rw [e1]; positivity
  have n2 : (ω - μ * Ω) * (ω + μ * Ω) ≠ 0 := by rw [e2]; positivity
  obtain ⟨n3, n4⟩ := mul_ne_zero_iff.mp n1
  obtain ⟨n5, n6⟩ := mul_ne_zero_iff.mp n2
  have key : (electronIonPermittivity (P * Ω ^ 2) Ω μ ω).S * ((μ * y - 1) * (y - μ)) =
      μ * y ^ 2 - (1 + P + P * μ + μ ^ 2) * y + (P + μ * (1 + P)) := by
    have hadd {X a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
        (1 - X / (a * d) + (1 - X / (b * c))) / 2 =
          1 - X * ((b * c + a * d) / 2) / (a * b * (c * d)) := by
      field_simp
      ring
    have hS : (electronIonPermittivity (P * Ω ^ 2) Ω μ ω).S = 1 - P * Ω ^ 2 * (1 + μ) *
        (ω ^ 2 - μ * Ω ^ 2) / (((ω - Ω) * (ω + Ω)) * ((ω - μ * Ω) * (ω + μ * Ω))) := by
      rw [ColdPermittivity.S, electronIonPermittivity, hadd n3 n4 n5 n6]
      congr 3
      ring
    rw [hS, e1, e2, hω]
    field_simp
    ring
  rw [← key, mul_eq_zero, or_iff_left (mul_ne_zero h₁' h₂')]

/-- The expression in the formula for the hybrid frequencies tends to `1 + P + √((1 + P)²)` if the
mass ratio `μ` tends to zero. -/
private lemma tendsto_hybrid_coefficients (P : ℝ) :
    Tendsto (fun μ : ℝ => 1 + P + P * μ + μ ^ 2 + √((1 + P + P * μ + μ ^ 2) ^ 2 -
      4 * μ * (P + μ * (1 + P)))) (𝓝 0) (𝓝 (1 + P + √((1 + P) ^ 2))) := by
  have h : Continuous fun μ : ℝ => 1 + P + P * μ + μ ^ 2 + √((1 + P + P * μ + μ ^ 2) ^ 2 -
      4 * μ * (P + μ * (1 + P))) := by fun_prop
  simpa using h.tendsto 0

/-- The lower hybrid resonance. For a small mass ratio the squared frequency in units of
`μ Ω²` tends to `P / (1 + P)`, where `P = ω_p² / Ω²`. This is the relation
`ω² = μ ω_p² / (1 + ω_p² / Ω²)`. -/
lemma tendsto_lowerHybrid {P : ℝ} (hP : 0 ≤ P) :
    Tendsto (fun μ => finiteRoot μ (1 + P + P * μ + μ ^ 2) (P + μ * (1 + P))) (𝓝 0)
      (𝓝 (P / (1 + P))) := by
  have hb : Continuous fun μ : ℝ => 1 + P + P * μ + μ ^ 2 := by fun_prop
  have hc : Continuous fun μ : ℝ => P + μ * (1 + P) := by fun_prop
  exact tendsto_finiteRoot tendsto_id (by simpa using hb.tendsto 0) (by simpa using hc.tendsto 0)
    (by positivity)

/-- The upper hybrid resonance. For a small mass ratio the squared frequency in units of `Ω²` tends
to `1 + P`, where `P = ω_p² / Ω²`. This is the relation `ω² = Ω² + ω_p²`. -/
lemma tendsto_upperHybrid {P : ℝ} (hP : 0 ≤ P) :
    Tendsto (fun μ => μ * resonantRoot μ (1 + P + P * μ + μ ^ 2) (P + μ * (1 + P))) (𝓝[≠] 0)
      (𝓝 (1 + P)) := by
  have h := (tendsto_hybrid_coefficients P).div_const 2
  have h2 : (1 + P + √((1 + P) ^ 2)) / 2 = 1 + P := by
    rw [Real.sqrt_sq (by positivity)]
    ring
  rw [h2] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  have hb : Continuous fun μ : ℝ => 1 + P + P * μ + μ ^ 2 := by fun_prop
  have hpos : ∀ᶠ μ : ℝ in 𝓝[≠] 0, 0 < 1 + P + P * μ + μ ^ 2 :=
    nhdsWithin_le_nhds (hb.continuousAt.eventually_const_lt (by simpa using by positivity))
  filter_upwards [self_mem_nhdsWithin, hpos] with μ (hμ : μ ≠ 0) h0
  rw [resonantRoot, rootDenominator, sign_pos h0]
  simp only [SignType.coe_one, one_mul]
  field_simp

/-!

## D. Ion cyclotron waves

-/

/-- The element `L` for a small mass ratio, at fixed frequency, gyrofrequency `Ω` of the ions and
squared plasma frequency `p` of the ions. It has a pole at the gyrofrequency of the ions. -/
lemma tendsto_ionCyclotron_L {ω : ℝ} (hΩ : Ω ≠ 0) :
    Tendsto (fun μ => (electronIonPermittivity (p / μ) (Ω / μ) μ ω).L) (𝓝[≠] 0)
      (𝓝 (1 + p / (Ω * (Ω - ω)))) := by
  have hc : ContinuousAt (fun μ : ℝ => 1 - p * (1 + μ) / (μ * ω + Ω) / (ω - Ω)) 0 := by
    refine continuousAt_const.sub (ContinuousAt.div_const ?_ _)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hΩ)
  have h := hc.tendsto
  have h0 : 1 - p * (1 + 0) / (0 * ω + Ω) / (ω - Ω) = 1 + p / (Ω * (Ω - ω)) := by
    rw [← neg_sub Ω ω, div_neg, div_div, zero_mul, zero_add, add_zero, mul_one, sub_neg_eq_add]
  rw [h0] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
  have h1 : ω + Ω / μ = (μ * ω + Ω) / μ := by field_simp
  have h2 : μ * (Ω / μ) = Ω := mul_div_cancel₀ _ hμ
  simp only [electronIonPermittivity, h1, h2]
  congr 1
  field_simp

/-- The element `R` for a small mass ratio, at fixed frequency, gyrofrequency `Ω` of the ions and
squared plasma frequency `p` of the ions. -/
lemma tendsto_ionCyclotron_R {ω : ℝ} (hΩ : Ω ≠ 0) :
    Tendsto (fun μ => (electronIonPermittivity (p / μ) (Ω / μ) μ ω).R) (𝓝[≠] 0)
      (𝓝 (1 + p / (Ω * (Ω + ω)))) := by
  have h := tendsto_ionCyclotron_L (p := p) (ω := ω) (neg_ne_zero.mpr hΩ)
  have h0 : -Ω * (-Ω - ω) = Ω * (Ω + ω) := by ring
  rw [h0] at h
  refine h.congr fun μ => ?_
  simp only [electronIonPermittivity, neg_div, ← sub_eq_add_neg, mul_neg, sub_neg_eq_add]

end Plasma
