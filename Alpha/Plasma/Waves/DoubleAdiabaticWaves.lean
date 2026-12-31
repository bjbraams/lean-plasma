/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
/-!

# Waves in the double-adiabatic model

The firehose and the mirror instability in a fluid with anisotropic pressure.

## i. Overview

The double-adiabatic model of Chew, Goldberger and Low describes a collisionless plasma with the
pressures `p∥` and `p⊥` along and across the magnetic field. The quantities `p⊥ / (ρ B)` and
`p∥ B² / ρ³` are constant along the flow.

A uniform plasma at rest has the magnetic field `B` along the third axis. The perturbations vary as
`exp (i (k ⬝ x - ω t))` with the wavevector `(kx, 0, kz)`. The shear mode satisfies

`ρ ω² = kz² (B² / μ₀ - (p∥ - p⊥))`.

It grows for `p∥ - p⊥ > B² / μ₀`. This is the firehose instability. The other modes satisfy

`(ρ ω² - a) (ρ ω² - 3 kz² p∥) = kx² kz² p⊥²`,

with `a = kx² (2 p⊥ + B² / μ₀) + kz² (B² / μ₀ - (p∥ - p⊥))`. With the ratio `A = p⊥ / p∥` and
`β = 2 μ₀ p∥ / B²` a growing mode exists for all sufficiently small values of `kz / kx` other than
zero if `1 + A β - A² β / 6 < 0`. If the left-hand side is positive, there is none. This is the
threshold of the mirror instability in this model, and it requires `A > 6`. For `kz = 0`
itself there is no growing mode, and therefore the limit of propagation across the field has to be
taken through nonzero `kz`.

The threshold differs from that of the kinetic theory because the model does not contain the
response of the particles that move along the field with the wave.

## ii. Key results

- `Plasma.IsDoubleAdiabaticMode` : The linearized equations for the amplitudes.
- `Plasma.exists_doubleAdiabaticMode_iff` : The dispersion relation.
- `Plasma.exists_growing_shear_iff` : The threshold of the firehose instability.
- `Plasma.exists_growing_compressive_iff` : The growing modes of the other branch.
- `Plasma.exists_growing_doubleAdiabaticMode_iff` : The growing solutions of the linearized
  equations.
- `Plasma.eventually_growing_compressive`, `Plasma.eventually_not_growing_compressive` : The
  threshold of the mirror instability for nearly perpendicular propagation.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. The firehose instability
- D. The mirror instability

## iv. References

* G. F. Chew, M. L. Goldberger and F. E. Low, The Boltzmann equation and the one-fluid hydromagnetic
  equations in the absence of particle collisions. [ref: chew_goldberger_low_1956]
* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures. Part 1.
  CGL description and collisionless fluid hierarchy. [ref: hunana_2019]
-/

@[expose] public section

namespace Plasma

open Electromagnetism

/-!

## A. The linearized equations

-/

/-- The amplitudes `ρ₁` of the density, `q∥` and `q⊥` of the pressures, `v` of the velocity and `b`
of the magnetic field satisfy the linearized equations of the double-adiabatic model, with the
magnetic field `B` along the third axis and the wavevector `(kx, 0, kz)`. The perturbation of the
pressure tensor contains the change `b / B` of the direction of the field. -/
structure IsDoubleAdiabaticMode (𝓕 : FreeSpace) (pPar pPerp ρ B kx kz : ℝ) (ω ρ₁ qPar qPerp : ℂ)
    (v b : Fin 3 → ℂ) : Prop where
  /-- The continuity equation. -/
  mass : ω * ρ₁ = ρ * (kx * v 0 + kz * v 2)
  /-- The first component of the momentum equation. -/
  momentum_zero : ω * ρ * v 0 = kx * qPerp + kz * (pPar - pPerp) * (b 0 / B) +
    (kx * B * b 2 - kz * B * b 0) / 𝓕.μ₀
  /-- The second component of the momentum equation. -/
  momentum_one : ω * ρ * v 1 = kz * (pPar - pPerp) * (b 1 / B) - kz * B * b 1 / 𝓕.μ₀
  /-- The third component of the momentum equation. -/
  momentum_two : ω * ρ * v 2 = kz * qPar + kx * (pPar - pPerp) * (b 0 / B)
  /-- The equation for the perpendicular pressure. -/
  pressure_perp : ω * qPerp = pPerp * (2 * (kx * v 0 + kz * v 2) - kz * v 2)
  /-- The equation for the parallel pressure. -/
  pressure_par : ω * qPar = pPar * ((kx * v 0 + kz * v 2) + 2 * (kz * v 2))
  /-- The first component of the induction equation. -/
  induction_zero : ω * b 0 = -(kz * B * v 0)
  /-- The second component of the induction equation. -/
  induction_one : ω * b 1 = -(kz * B * v 1)
  /-- The third component of the induction equation. -/
  induction_two : ω * b 2 = kx * B * v 0
  /-- The magnetic field has no divergence. -/
  divergence : kx * b 0 + kz * b 2 = 0

/-- The effective tension `B² / μ₀ - (p∥ - p⊥)` of the field lines. -/
noncomputable def effectiveTension (𝓕 : FreeSpace) (pPar pPerp B : ℝ) : ℝ :=
  B ^ 2 / 𝓕.μ₀ - (pPar - pPerp)

/-- The coefficient `kx² (2 p⊥ + B² / μ₀) + kz² (B² / μ₀ - (p∥ - p⊥))` of the motion across the
field. -/
noncomputable def perpStiffness (𝓕 : FreeSpace) (pPar pPerp B kx kz : ℝ) : ℝ :=
  kx ^ 2 * (2 * pPerp + B ^ 2 / 𝓕.μ₀) + kz ^ 2 * effectiveTension 𝓕 pPar pPerp B

/-!

## B. The dispersion relation

-/

variable {𝓕 : FreeSpace} {pPar pPerp ρ B kx kz : ℝ} {ω ρ₁ qPar qPerp : ℂ} {v b : Fin 3 → ℂ}

/-- The equations for the velocity alone. The matrix of the coefficients is symmetric. -/
lemma IsDoubleAdiabaticMode.velocity_equations
    (h : IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b) (hB : B ≠ 0) :
    ρ * ω ^ 2 * v 1 = kz ^ 2 * effectiveTension 𝓕 pPar pPerp B * v 1 ∧
      ρ * ω ^ 2 * v 0 = perpStiffness 𝓕 pPar pPerp B kx kz * v 0 + kx * kz * pPerp * v 2 ∧
      ρ * ω ^ 2 * v 2 = kx * kz * pPerp * v 0 + 3 * kz ^ 2 * pPar * v 2 := by
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  have e0 : ω * (b 0 / B) = -(kz * v 0) := by
    rw [← mul_div_assoc, h.induction_zero]
    field_simp
  have e1 : ω * (b 1 / B) = -(kz * v 1) := by
    rw [← mul_div_assoc, h.induction_one]
    field_simp
  simp only [perpStiffness, effectiveTension]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ω * h.momentum_one + kz * (pPar - pPerp) * e1 -
      kz * B / 𝓕.μ₀ * h.induction_one
  · linear_combination ω * h.momentum_zero + kz * (pPar - pPerp) * e0 + kx * h.pressure_perp +
      kx * B / 𝓕.μ₀ * h.induction_two - kz * B / 𝓕.μ₀ * h.induction_zero
  · linear_combination ω * h.momentum_two + kx * (pPar - pPerp) * e0 + kz * h.pressure_par

/-- A velocity that satisfies the velocity equations at a nonzero frequency belongs to a mode. -/
lemma exists_doubleAdiabaticMode_of_velocity (hB : B ≠ 0) (hω : ω ≠ 0)
    (h1 : ρ * ω ^ 2 * v 1 = kz ^ 2 * effectiveTension 𝓕 pPar pPerp B * v 1)
    (h0 : ρ * ω ^ 2 * v 0 = perpStiffness 𝓕 pPar pPerp B kx kz * v 0 + kx * kz * pPerp * v 2)
    (h2 : ρ * ω ^ 2 * v 2 = kx * kz * pPerp * v 0 + 3 * kz ^ 2 * pPar * v 2) :
    ∃ ρ₁ qPar qPerp b, IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b := by
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  simp only [perpStiffness, effectiveTension] at h0 h1 h2
  push_cast at h0 h1 h2
  field_simp at h0 h1 h2
  refine ⟨ρ * (kx * v 0 + kz * v 2) / ω, pPar * ((kx * v 0 + kz * v 2) + 2 * (kz * v 2)) / ω,
    pPerp * (2 * (kx * v 0 + kz * v 2) - kz * v 2) / ω,
    ![-(kz * B * v 0) / ω, -(kz * B * v 1) / ω, kx * B * v 0 / ω],
      ⟨by field_simp, ?_, ?_, ?_, by field_simp, by field_simp, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · ring

/-- The dispersion relation of the double-adiabatic model. For a nonzero frequency there is a mode
with a nonzero velocity if and only if the frequency is that of the shear mode or satisfies the
relation for the motion in the plane of the wavevector and the field. -/
lemma exists_doubleAdiabaticMode_iff (hB : B ≠ 0) (hω : ω ≠ 0) :
    (∃ ρ₁ qPar qPerp v b, v ≠ 0 ∧
      IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b) ↔
        ρ * ω ^ 2 = kz ^ 2 * effectiveTension 𝓕 pPar pPerp B ∨
          (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx kz) * (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) =
            (kx * kz * pPerp) ^ 2 := by
  constructor
  · rintro ⟨ρ₁, qPar, qPerp, v, b, hv, h⟩
    obtain ⟨h1, h0, h2⟩ := h.velocity_equations hB
    by_contra hne
    obtain ⟨hne1, hne2⟩ := not_or.mp hne
    refine hv (funext fun i => ?_)
    have hv1 : v 1 = 0 := by
      by_contra h'
      exact hne1 (mul_right_cancel₀ h' h1)
    have hv0 : v 0 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) * h0 + kx * kz * pPerp * h2
    have hv2 : v 2 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx kz) * h2 +
        kx * kz * pPerp * h0
    fin_cases i <;> assumption
  · rintro (h | h)
    · obtain ⟨ρ₁, q, q', b, hm⟩ := exists_doubleAdiabaticMode_of_velocity (𝓕 := 𝓕) (pPar := pPar)
        (pPerp := pPerp) (ρ := ρ) (kx := kx) (kz := kz) (v := ![0, 1, 0]) hB hω
          (by simpa using h) (by simp) (by simp)
      exact ⟨ρ₁, q, q', _, b, fun h' => one_ne_zero (congrFun h' 1), hm⟩
    · by_cases hz : ρ * ω ^ 2 - 3 * kz ^ 2 * pPar = 0 ∧ (kx * kz * pPerp : ℂ) = 0
      · obtain ⟨ρ₁, q, q', b, hm⟩ := exists_doubleAdiabaticMode_of_velocity (𝓕 := 𝓕)
          (pPar := pPar) (pPerp := pPerp) (ρ := ρ) (kx := kx) (kz := kz) (v := ![0, 0, 1]) hB hω
            (by simp) (by simpa using hz.2) (by simp; linear_combination hz.1)
        exact ⟨ρ₁, q, q', _, b, fun h' => one_ne_zero (congrFun h' 2), hm⟩
      · obtain ⟨ρ₁, q, q', b, hm⟩ := exists_doubleAdiabaticMode_of_velocity (𝓕 := 𝓕)
          (pPar := pPar) (pPerp := pPerp) (ρ := ρ) (kx := kx) (kz := kz)
          (v := ![ρ * ω ^ 2 - 3 * kz ^ 2 * pPar, 0, kx * kz * pPerp]) hB hω
          (by simp) (by simp; linear_combination h) (by simp; ring)
        exact ⟨ρ₁, q, q', _, b, fun h' => hz ⟨congrFun h' 0, congrFun h' 2⟩, hm⟩

/-!

## C. The firehose instability

-/

/-- The equation `ρ ω² = r` has a solution with a positive imaginary part if and only if `r` is
negative. -/
lemma exists_growing_iff (hρ : 0 < ρ) (r : ℝ) :
    (∃ ω : ℂ, 0 < ω.im ∧ ρ * ω ^ 2 = r) ↔ r < 0 := by
  constructor
  · rintro ⟨ω, hω, h⟩
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [sq] at h1 h2
    have h3 : ω.re = 0 := by
      have h4 : ω.re * ω.im = 0 := by linarith [h2.resolve_left hρ.ne']
      exact (mul_eq_zero.mp h4).resolve_right hω.ne'
    rw [h3] at h1
    nlinarith [mul_pos hρ (mul_pos hω hω)]
  · intro hr
    have h1 : 0 < -r / ρ := div_pos (neg_pos.mpr hr) hρ
    refine ⟨√(-r / ρ) * Complex.I, by simpa using h1, ?_⟩
    have h2 : ((√(-r / ρ) : ℝ) : ℂ) ^ 2 = -r / ρ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1.le]
      push_cast
      ring
    have h3 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    rw [mul_pow, h2, Complex.I_sq]
    field_simp

/-- The threshold of the firehose instability. A shear mode with a wavevector that is not
perpendicular to the field grows if and only if `p∥ - p⊥` is larger than `B² / μ₀`. -/
lemma exists_growing_shear_iff (hρ : 0 < ρ) (hkz : kz ≠ 0) :
    (∃ ω : ℂ, 0 < ω.im ∧ ρ * ω ^ 2 = kz ^ 2 * effectiveTension 𝓕 pPar pPerp B) ↔
      B ^ 2 / 𝓕.μ₀ < pPar - pPerp := by
  have h1 := exists_growing_iff hρ (kz ^ 2 * effectiveTension 𝓕 pPar pPerp B)
  push_cast at h1
  rw [h1, ← not_le, mul_nonneg_iff_of_pos_left (by positivity), not_le, effectiveTension, sub_neg]

/-!

## D. The mirror instability

-/

/-- The relation for the motion in the plane of the wavevector and the field has a growing solution
if and only if the determinant of the coefficients is negative. -/
lemma exists_growing_compressive_iff (hρ : 0 < ρ) (hp : 0 < pPar) (hkz : kz ≠ 0) :
    (∃ ω : ℂ, 0 < ω.im ∧
      (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx kz) * (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) =
        (kx * kz * pPerp) ^ 2) ↔
      perpStiffness 𝓕 pPar pPerp B kx kz * (3 * pPar) < (kx * pPerp) ^ 2 := by
  set a := perpStiffness 𝓕 pPar pPerp B kx kz with ha
  set d : ℝ := 3 * kz ^ 2 * pPar with hd
  set c : ℝ := kx * kz * pPerp with hc
  have hk : 0 < kz ^ 2 := by positivity
  have hd0 : 0 < d := by positivity
  set s : ℝ := √((a - d) ^ 2 + 4 * c ^ 2) with hs
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdet : a * (3 * pPar) < (kx * pPerp) ^ 2 ↔ a * d < c ^ 2 := by
    rw [← mul_lt_mul_iff_right₀ hk, hd, hc]
    constructor <;> intro h <;> nlinarith
  have hiff (ω : ℂ) : (ρ * ω ^ 2 - a) * (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) =
      (kx * kz * pPerp) ^ 2 ↔
        ρ * ω ^ 2 = ((a + d - s) / 2 : ℝ) ∨ ρ * ω ^ 2 = ((a + d + s) / 2 : ℝ) := by
    have h1 : ((s : ℂ)) ^ 2 = (a - d) ^ 2 + 4 * c ^ 2 := by exact_mod_cast hs2
    have h2 : (d : ℂ) = 3 * kz ^ 2 * pPar := by simp [hd]
    have h3 : (c : ℂ) = kx * kz * pPerp := by simp [hc]
    rw [← h2, ← h3, ← sub_eq_zero, ← sub_eq_zero (b := (((a + d - s) / 2 : ℝ) : ℂ)),
      ← sub_eq_zero (b := (((a + d + s) / 2 : ℝ) : ℂ)), ← mul_eq_zero]
    push_cast
    have h4 : (ρ * ω ^ 2 - a) * (ρ * ω ^ 2 - d) - c ^ 2 =
        (ρ * ω ^ 2 - (a + d - s) / 2) * (ρ * ω ^ 2 - (a + d + s) / 2) := by
      linear_combination h1 / 4
    rw [h4]
  simp only [hiff, and_or_left, exists_or, exists_growing_iff hρ]
  rw [hdet]
  constructor
  · intro h
    have h1 : a + d < s := by rcases h with h | h <;> linarith
    by_cases h2 : 0 ≤ a + d
    · nlinarith
    · nlinarith [sq_nonneg c]
  · intro h
    left
    have h1 : a + d < s := by
      refine lt_of_not_ge fun h2 => ?_
      nlinarith
    linarith

/-- A growing mode with a nonzero velocity exists if and only if the threshold of the firehose
instability is exceeded or the determinant for the motion in the plane of the wavevector and the
field is negative. -/
lemma exists_growing_doubleAdiabaticMode_iff (hρ : 0 < ρ) (hp : 0 < pPar) (hB : B ≠ 0)
    (hkz : kz ≠ 0) :
    (∃ ω : ℂ, 0 < ω.im ∧ ∃ ρ₁ qPar qPerp v b, v ≠ 0 ∧
      IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b) ↔
      B ^ 2 / 𝓕.μ₀ < pPar - pPerp ∨
        perpStiffness 𝓕 pPar pPerp B kx kz * (3 * pPar) < (kx * pPerp) ^ 2 := by
  rw [← exists_growing_shear_iff hρ hkz, ← exists_growing_compressive_iff hρ hp hkz, ← exists_or]
  refine exists_congr fun ω => ?_
  rw [← and_or_left]
  refine and_congr_right fun hω => exists_doubleAdiabaticMode_iff hB fun h => hω.ne' (by simp [h])

/-- The threshold function `1 + A β - A² β / 6` of the mirror instability in terms of the ratio `A`
of the pressures and `β = 2 μ₀ p∥ / B²`. -/
noncomputable def mirrorFunction (𝓕 : FreeSpace) (pPar pPerp B : ℝ) : ℝ :=
  1 + pPerp / pPar * (2 * 𝓕.μ₀ * pPar / B ^ 2) -
    (pPerp / pPar) ^ 2 * (2 * 𝓕.μ₀ * pPar / B ^ 2) / 6

/-- The threshold function can only be negative if `p⊥` is larger than `6 p∥`. -/
lemma six_mul_lt_of_mirrorFunction_neg (hp : 0 < pPar) (hp' : 0 ≤ pPerp)
    (h : mirrorFunction 𝓕 pPar pPerp B < 0) : 6 * pPar < pPerp := by
  have hμ := 𝓕.μ₀_pos
  by_contra hne
  have h1 : pPerp / pPar ≤ 6 := (div_le_iff₀ hp).mpr (not_lt.mp hne)
  have h2 : 0 ≤ pPerp / pPar * (2 * 𝓕.μ₀ * pPar / B ^ 2) * (6 - pPerp / pPar) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  rw [mirrorFunction] at h
  linarith

/-- The determinant at `kz = 0` in terms of the threshold function. -/
private lemma stiffness_sub_eq (hp : 0 < pPar) (hB : B ≠ 0) :
    perpStiffness 𝓕 pPar pPerp B kx 0 * (3 * pPar) - (kx * pPerp) ^ 2 =
      kx ^ 2 * (3 * pPar * (B ^ 2 / 𝓕.μ₀)) * mirrorFunction 𝓕 pPar pPerp B := by
  have hμ := 𝓕.μ₀_ne_zero
  simp only [perpStiffness, mirrorFunction]
  field_simp
  ring

/-- The expression that decides on the stability of compressive modes tends to its value for
perpendicular propagation as `k_z` tends to zero. -/
private lemma tendsto_stiffness_sub :
    Filter.Tendsto (fun kz => perpStiffness 𝓕 pPar pPerp B kx kz * (3 * pPar) - (kx * pPerp) ^ 2)
      (nhdsWithin 0 {0}ᶜ)
        (nhds (perpStiffness 𝓕 pPar pPerp B kx 0 * (3 * pPar) - (kx * pPerp) ^ 2)) := by
  have h1 : Continuous fun kz =>
      perpStiffness 𝓕 pPar pPerp B kx kz * (3 * pPar) - (kx * pPerp) ^ 2 := by
    unfold perpStiffness
    fun_prop
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The mirror instability. If `1 + A β - A² β / 6` is negative, there is a growing mode for all
sufficiently small `kz` other than zero. -/
lemma eventually_growing_compressive (hρ : 0 < ρ) (hp : 0 < pPar) (hB : B ≠ 0) (hkx : kx ≠ 0)
    (h : mirrorFunction 𝓕 pPar pPerp B < 0) :
    ∀ᶠ kz : ℝ in nhdsWithin 0 {0}ᶜ, ∃ ω : ℂ, 0 < ω.im ∧
      (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx kz) * (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) =
        (kx * kz * pPerp) ^ 2 := by
  have hμ := 𝓕.μ₀_pos
  have h1 : perpStiffness 𝓕 pPar pPerp B kx 0 * (3 * pPar) - (kx * pPerp) ^ 2 < 0 := by
    rw [stiffness_sub_eq hp hB]
    exact mul_neg_of_pos_of_neg (by positivity) h
  filter_upwards [tendsto_stiffness_sub.eventually (gt_mem_nhds h1), self_mem_nhdsWithin]
    with kz h2 hkz
  exact (exists_growing_compressive_iff hρ hp hkz).mpr (sub_neg.mp h2)

/-- If `1 + A β - A² β / 6` is positive, there is no growing mode in the plane of the wavevector and
the field for sufficiently small `kz`. -/
lemma eventually_not_growing_compressive (hρ : 0 < ρ) (hp : 0 < pPar) (hB : B ≠ 0)
    (hkx : kx ≠ 0) (h : 0 < mirrorFunction 𝓕 pPar pPerp B) :
    ∀ᶠ kz : ℝ in nhdsWithin 0 {0}ᶜ, ¬∃ ω : ℂ, 0 < ω.im ∧
      (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx kz) * (ρ * ω ^ 2 - 3 * kz ^ 2 * pPar) =
        (kx * kz * pPerp) ^ 2 := by
  have hμ := 𝓕.μ₀_pos
  have h1 : 0 < perpStiffness 𝓕 pPar pPerp B kx 0 * (3 * pPar) - (kx * pPerp) ^ 2 := by
    rw [stiffness_sub_eq hp hB]
    exact mul_pos (by positivity) h
  filter_upwards [tendsto_stiffness_sub.eventually (lt_mem_nhds h1), self_mem_nhdsWithin]
    with kz h2 hkz
  rw [exists_growing_compressive_iff hρ hp hkz]
  exact (sub_pos.mp h2).not_gt

/-- For a wavevector perpendicular to the field there is no growing mode in the plane of the
wavevector and the field, whatever the ratio of the pressures. -/
lemma not_growing_compressive_perpendicular (hρ : 0 < ρ) (hp : 0 ≤ pPerp) :
    ¬∃ ω : ℂ, 0 < ω.im ∧
      (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx 0) * (ρ * ω ^ 2 - 3 * (0 : ℝ) ^ 2 * pPar) =
        (kx * (0 : ℝ) * pPerp) ^ 2 := by
  have hμ := 𝓕.μ₀_pos
  rintro ⟨ω, hω, h⟩
  have h1 : (ρ * ω ^ 2 - perpStiffness 𝓕 pPar pPerp B kx 0) * (ρ * ω ^ 2 - (0 : ℝ)) = 0 := by
    simpa using h
  have h2 : 0 ≤ perpStiffness 𝓕 pPar pPerp B kx 0 := by
    rw [perpStiffness, sq (0 : ℝ), zero_mul, zero_mul, add_zero]
    positivity
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact ((exists_growing_iff hρ _).mp ⟨ω, hω, sub_eq_zero.mp h3⟩).not_ge h2
  · exact lt_irrefl _ ((exists_growing_iff hρ 0).mp ⟨ω, hω, sub_eq_zero.mp h3⟩)

end Plasma
