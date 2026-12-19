/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Analysis.Complex.Basic
/-!

# Waves in an ideal conducting fluid

The Alfvén wave and the slow and fast magnetosonic waves.

## i. Overview

A uniform ideal fluid of density `ρ` and pressure `p` at rest in a uniform magnetic field `B` along
the third axis carries three kinds of waves. The perturbations vary as `exp (i (k ⬝ x - ω t))`, with
the wavevector `(kx, 0, kz)`. With the sound speed `a² = γ p / ρ` and the Alfvén speed `v_A² = B² /
(μ₀ ρ)`, the shear wave has `ω² = kz² v_A²`. The slow and fast compressive waves satisfy `ω⁴ - k²
(a² + v_A²) ω² + k² kz² a² v_A² = 0`.

Let `h` be the square of the phase speed of the shear wave. The squares of the phase speeds of the
compressive waves are real and lie on either side of `h`.

There are also modes of zero frequency. The entropy mode is a perturbation of the density alone. For
a wavevector perpendicular to the field every perturbation without motion along the wavevector has
zero frequency if the total pressure is not perturbed.

## ii. Key results

- `FluidDynamics.IsIdealMHDMode` : The linearized equations for the amplitudes.
- `FluidDynamics.exists_idealMHDMode_iff` : The dispersion relation.
- `FluidDynamics.slowSpeedSq_le`, `FluidDynamics.le_fastSpeedSq` : The order of the phase speeds.
- `FluidDynamics.isIdealMHDMode_zero_iff` : The modes of zero frequency for perpendicular
  propagation.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. The order of the phase speeds
- D. Modes of zero frequency

## iv. References

* J. P. Freidberg, Ideal MHD, on waves in a homogeneous plasma. [ref: freidberg_2014]
* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on waves in a homogeneous plasma. [ref: goedbloed_keppens_poedts_2019]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 25 and 26, for the
  Alfvén speed in SI units and the sound speed of a perfect gas. [ref: beresnyak_2023]
-/

@[expose] public section

namespace FluidDynamics

open Electromagnetism

/-!

## A. The linearized equations

-/

/-- The square `γ p / ρ` of the sound speed. -/
noncomputable def soundSpeedSq (γ p ρ : ℝ) : ℝ := γ * p / ρ

/-- The square `B² / (μ₀ ρ)` of the Alfvén speed. -/
noncomputable def alfvenSpeedSq (𝓕 : FreeSpace) (B ρ : ℝ) : ℝ := B ^ 2 / (𝓕.μ₀ * ρ)

/-- The amplitudes `ρ₁` of the density, `p₁` of the pressure, `v` of the velocity and `b` of the
magnetic field satisfy the linearized equations of an ideal conducting fluid, with the magnetic
field `B` along the third axis and the wavevector `(kx, 0, kz)`. -/
structure IsIdealMHDMode (𝓕 : FreeSpace) (γ p ρ B kx kz : ℝ) (ω ρ₁ p₁ : ℂ) (v b : Fin 3 → ℂ) :
    Prop where
  /-- The continuity equation. -/
  mass : ω * ρ₁ = ρ * (kx * v 0 + kz * v 2)
  /-- The first component of the momentum equation. -/
  momentum_zero : ω * ρ * v 0 = kx * p₁ + (kx * B * b 2 - kz * B * b 0) / 𝓕.μ₀
  /-- The second component of the momentum equation. -/
  momentum_one : ω * ρ * v 1 = -(kz * B * b 1) / 𝓕.μ₀
  /-- The third component of the momentum equation. -/
  momentum_two : ω * ρ * v 2 = kz * p₁
  /-- The adiabatic equation for the pressure. -/
  energy : ω * p₁ = γ * p * (kx * v 0 + kz * v 2)
  /-- The first component of the induction equation. -/
  induction_zero : ω * b 0 = -(kz * B * v 0)
  /-- The second component of the induction equation. -/
  induction_one : ω * b 1 = -(kz * B * v 1)
  /-- The third component of the induction equation. -/
  induction_two : ω * b 2 = kx * B * v 0
  /-- The magnetic field has no divergence. -/
  divergence : kx * b 0 + kz * b 2 = 0

/-!

## B. The dispersion relation

-/

variable {𝓕 : FreeSpace} {γ p ρ B kx kz : ℝ} {ω ρ₁ p₁ : ℂ} {v b : Fin 3 → ℂ}

/-- The equations for the velocity alone, for a mode of nonzero frequency. The component
perpendicular to the wavevector and the field is independent of the other two. -/
lemma IsIdealMHDMode.velocity_equations (h : IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b)
    (hρ : ρ ≠ 0) :
    ω ^ 2 * v 1 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * v 1 ∧
      ω ^ 2 * v 0 = kx * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) +
        (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * v 0 ∧
      ω ^ 2 * v 2 = kz * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  have h0 := h.momentum_zero
  have h1 := h.momentum_one
  have h2 := h.momentum_two
  rw [add_div' _ _ _ hμ, eq_div_iff hμ] at h0
  rw [eq_div_iff hμ] at h1
  simp only [alfvenSpeedSq, soundSpeedSq]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination ω * h1 - kz * B * h.induction_one
  · linear_combination ω * h0 + kx * 𝓕.μ₀ * h.energy + kx * B * h.induction_two -
      kz * B * h.induction_zero
  · linear_combination ω * h2 + kz * h.energy

/-- A velocity that satisfies the velocity equations at a nonzero frequency belongs to a mode. -/
lemma exists_idealMHDMode_of_velocity (hρ : ρ ≠ 0) (hω : ω ≠ 0)
    (h1 : ω ^ 2 * v 1 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * v 1)
    (h0 : ω ^ 2 * v 0 = kx * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) +
      (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * v 0)
    (h2 : ω ^ 2 * v 2 = kz * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2)) :
    ∃ ρ₁ p₁ b, IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  simp only [alfvenSpeedSq, soundSpeedSq] at h0 h1 h2
  push_cast at h0 h1 h2
  field_simp at h0 h1 h2
  refine ⟨ρ * (kx * v 0 + kz * v 2) / ω, γ * p * (kx * v 0 + kz * v 2) / ω,
    ![-(kz * B * v 0) / ω, -(kz * B * v 1) / ω, kx * B * v 0 / ω],
      ⟨by field_simp, ?_, ?_, by field_simp; linear_combination h2, by field_simp, ?_, ?_, ?_,
        ?_⟩⟩ <;>
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
  · linear_combination h0
  · linear_combination h1
  · ring

/-- The dispersion relation of an ideal conducting fluid. For a nonzero frequency there is a mode
with a nonzero velocity if and only if the frequency is that of the shear wave or satisfies the
relation for the compressive waves. -/
lemma exists_idealMHDMode_iff (hρ : ρ ≠ 0) (hω : ω ≠ 0) :
    (∃ ρ₁ p₁ v b, v ≠ 0 ∧ IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b) ↔
      ω ^ 2 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ ∨
        (ω ^ 2) ^ 2 - (kx ^ 2 + kz ^ 2) * (soundSpeedSq γ p ρ + alfvenSpeedSq 𝓕 B ρ) * ω ^ 2 +
          (kx ^ 2 + kz ^ 2) * kz ^ 2 * soundSpeedSq γ p ρ * alfvenSpeedSq 𝓕 B ρ = 0 := by
  constructor
  · rintro ⟨ρ₁, p₁, v, b, hv, h⟩
    obtain ⟨h1, h0, h2⟩ := h.velocity_equations hρ
    generalize (soundSpeedSq γ p ρ : ℂ) = a at *
    generalize (alfvenSpeedSq 𝓕 B ρ : ℂ) = c at *
    by_contra hne
    obtain ⟨hne1, hne2⟩ := not_or.mp hne
    refine hv (funext fun i => ?_)
    have hv1 : v 1 = 0 := by
      by_contra h'
      exact hne1 (mul_right_cancel₀ h' h1)
    have hv0 : v 0 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ω ^ 2 - kz ^ 2 * a) * h0 + kx * kz * a * h2
    have hv2 : v 2 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ω ^ 2 - kx ^ 2 * a - (kx ^ 2 + kz ^ 2) * c) * h2 + kx * kz * a * h0
    fin_cases i <;> assumption
  · rintro (h | h)
    · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
        (B := B) (kx := kx) (kz := kz) (v := ![0, 1, 0]) hρ hω (by simp [h]) (by simp) (by simp)
      exact ⟨ρ₁, p₁, _, b, fun h' => one_ne_zero (congrFun h' 1), hm⟩
    · by_cases hz : ω ^ 2 - kz ^ 2 * soundSpeedSq γ p ρ = 0 ∧ (kx * kz * soundSpeedSq γ p ρ : ℂ) = 0
      · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
          (B := B) (kx := kx) (kz := kz) (v := ![0, 0, 1]) hρ hω (by simp)
          (by have h' := hz.2; simp at h' ⊢; tauto) (by simp; linear_combination hz.1)
        exact ⟨ρ₁, p₁, _, b, fun h' => one_ne_zero (congrFun h' 2), hm⟩
      · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
          (B := B) (kx := kx) (kz := kz)
          (v := ![ω ^ 2 - kz ^ 2 * soundSpeedSq γ p ρ, 0, kx * kz * soundSpeedSq γ p ρ]) hρ hω
          (by simp) (by simp; linear_combination h) (by simp; ring)
        exact ⟨ρ₁, p₁, _, b, fun h' => hz ⟨congrFun h' 0, congrFun h' 2⟩, hm⟩

/-!

## C. The order of the phase speeds

-/

section

variable {a c h : ℝ}

/-- The square of the phase speed of the slow wave, where `a` and `c` are the squares of the sound
speed and the Alfvén speed and `h` is the square of the phase speed of the shear wave. -/
noncomputable def slowSpeedSq (a c h : ℝ) : ℝ := (a + c - √((a + c) ^ 2 - 4 * a * h)) / 2

/-- The square of the phase speed of the fast wave, where `a` and `c` are the squares of the sound
speed and the Alfvén speed and `h` is the square of the phase speed of the shear wave. -/
noncomputable def fastSpeedSq (a c h : ℝ) : ℝ := (a + c + √((a + c) ^ 2 - 4 * a * h)) / 2

/-- The discriminant `(a + c)² - 4 a h` in the equation for the slow and fast speeds is not negative
for `h ≤ c` and `a ≥ 0`. -/
private lemma speed_discriminant_nonneg (ha : 0 ≤ a) (hc : h ≤ c) :
    0 ≤ (a + c) ^ 2 - 4 * a * h := by
  nlinarith [sq_nonneg (a - c), mul_nonneg ha (sub_nonneg.mpr hc)]

/-- The slow and fast speeds are the solutions of the relation for the compressive waves. -/
lemma compressive_iff (ha : 0 ≤ a) (hc : h ≤ c) (x : ℝ) :
    x ^ 2 - (a + c) * x + a * h = 0 ↔ x = slowSpeedSq a c h ∨ x = fastSpeedSq a c h := by
  have hs := Real.sq_sqrt (speed_discriminant_nonneg ha hc)
  have hf : x ^ 2 - (a + c) * x + a * h =
      (x - slowSpeedSq a c h) * (x - fastSpeedSq a c h) := by
    rw [slowSpeedSq, fastSpeedSq]
    linear_combination hs / 4
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The squared phase speed of the slow wave is not negative. -/
lemma slowSpeedSq_nonneg (ha : 0 ≤ a) (hh : 0 ≤ h) (hc : h ≤ c) : 0 ≤ slowSpeedSq a c h := by
  have hs : √((a + c) ^ 2 - 4 * a * h) ≤ a + c :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg ha hh]⟩
  rw [slowSpeedSq]
  linarith

/-- The distance of `2 h` from `a + c` is at most the square root in the phase speeds. -/
private lemma abs_two_mul_sub_le (hh : 0 ≤ h) (hc : h ≤ c) :
    |2 * h - (a + c)| ≤ √((a + c) ^ 2 - 4 * a * h) :=
  Real.abs_le_sqrt (by nlinarith [mul_nonneg hh (sub_nonneg.mpr hc)])

/-- The slow wave is not faster than the shear wave. -/
lemma slowSpeedSq_le (hh : 0 ≤ h) (hc : h ≤ c) : slowSpeedSq a c h ≤ h := by
  have := (abs_le.mp (abs_two_mul_sub_le (a := a) hh hc)).1
  rw [slowSpeedSq]
  linarith

/-- The fast wave is not slower than the shear wave. -/
lemma le_fastSpeedSq (hh : 0 ≤ h) (hc : h ≤ c) : h ≤ fastSpeedSq a c h := by
  have := (abs_le.mp (abs_two_mul_sub_le (a := a) hh hc)).2
  rw [fastSpeedSq]
  linarith

/-- The shear wave has the same phase speed as one of the compressive waves exactly if `h = 0`, for
propagation perpendicular to the field, or `h = c`, for propagation along the field. -/
lemma shear_eq_compressive_iff (ha : 0 ≤ a) (hc : h ≤ c) :
    h = slowSpeedSq a c h ∨ h = fastSpeedSq a c h ↔ h = 0 ∨ h = c := by
  rw [← compressive_iff ha hc, show h ^ 2 - (a + c) * h + a * h = h * (h - c) by ring, mul_eq_zero,
    sub_eq_zero]

end

/-!

## D. Modes of zero frequency

-/

/-- The entropy mode. A perturbation of the density alone is a mode of zero frequency. -/
lemma isIdealMHDMode_entropy (ρ₁ : ℂ) : IsIdealMHDMode 𝓕 γ p ρ B kx kz 0 ρ₁ 0 0 0 := by
  constructor <;> simp

/-- For a wavevector perpendicular to the magnetic field the modes of zero frequency are the
perturbations without motion along the wavevector, without a magnetic field along the wavevector
and without a perturbation of the total pressure. -/
lemma isIdealMHDMode_zero_iff (hρ : ρ ≠ 0) (hkx : kx ≠ 0) :
    IsIdealMHDMode 𝓕 γ p ρ B kx 0 0 ρ₁ p₁ v b ↔ v 0 = 0 ∧ b 0 = 0 ∧ p₁ + B * b 2 / 𝓕.μ₀ = 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hk' : (kx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkx
  constructor
  · intro h
    have h1 := h.mass
    have h2 := h.divergence
    have h3 := h.momentum_zero
    simp only [zero_mul, Complex.ofReal_zero, add_zero, sub_zero, zero_eq_mul, mul_eq_zero, hρ',
      hk', false_or] at h1 h2 h3
    refine ⟨h1, h2, mul_left_cancel₀ hk' ?_⟩
    linear_combination -h3
  · rintro ⟨h1, h2, h3⟩
    constructor <;> simp only [zero_mul, Complex.ofReal_zero, h1, h2, mul_zero, add_zero, neg_zero,
      zero_div, sub_zero]
    linear_combination -kx * h3

end FluidDynamics
