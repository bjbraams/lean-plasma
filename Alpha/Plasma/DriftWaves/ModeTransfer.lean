/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.HasegawaMimaTruncation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!

# The transfer of energy between modes

Energy goes to larger and to smaller scales together, as in a flow in two dimensions.

## i. Overview

The Hasegawa–Mima equation, truncated to a finite set of Fourier modes, conserves the energy and the
enstrophy. Each is a sum over the modes, and the enstrophy of a mode with the energy `E` is `a E`,
where `a = σ + k² + l²` for the wave numbers `k` and `l`. The same holds, with `a = k² + l²`, for an
incompressible flow in two dimensions. This module proves the sums and applies two general
inequalities to the energies of the modes of a solution.

Three modes with `a < b < c` exchange the energies `δ₁`, `δ₂` and `δ₃`. The two conditions

`δ₁ + δ₂ + δ₃ = 0` and `a δ₁ + b δ₂ + c δ₃ = 0`

determine the ratios. The mode in the middle gives energy to both other modes or takes energy from
both. The fraction `(c - b) / (c - a)` of its energy goes to the mode with the longest wave and the
rest to the mode with the shortest wave. The energies are not negative, and this bounds each
transfer.

For any number of modes the energy of the modes with `a ≥ A` is at most the enstrophy divided by
`A`. These are restrictions on the possible transfers. They do not show that there is a cascade,
which depends on the spectrum, the sources and the dissipation.

## ii. Key results

- `Plasma.threeMode_transfer` : The ratios of the transfers.
- `Plasma.threeMode_gain_le` : The bounds for the gain of the outer modes.
- `Plasma.threeMode_middle_gain_le` : The bound for the gain of the middle mode.
- `Plasma.sum_energy_le_enstrophy_div` : The bound for the energy of the short waves.
- `Plasma.modeEnergy` : The energy of a Fourier mode of the potential.
- `Plasma.hasegawaMimaEnergy_eq_sum`, `Plasma.hasegawaMimaEnstrophy_eq_sum` : The energy and the
  enstrophy as sums over the modes.
- `Plasma.IsTruncatedHasegawaMima.sum_modeEnergy_le` : The bound for the short waves of a solution.
- `Plasma.IsTruncatedHasegawaMima.modeShellEnergy_gain_le` : The bounds for a solution with three
  values of `a`.

## iii. Table of contents

- A. Three modes
- B. Any number of modes
- C. The modes of the truncated equation

## iv. References

* R. Fjørtoft, On the changes in the spectral distribution of kinetic energy for twodimensional,
  nondivergent flow, Tellus 5 (1953) 225–230. [ref: fjortoft_1953]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

variable {a b c : ℝ}

/-!

## A. Three modes

-/

/-- The changes of the energies of three modes that conserve the energy and the enstrophy. The outer
modes take fixed positive fractions of the energy that the middle mode loses. -/
lemma threeMode_transfer {δ₁ δ₂ δ₃ : ℝ} (hac : a ≠ c) :
    (δ₁ + δ₂ + δ₃ = 0 ∧ a * δ₁ + b * δ₂ + c * δ₃ = 0) ↔
      δ₁ = (c - b) / (c - a) * -δ₂ ∧ δ₃ = (b - a) / (c - a) * -δ₂ := by
  have h : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp
      linear_combination c * h1 - h2
    · field_simp
      linear_combination h2 - a * h1
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- The enstrophy that the middle mode loses goes to the outer modes in the ratio
`a (c - b) : c (b - a)`. -/
lemma threeMode_enstrophy_ratio {δ₁ δ₂ δ₃ : ℝ} (hac : a ≠ c) (h : δ₁ + δ₂ + δ₃ = 0)
    (h' : a * δ₁ + b * δ₂ + c * δ₃ = 0) :
    c * (b - a) * (a * δ₁) = a * (c - b) * (c * δ₃) := by
  obtain ⟨h1, h2⟩ := (threeMode_transfer hac).mp ⟨h, h'⟩
  rw [h1, h2]
  ring

/-- The energy that an outer mode gains is at most a fixed fraction of the initial energy of the
middle mode. Here `E` and `E'` are the energies before and after the transfer. -/
lemma threeMode_gain_le {E₁ E₂ E₃ E₁' E₂' E₃' : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (hE₂' : 0 ≤ E₂') (h : E₁' + E₂' + E₃' = E₁ + E₂ + E₃)
    (h' : a * E₁' + b * E₂' + c * E₃' = a * E₁ + b * E₂ + c * E₃) :
    E₁' - E₁ ≤ (c - b) / (c - a) * E₂ ∧ E₃' - E₃ ≤ (b - a) / (c - a) * E₂ := by
  obtain ⟨h1, h2⟩ := (threeMode_transfer (b := b) (δ₁ := E₁' - E₁) (δ₂ := E₂' - E₂)
    (δ₃ := E₃' - E₃) hac.ne).mp ⟨by linarith, by linarith⟩
  have h3 : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) (by linarith)
  rw [h1, h2]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) h3, mul_le_mul_of_nonneg_left (by linarith) h4⟩

/-- The energy that the middle mode gains is limited by the initial energy of each outer mode. -/
lemma threeMode_middle_gain_le {E₁ E₂ E₃ E₁' E₂' E₃' : ℝ} (hab : a < b) (hbc : b < c)
    (hE₁' : 0 ≤ E₁') (hE₃' : 0 ≤ E₃') (h : E₁' + E₂' + E₃' = E₁ + E₂ + E₃)
    (h' : a * E₁' + b * E₂' + c * E₃' = a * E₁ + b * E₂ + c * E₃) :
    E₂' - E₂ ≤ min ((c - a) / (c - b) * E₁) ((c - a) / (b - a) * E₃) := by
  have hac := hab.trans hbc
  obtain ⟨h1, h2⟩ := (threeMode_transfer (b := b) (δ₁ := E₁' - E₁) (δ₂ := E₂' - E₂)
    (δ₃ := E₃' - E₃) hac.ne).mp ⟨by linarith, by linarith⟩
  have h3 : 0 < c - b := by linarith
  have h4 : 0 < b - a := by linarith
  have h5 : 0 < c - a := by linarith
  refine le_min ?_ ?_
  · have h6 : E₂' - E₂ = (c - a) / (c - b) * (E₁ - E₁') := by
      have : E₁ - E₁' = (c - b) / (c - a) * (E₂' - E₂) := by linarith
      rw [this]
      field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h6 : E₂' - E₂ = (c - a) / (b - a) * (E₃ - E₃') := by
      have : E₃ - E₃' = (b - a) / (c - a) * (E₂' - E₂) := by linarith
      rw [this]
      field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-!

## B. Any number of modes

-/

/-- The energy of the modes with `a ≥ A` is at most the total enstrophy divided by `A`. Here `E i`
and `a i E i` are the energy and the enstrophy of a mode. -/
lemma sum_energy_le_enstrophy_div {ι : Type*} (s : Finset ι) {E a : ι → ℝ} {A : ℝ} (hA : 0 < A)
    (hE : ∀ i ∈ s, 0 ≤ E i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s with A ≤ a i, E i ≤ (∑ i ∈ s, a i * E i) / A := by
  rw [le_div_iff₀ hA, Finset.sum_mul]
  calc ∑ i ∈ s with A ≤ a i, E i * A ≤ ∑ i ∈ s with A ≤ a i, a i * E i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hi.2 (hE i hi.1)
    _ ≤ ∑ i ∈ s, a i * E i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => mul_nonneg (ha i hi) (hE i hi)

/-!

## C. The modes of the truncated equation

-/

open PeriodicPlane

variable {σ κ : ℝ} {φ : PeriodicPlane} {Λ : Finset (ℤ × ℤ)}

/-- The ratio `σ + k² + l²` of the enstrophy and the energy of the mode with the wave numbers
`p = (k, l)`. -/
def modeRatio (σ : ℝ) (p : ℤ × ℤ) : ℝ := σ + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

/-- The energy of the Fourier mode of `φ` with the wave numbers `p` at the time `t`. The modes `p`
and
`-p` belong to the same wave, and each has half of its energy. -/
noncomputable def modeEnergy (σ : ℝ) (φ : PeriodicPlane) (p : ℤ × ℤ) (t : ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * (modeRatio σ p *
    (integral t (φ * cosWave p) ^ 2 + integral t (φ * sinWave p) ^ 2)) / 2

/-- The ratio of enstrophy and energy is not negative for `σ ≥ 0`. -/
lemma modeRatio_nonneg (hσ : 0 ≤ σ) (p : ℤ × ℤ) : 0 ≤ modeRatio σ p := by
  unfold modeRatio
  positivity

/-- The energy of a mode is not negative for `σ ≥ 0`. -/
lemma modeEnergy_nonneg (hσ : 0 ≤ σ) (φ : PeriodicPlane) (p : ℤ × ℤ) (t : ℝ) :
    0 ≤ modeEnergy σ φ p t := by
  have := modeRatio_nonneg hσ p
  unfold modeEnergy
  positivity

/-- The cosine coefficient of the generalized vorticity. -/
lemma integral_generalizedVorticity_mul_cosWave (σ : ℝ) (φ : PeriodicPlane) (p : ℤ × ℤ) (t : ℝ) :
    integral t (generalizedVorticity σ φ * cosWave p) =
      -(modeRatio σ p * integral t (φ * cosWave p)) := by
  have h : generalizedVorticity σ φ * cosWave p = (-modeRatio σ p) • (φ * cosWave p) +
      dx (dx φ * cosWave p + (p.1 : ℝ) • (φ * sinWave p)) +
        dy (dy φ * cosWave p + (p.2 : ℝ) • (φ * sinWave p)) := by
    simp only [generalizedVorticity, laplacian, map_add, Derivation.map_smul, dx_mul, dy_mul,
      dx_cosWave, dx_sinWave, dy_cosWave, dy_sinWave, modeRatio]
    simp only [Algebra.smul_def, map_neg, map_add, map_pow]
    ring
  rw [h, map_add, map_add, integral_dx, integral_dy, map_smul, smul_eq_mul]
  ring

/-- The sine coefficient of the generalized vorticity. -/
lemma integral_generalizedVorticity_mul_sinWave (σ : ℝ) (φ : PeriodicPlane) (p : ℤ × ℤ) (t : ℝ) :
    integral t (generalizedVorticity σ φ * sinWave p) =
      -(modeRatio σ p * integral t (φ * sinWave p)) := by
  have h : generalizedVorticity σ φ * sinWave p = (-modeRatio σ p) • (φ * sinWave p) +
      dx (dx φ * sinWave p - (p.1 : ℝ) • (φ * cosWave p)) +
        dy (dy φ * sinWave p - (p.2 : ℝ) • (φ * cosWave p)) := by
    simp only [generalizedVorticity, laplacian, map_sub, Derivation.map_smul, dx_mul, dy_mul,
      dx_cosWave, dx_sinWave, dy_cosWave, dy_sinWave, modeRatio]
    simp only [Algebra.smul_def, map_neg, map_add, map_pow]
    ring
  rw [h, map_add, map_add, integral_dx, integral_dy, map_smul, smul_eq_mul]
  ring

/-- The energy of a potential with modes in `Λ` is the sum of the energies of the modes. -/
lemma hasegawaMimaEnergy_eq_sum (σ : ℝ) (hφ : truncation Λ φ = φ) (t : ℝ) :
    hasegawaMimaEnergy σ φ t = ∑ p ∈ Λ, modeEnergy σ φ p t := by
  have h1 : dx φ * dx φ + dy φ * dy φ + σ • (φ * φ) =
      -(generalizedVorticity σ φ * φ) + dx (φ * dx φ) + dy (φ * dy φ) := by
    simp only [generalizedVorticity, laplacian, dx_mul, dy_mul]
    simp only [Algebra.smul_def]
    ring
  have h2 := integral_mul_truncation_eq Λ (generalizedVorticity σ φ) φ t
  rw [hφ] at h2
  rw [hasegawaMimaEnergy, h1, map_add, map_add, integral_dx, integral_dy, map_neg, h2,
    add_zero, add_zero, ← mul_neg, mul_div_assoc, ← Finset.sum_neg_distrib, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_generalizedVorticity_mul_cosWave, integral_generalizedVorticity_mul_sinWave,
    modeEnergy]
  ring

/-- The enstrophy of a potential with modes in `Λ` is the sum of the energies of the modes with the
weights `σ + k² + l²`. -/
lemma hasegawaMimaEnstrophy_eq_sum (σ : ℝ) (hφ : truncation Λ φ = φ) (t : ℝ) :
    hasegawaMimaEnstrophy σ φ t = ∑ p ∈ Λ, modeRatio σ p * modeEnergy σ φ p t := by
  have hw : truncation Λ (generalizedVorticity σ φ) = generalizedVorticity σ φ := by
    rw [generalizedVorticity, map_sub, truncation_laplacian, map_smul, hφ]
  have h2 := integral_mul_truncation_eq Λ (generalizedVorticity σ φ) (generalizedVorticity σ φ) t
  rw [hw] at h2
  rw [hasegawaMimaEnstrophy, h2, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_generalizedVorticity_mul_cosWave, integral_generalizedVorticity_mul_sinWave,
    modeEnergy]
  ring

namespace IsTruncatedHasegawaMima

/-- The energy of the modes with `σ + k² + l² ≥ A` of a solution is at every time at most the
initial enstrophy divided by `A`. -/
lemma sum_modeEnergy_le (h : IsTruncatedHasegawaMima Λ σ κ φ) (hσ : 0 ≤ σ) {A : ℝ} (hA : 0 < A)
    (t : ℝ) : ∑ p ∈ Λ with A ≤ modeRatio σ p, modeEnergy σ φ p t ≤
      hasegawaMimaEnstrophy σ φ 0 / A := by
  rw [h.enstrophy_eq 0 t, hasegawaMimaEnstrophy_eq_sum σ h.truncation_eq]
  exact sum_energy_le_enstrophy_div Λ hA (fun p _ => modeEnergy_nonneg hσ φ p t)
    fun p _ => modeRatio_nonneg hσ p

/-- The energy of the modes in `Λ` with `σ + k² + l² = a`. -/
noncomputable def _root_.Plasma.modeShellEnergy (Λ : Finset (ℤ × ℤ)) (σ : ℝ) (φ : PeriodicPlane)
    (a t : ℝ) : ℝ := ∑ p ∈ Λ with modeRatio σ p = a, modeEnergy σ φ p t

/-- A sum over modes with three values of `σ + k² + l²` is the sum over the three shells. -/
private lemma sum_eq_shells (hab : a < b) (hbc : b < c)
    (hΛ : ∀ p ∈ Λ, modeRatio σ p = a ∨ modeRatio σ p = b ∨ modeRatio σ p = c) (g : ℝ → ℝ) (t : ℝ) :
    ∑ p ∈ Λ, g (modeRatio σ p) * modeEnergy σ φ p t = g a * modeShellEnergy Λ σ φ a t +
      g b * modeShellEnergy Λ σ φ b t + g c * modeShellEnergy Λ σ φ c t := by
  simp only [modeShellEnergy, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hac := hab.trans hbc
  rcases hΛ p hp with h | h | h
  · simp [h, hab.ne, hac.ne]
  · simp [h, hab.ne', hbc.ne]
  · simp [h, hac.ne', hbc.ne']

/-- Let the modes of a solution have the three values `a < b < c` of `σ + k² + l²`. Between the
times
`t` and `t'` the outer shells gain at most the fractions `(c - b) / (c - a)` and `(b - a) / (c - a)`
of the energy of the middle shell. -/
lemma modeShellEnergy_gain_le (h : IsTruncatedHasegawaMima Λ σ κ φ) (hσ : 0 ≤ σ) (hab : a < b)
    (hbc : b < c) (hΛ : ∀ p ∈ Λ, modeRatio σ p = a ∨ modeRatio σ p = b ∨ modeRatio σ p = c)
    (t t' : ℝ) :
    modeShellEnergy Λ σ φ a t' - modeShellEnergy Λ σ φ a t ≤
        (c - b) / (c - a) * modeShellEnergy Λ σ φ b t ∧
      modeShellEnergy Λ σ φ c t' - modeShellEnergy Λ σ φ c t ≤
        (b - a) / (c - a) * modeShellEnergy Λ σ φ b t := by
  have h1 (s : ℝ) := sum_eq_shells (φ := φ) hab hbc hΛ (fun _ => 1) s
  have h2 (s : ℝ) := sum_eq_shells (φ := φ) hab hbc hΛ (fun a => a) s
  simp only [one_mul] at h1
  have h3 := h.energy_eq t' t
  have h4 := h.enstrophy_eq t' t
  rw [hasegawaMimaEnergy_eq_sum σ h.truncation_eq, hasegawaMimaEnergy_eq_sum σ h.truncation_eq,
    h1, h1] at h3
  rw [hasegawaMimaEnstrophy_eq_sum σ h.truncation_eq,
    hasegawaMimaEnstrophy_eq_sum σ h.truncation_eq, h2, h2] at h4
  exact threeMode_gain_le hab.le hbc.le (hab.trans hbc)
    (Finset.sum_nonneg fun p _ => modeEnergy_nonneg hσ φ p t') h3 h4

end IsTruncatedHasegawaMima

end Plasma
