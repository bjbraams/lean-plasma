/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Alpha.Plasma.Waves.BernsteinModes
import Alpha.Mathematics.SpecialFunctions.BesselJGaussian
/-!

# The polarization of a magnetized plasma

The charge density of gyrating particles in an electrostatic potential.

## i. Overview

In gyrokinetic theory the particles of a species with the charge `q` respond to an electrostatic
potential with the wave number `k` across the magnetic field by the gyroaveraged potential
`J₀(k v⊥ / Ω) φ`. The density of the particles at a given position, and not that of the guiding
centers, contains a second factor `J₀`. For a Maxwellian distribution with the density `n` and the
thermal energy `T` the average of `J₀²` is

`Γ₀(b) = exp (-b) I₀(b)` with `b = k² T / (m Ω²)`.

With the thermal gyroradius `ρ = √(2 T / m) / |Ω|` this is `b = k² ρ² / 2`. The polarization charge
density is `-(n q² / T) (1 - Γ₀(b)) φ`. The coefficient `1 - Γ₀` is positive for `k ≠ 0`, and for
long waves it is equal to `b` to leading order.

The potential is a sum of finitely many plane waves in the quadratic form considered here.

## ii. Key results

- `Plasma.integral_maxwellianPlane_mul_besselJZero_sq` : The Maxwellian average of `J₀²`.
- `Plasma.polarizationCoefficient` : The coefficient `(n q² / T) (1 - Γ₀(b))`.
- `Plasma.polarizationCoefficient_pos` : The coefficient is positive.
- `Plasma.sum_polarizationCoefficient_eq_zero_iff` : The quadratic form is positive definite.
- `Plasma.tendsto_one_sub_besselWeight_div` : The limit of long waves.

## iii. Table of contents

- A. The Maxwellian average
- B. The polarization coefficient
- C. Long waves

## iv. References

* A. J. Brizard and T. S. Hahm, Foundations of nonlinear gyrokinetic theory.
  [ref: brizard_hahm_2007]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open MeasureTheory Filter Topology

/-!

## A. The Maxwellian average

-/

variable {n m T Ω q : ℝ}

/-- The gyroaverage parameter `b = k² T / (m Ω²)` for the wave number `k` across the magnetic field,
the thermal energy `T`, the mass `m` and the gyrofrequency `Ω`. -/
noncomputable def gyroaverageParameter (m T Ω k : ℝ) : ℝ := k ^ 2 * T / (m * Ω ^ 2)

/-- The parameter is `k² ρ² / 2` with the thermal gyroradius `ρ = √(2 T / m) / |Ω|`. -/
lemma gyroaverageParameter_eq (hm : 0 < m) (hT : 0 < T) (Ω k : ℝ) :
    gyroaverageParameter m T Ω k = k ^ 2 * (√(2 * T / m) / |Ω|) ^ 2 / 2 := by
  rw [gyroaverageParameter, div_pow, Real.sq_sqrt (by positivity), sq_abs]
  field_simp

/-- The average of `J₀(k v⊥ / Ω)²` over a Maxwellian distribution is `exp (-b) I₀(b)`. -/
lemma integral_maxwellianPlane_mul_besselJZero_sq (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0)
    (n k : ℝ) :
    ∫ v : ℝ × ℝ, maxwellianPlane n m T v *
      Real.besselJZero (k * √(v.1 ^ 2 + v.2 ^ 2) / Ω) ^ 2 =
        n * besselWeight (gyroaverageParameter m T Ω k) 0 := by
  have h := Real.integral_gaussian_mul_besselJZero_sq (β := m / (2 * T)) (by positivity) (k / Ω)
  have hb : (k / Ω) ^ 2 / (2 * (m / (2 * T))) = gyroaverageParameter m T Ω k := by
    rw [gyroaverageParameter]
    field_simp
  rw [← hb, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  have h1 : k * √(v.1 ^ 2 + v.2 ^ 2) / Ω = k / Ω * √(v.1 ^ 2 + v.2 ^ 2) := by ring
  have h2 : m / (2 * T) / Real.pi = m / (2 * Real.pi * T) := by field_simp
  rw [maxwellianPlane, h1, h2]
  ring

/-!

## B. The polarization coefficient

-/

/-- The coefficient `(n q² / T) (1 - exp (-b) I₀(b))` of the polarization charge density. -/
noncomputable def polarizationCoefficient (q n T b : ℝ) : ℝ :=
  n * q ^ 2 / T * (1 - besselWeight b 0)

/-- The polarization coefficient is the Maxwellian average of `(q² / T) (1 - J₀²)`. It is the
difference of the response in thermal equilibrium and the response of the guiding centers. -/
lemma integral_maxwellianPlane_mul_one_sub_sq (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0)
    (q n k : ℝ) :
    ∫ v : ℝ × ℝ, q ^ 2 / T * (maxwellianPlane n m T v *
      (1 - Real.besselJZero (k * √(v.1 ^ 2 + v.2 ^ 2) / Ω) ^ 2)) =
        polarizationCoefficient q n T (gyroaverageParameter m T Ω k) := by
  have h0 := integral_maxwellianPlane_mul_besselJZero_sq hm hT hΩ n 0
  have hk := integral_maxwellianPlane_mul_besselJZero_sq hm hT hΩ n k
  have hw : besselWeight (gyroaverageParameter m T Ω 0) 0 = 1 := by
    simp [gyroaverageParameter, besselWeight_def, Real.besselI_zero]
  simp only [zero_mul, zero_div, Real.besselJZero_zero, one_pow, mul_one, hw] at h0
  have hM : Integrable (maxwellianPlane n m T) := by
    have h1 := Real.integrable_gaussian_plane (β := m / (2 * T)) (by positivity)
    exact h1.const_mul (n * (m / (2 * Real.pi * T)))
  have hJ : Integrable fun v : ℝ × ℝ => maxwellianPlane n m T v *
      Real.besselJZero (k * √(v.1 ^ 2 + v.2 ^ 2) / Ω) ^ 2 := by
    refine (hM.bdd_mul (c := 1) (f := fun v : ℝ × ℝ =>
      Real.besselJZero (k * √(v.1 ^ 2 + v.2 ^ 2) / Ω) ^ 2)
      ((Real.continuous_besselJZero.comp (by fun_prop)).pow 2).aestronglyMeasurable
      (.of_forall fun v => ?_)).congr (.of_forall fun v => mul_comm _ _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Real.besselJZero_sq_le_one _
  simp only [mul_sub, mul_one]
  rw [integral_sub (hM.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul, h0,
    hk, polarizationCoefficient]
  ring

/-- The polarization coefficient is positive for waves with `k ≠ 0`. -/
lemma polarizationCoefficient_pos (hn : 0 < n) (hq : q ≠ 0) (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0)
    {k : ℝ} (hk : k ≠ 0) :
    0 < polarizationCoefficient q n T (gyroaverageParameter m T Ω k) := by
  have h1 : 0 < gyroaverageParameter m T Ω k := by
    rw [gyroaverageParameter]
    positivity
  exact mul_pos (by positivity) (sub_pos.mpr (besselWeight_zero_lt_one h1))

/-- The quadratic form of the polarization is positive definite. If the potential is the sum of
plane waves with the wave numbers `k j ≠ 0` and the amplitudes `φ j`, the form vanishes only for the
potential zero. -/
lemma sum_polarizationCoefficient_eq_zero_iff {ι : Type*} (S : Finset ι) (hn : 0 < n)
    (hq : q ≠ 0) (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) {k : ι → ℝ} (hk : ∀ j ∈ S, k j ≠ 0)
    (φ : ι → ℂ) :
    0 ≤ ∑ j ∈ S, polarizationCoefficient q n T (gyroaverageParameter m T Ω (k j)) * ‖φ j‖ ^ 2 ∧
      (∑ j ∈ S, polarizationCoefficient q n T (gyroaverageParameter m T Ω (k j)) * ‖φ j‖ ^ 2 = 0 ↔
        ∀ j ∈ S, φ j = 0) := by
  have h1 (j : ι) (hj : j ∈ S) := polarizationCoefficient_pos hn hq hm hT hΩ (hk j hj)
  have h2 (j : ι) (hj : j ∈ S) :
      0 ≤ polarizationCoefficient q n T (gyroaverageParameter m T Ω (k j)) * ‖φ j‖ ^ 2 :=
    mul_nonneg (h1 j hj).le (sq_nonneg _)
  refine ⟨Finset.sum_nonneg h2, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg h2]
  refine forall₂_congr fun j hj => ?_
  simp [(h1 j hj).ne']

/-!

## C. Long waves

-/

/-- For long waves `1 - exp (-b) I₀(b)` is equal to `b` to leading order. The polarization charge
density is then `-(n m / B²) k² φ`, which does not depend on the temperature. -/
lemma tendsto_one_sub_besselWeight_div :
    Tendsto (fun b : ℝ => (1 - besselWeight b 0) / b) (𝓝[>] 0) (𝓝 1) := by
  set c : ℤ → ℂ := fun n => if n = 0 then 0 else 1 with hc
  have h := tendsto_tsum_besselWeight_div (c := c) (C := 1)
    (fun n => by rw [hc]; dsimp only; split_ifs <;> simp) (by simp [hc])
  have h1 : (c 1 + c (-1)) / 2 = ((1 : ℝ) : ℂ) := by
    simp [hc]
  rw [h1] at h
  have h2 (b : ℝ) : ∑' n, (besselWeight b n / b : ℝ) * c n =
      (((1 - besselWeight b 0) / b : ℝ) : ℂ) := by
    have h3 := ((hasSum_besselWeight b).div_const b).sub (hasSum_ite_eq 0 (besselWeight b 0 / b))
    rw [← sub_div] at h3
    rw [← (Complex.hasSum_ofReal.mpr h3).tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hc, hn]
    · simp [hc, hn]
  simp only [h2] at h
  exact ((Complex.continuous_re.tendsto _).comp h).congr fun b => Complex.ofReal_re _

end Plasma
