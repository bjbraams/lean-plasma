/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Plasma.Species.PlasmaFrequency
import Mathlib.MeasureTheory.Integral.Gamma
/-!

# Debye shielding

The potential of a charge in a plasma decays over the Debye length.

## i. Overview

A charge in a plasma attracts particles of opposite charge and repels the others, and its potential
is screened. A species with density `n`, charge `q` and temperature `T` in equilibrium in the
potential `φ` has the density `n exp (-q φ / (k_B T))`. For a small potential the charge density of
a neutral plasma responds as `-ε₀ k_D² φ`, with the Debye wavenumber given by
`k_D² = ∑ n q² / (ε₀ k_B T)`. The potential of a point charge `Q` is then
`Q exp (-k_D r) / (4 π ε₀ r)`, and the charge induced in the plasma is `-Q`.

The linear response is accurate where `|q φ|` is small compared with `k_B T`. This fails close to
a point charge, where the potential is unbounded.

The number of particles in a cube with side equal to the Debye length is large if and only if the
Coulomb energy of neighbouring particles is small compared with the temperature.

## ii. Key results

- `Plasma.debyeWavenumberSq` : The squared Debye wavenumber of a plasma.
- `Plasma.abs_boltzmannChargeDensity_add_le` : The error of the linear response.
- `Plasma.screenedPotential` : The screened potential of a point charge.
- `Plasma.screenedPotential_radial_equation` : It satisfies the linear shielding equation.
- `Plasma.integral_inducedCharge` : The total induced charge is the opposite of the point charge.
- `Plasma.Species.debyeNumber_sq_mul_coupling_cube` : The relation between the number of particles
  in a Debye cube and the coupling parameter.

## iii. Table of contents

- A. The linear response
- B. The screened potential
- C. The induced charge
- D. The coupling parameter
- E. The Coulomb logarithm

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on Debye
  shielding. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 28, for the Debye length
  in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism MeasureTheory Filter Topology

/-!

## A. The linear response

-/

section LinearResponse

variable {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : ι → Species)
  (n : ι → ℝ) (T : ι → Temperature)

/-- The squared Debye wavenumber `∑ n q² / (ε₀ k_B T)` of the species that respond to the
potential. -/
noncomputable def debyeWavenumberSq : ℝ :=
  ∑ i, n i * (s i).charge ^ 2 / (𝓕.ε₀ * (kB * T i))

/-- The charge density `∑ q n exp (-q φ / (k_B T))` of species in equilibrium in a potential. -/
noncomputable def boltzmannChargeDensity (φ : ℝ) : ℝ :=
  ∑ i, (s i).charge * n i * Real.exp (-((s i).charge * φ / (kB * T i)))

variable {n} in
/-- The squared Debye wavenumber is not negative. -/
lemma debyeWavenumberSq_nonneg (hn : ∀ i, 0 ≤ n i) : 0 ≤ debyeWavenumberSq 𝓕 kB s n T :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hn i) (sq_nonneg _))
    (mul_nonneg 𝓕.ε₀_nonneg (mul_nonneg kB.val_nonneg (T i).val.2))

/-- For one species the squared Debye wavenumber is the inverse square of the Debye length. -/
lemma debyeWavenumberSq_unique (s : Species) (T : Temperature) {n : ℝ} (hn : 0 ≤ n) :
    debyeWavenumberSq 𝓕 kB (fun _ : Unit => s) (fun _ => n) (fun _ => T) =
      (s.debyeLength 𝓕 kB T n ^ 2)⁻¹ := by
  have hT : 0 ≤ (kB : ℝ) * T := mul_nonneg kB.val_nonneg T.val.2
  have hε := 𝓕.ε₀_nonneg
  rw [Species.debyeLength, Real.sq_sqrt (by positivity), inv_div]
  simp [debyeWavenumberSq]

variable {𝓕 kB s n T} in
/-- In a neutral plasma the charge density differs from the linear response `-ε₀ k_D² φ` by at most
`∑ |q| n (q φ / (k_B T))²`, if `|q φ| ≤ k_B T` for every species. -/
lemma abs_boltzmannChargeDensity_add_le (hn : ∀ i, 0 ≤ n i)
    (hneutral : ∑ i, (s i).charge * n i = 0) {φ : ℝ}
    (hφ : ∀ i, |(s i).charge * φ / (kB * T i)| ≤ 1) :
    |boltzmannChargeDensity kB s n T φ + 𝓕.ε₀ * debyeWavenumberSq 𝓕 kB s n T * φ| ≤
      ∑ i, |(s i).charge| * n i * ((s i).charge * φ / (kB * T i)) ^ 2 := by
  have hε := 𝓕.ε₀_ne_zero
  have hsum : boltzmannChargeDensity kB s n T φ + 𝓕.ε₀ * debyeWavenumberSq 𝓕 kB s n T * φ =
      ∑ i, (s i).charge * n i * (Real.exp (-((s i).charge * φ / (kB * T i))) - 1 -
        -((s i).charge * φ / (kB * T i))) := by
    have h0 : boltzmannChargeDensity kB s n T φ =
        boltzmannChargeDensity kB s n T φ - ∑ i, (s i).charge * n i := by rw [hneutral, sub_zero]
    rw [h0, boltzmannChargeDensity, debyeWavenumberSq, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 𝓕.ε₀ * (n i * (s i).charge ^ 2 / (𝓕.ε₀ * (kB * T i))) * φ =
        (s i).charge * n i * ((s i).charge * φ / (kB * T i)) := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hε]
      ring
    rw [h1]
    ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hn i)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (hn i))
  have h := Real.abs_exp_sub_one_sub_id_le (x := -((s i).charge * φ / (kB * T i)))
    (by rw [abs_neg]; exact hφ i)
  rwa [neg_sq] at h

end LinearResponse

/-!

## B. The screened potential

-/

/-- The potential `Q exp (-k r) / (4 π ε₀ r)` at distance `r` from a point charge `Q` in a plasma
with Debye wavenumber `k`. -/
noncomputable def screenedPotential (𝓕 : FreeSpace) (Q k r : ℝ) : ℝ :=
  Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀ * r)

/-- The derivative of the screened potential with respect to the distance. -/
noncomputable def screenedPotentialDeriv (𝓕 : FreeSpace) (Q k r : ℝ) : ℝ :=
  -(k + r⁻¹) * screenedPotential 𝓕 Q k r

variable {𝓕 : FreeSpace} {Q k r : ℝ}

/-- The first derivative of the screened potential. -/
lemma hasDerivAt_screenedPotential (hr : r ≠ 0) :
    HasDerivAt (screenedPotential 𝓕 Q k) (screenedPotentialDeriv 𝓕 Q k r) r := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have h1 : HasDerivAt (fun r => Real.exp (-(k * r))) (Real.exp (-(k * r)) * -(k * 1)) r :=
    (((hasDerivAt_id r).const_mul k).neg).exp
  have h := (h1.const_mul Q).div ((hasDerivAt_id r).const_mul (4 * Real.pi * 𝓕.ε₀))
    (mul_ne_zero (by positivity) hr)
  refine h.congr_deriv ?_
  simp only [screenedPotentialDeriv, screenedPotential, id]
  field_simp
  ring

/-- Away from the point charge the screened potential satisfies the equation
`φ'' + (2 / r) φ' = k² φ`, whose left side is the Laplacian of a function of the distance. -/
lemma screenedPotential_radial_equation (hr : r ≠ 0) :
    HasDerivAt (screenedPotentialDeriv 𝓕 Q k)
      (k ^ 2 * screenedPotential 𝓕 Q k r - 2 / r * screenedPotentialDeriv 𝓕 Q k r) r := by
  have h := (((hasDerivAt_inv hr).const_add k).neg).mul (hasDerivAt_screenedPotential (𝓕 := 𝓕)
    (Q := Q) (k := k) hr)
  refine h.congr_deriv ?_
  simp only [screenedPotentialDeriv, Pi.neg_apply]
  field_simp
  ring

/-- Without a plasma the screened potential is the Coulomb potential. -/
@[simp]
lemma screenedPotential_zero_wavenumber : screenedPotential 𝓕 Q 0 r =
    Q / (4 * Real.pi * 𝓕.ε₀ * r) := by simp [screenedPotential]

/-- The potential of a positive charge is unbounded near the charge, so that the linear response
fails there. -/
lemma tendsto_screenedPotential_atTop (hQ : 0 < Q) :
    Tendsto (screenedPotential 𝓕 Q k) (𝓝[>] 0) atTop := by
  have hε := 𝓕.ε₀_pos
  have hc : Tendsto (fun r => Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀)) (𝓝[>] 0)
      (𝓝 (Q / (4 * Real.pi * 𝓕.ε₀))) := by
    have h : Continuous fun r => Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hc.pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero).congr fun r => ?_
  rw [screenedPotential, ← div_div (Q * Real.exp (-(k * r))) (4 * Real.pi * 𝓕.ε₀) r,
    div_eq_mul_inv _ r]

/-!

## C. The induced charge

-/

/-- The charge with density `-ε₀ k² φ` induced around a point charge `Q` adds up to `-Q`. -/
lemma integral_inducedCharge (hk : 0 < k) :
    ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * (-(𝓕.ε₀ * k ^ 2) * screenedPotential 𝓕 Q k r) =
      -Q := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have hint : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(k * r)) = 1 / k ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := k) two_pos hk
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h
    norm_num at h
    rw [one_div, ← h]
  have hpt (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      4 * Real.pi * r ^ 2 * (-(𝓕.ε₀ * k ^ 2) * screenedPotential 𝓕 Q k r) =
        -Q * k ^ 2 * (r * Real.exp (-(k * r))) := by
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    rw [screenedPotential]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hint]
  field_simp

/-!

## D. The coupling parameter

-/

namespace Species

variable (𝓕 : FreeSpace) (kB : BoltzmannConstant) (s : Species) (T : Temperature)

/-- The number `n λ_D³` of particles in a cube with side equal to the Debye length. -/
noncomputable def debyeNumber (n : ℝ) : ℝ := n * s.debyeLength 𝓕 kB T n ^ 3

/-- The ratio of the Coulomb energy of two particles at distance `d` to the thermal energy
`k_B T`. -/
noncomputable def coulombCoupling (d : ℝ) : ℝ :=
  s.charge ^ 2 / (4 * Real.pi * 𝓕.ε₀ * d) / (kB * T)

/-- For particles with mean distance `d`, that is at density `1 / d³`, the product of the squared
number of particles in a Debye cube and the cube of `4 π` times the coupling parameter is one. The
number of particles is therefore large if and only if the coupling is weak. -/
lemma debyeNumber_sq_mul_coupling_cube {d : ℝ} (hd : 0 < d) (hq : s.charge ≠ 0)
    (hT : 0 < (T : ℝ)) :
    s.debyeNumber 𝓕 kB T (d ^ 3)⁻¹ ^ 2 * (4 * Real.pi * s.coulombCoupling 𝓕 kB T d) ^ 3 = 1 := by
  have hε := 𝓕.ε₀_pos
  have hπ := Real.pi_ne_zero
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hl : s.debyeLength 𝓕 kB T (d ^ 3)⁻¹ ^ 2 =
      𝓕.ε₀ * (kB * T) / ((d ^ 3)⁻¹ * s.charge ^ 2) := Real.sq_sqrt (by positivity)
  have hN : s.debyeNumber 𝓕 kB T (d ^ 3)⁻¹ ^ 2 =
      (d ^ 3)⁻¹ ^ 2 * (s.debyeLength 𝓕 kB T (d ^ 3)⁻¹ ^ 2) ^ 3 := by
    rw [debyeNumber]
    ring
  rw [hN, hl, coulombCoupling]
  generalize (kB : ℝ) * T = τ at hkT
  field_simp

end Species

/-!

## E. The Coulomb logarithm

-/

/-- The range of impact parameters that contribute to Coulomb collisions, from `bMin` to `bMax`. -/
structure CoulombCutoff where
  /-- The smallest impact parameter. -/
  bMin : ℝ
  /-- The largest impact parameter. -/
  bMax : ℝ
  /-- The smallest impact parameter is positive. -/
  bMin_pos : 0 < bMin
  /-- The smallest impact parameter is less than the largest. -/
  bMin_lt_bMax : bMin < bMax

/-- The Coulomb logarithm `log (bMax / bMin)`. -/
noncomputable def CoulombCutoff.coulombLog (b : CoulombCutoff) : ℝ := Real.log (b.bMax / b.bMin)

/-- The Coulomb logarithm is positive. -/
lemma CoulombCutoff.coulombLog_pos (b : CoulombCutoff) : 0 < b.coulombLog :=
  Real.log_pos ((one_lt_div b.bMin_pos).mpr b.bMin_lt_bMax)

end Plasma
