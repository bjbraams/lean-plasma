/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.KineticEquation.TrappedParticles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# Equilibrium in a sinusoidal potential

The trapped electrons that sustain a given periodic potential.

## i. Overview

This module constructs a stationary electron distribution in the periodic potential
`φ = ψ (1 + cos (k x)) / 2`, with a uniform neutralizing background of ions. Lengths are in units of
the Debye length and velocities in units of the product of the Debye length and the plasma
frequency, and the electron density is in units of the ion density. Poisson's equation is then
`φ'' = n - 1`. The potential energy of an electron is `-φ`.

The passing electrons have a constant distribution function up to an energy `W`. The distribution
function of the trapped electrons follows from the density by inversion of an Abel transform. It
agrees with that of the passing electrons at the separatrix and decreases towards the bottom of the
well. It is negative there if the potential is too large. For `W = ψ` there is an equilibrium if and
only if `(16 - π) k² ψ ≤ 2 π`.

## ii. Key results

- `Plasma.integral_sinusoidalWell` : The density of the electrons.
- `Plasma.sinusoidalWell_poisson` : Poisson's equation.
- `Plasma.sinusoidalWellTrapped_nonneg_iff` : The sign of the trapped electron distribution.
- `Plasma.exists_sinusoidalWell_equilibrium_iff` : The condition for an equilibrium.

## iii. Table of contents

- A. The potential and the distribution functions
- B. The density and Poisson's equation
- C. The sign of the distribution function

## iv. References

* I. B. Bernstein, J. M. Greene and M. D. Kruskal, Exact nonlinear plasma oscillations, Physical
  Review 108, 546 (1957). [ref: bernstein_greene_kruskal_1957]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The potential and the distribution functions

-/

/-- The potential `ψ (1 + cos (k x)) / 2`. -/
noncomputable def sinusoidalWell (k ψ x : ℝ) : ℝ := ψ / 2 * (1 + Real.cos (k * x))

/-- The distribution function of the passing electrons. It is `a` for energies below `W` and zero
for higher energies. -/
noncomputable def sinusoidalWellPassing (a W E : ℝ) : ℝ := if E < W then a else 0

/-- The distribution function of the trapped electrons as a function of minus the energy. -/
noncomputable def sinusoidalWellTrapped (k a W y : ℝ) : ℝ :=
  a * (1 - 2 / Real.pi * Real.arctan √(y / W)) - √2 * k ^ 2 / Real.pi * √y

/-- The distribution function at the separatrix for which the mean electron density is equal to the
density of the ions. -/
noncomputable def sinusoidalWellSeparatrix (k ψ W : ℝ) : ℝ := (1 + k ^ 2 * ψ / 2) / (2 * √2 * √W)

variable {k ψ a W : ℝ}

/-- The potential lies between zero and its maximum. -/
lemma sinusoidalWell_mem_Icc (hψ : 0 ≤ ψ) (x : ℝ) : sinusoidalWell k ψ x ∈ Icc 0 ψ := by
  have h1 := Real.neg_one_le_cos (k * x)
  have h2 := Real.cos_le_one (k * x)
  constructor <;> simp only [sinusoidalWell] <;> nlinarith

/-- The distribution function of the trapped electrons is continuous. -/
lemma continuous_sinusoidalWellTrapped : Continuous (sinusoidalWellTrapped k a W) := by
  unfold sinusoidalWellTrapped
  have h : Continuous fun y => Real.arctan √(y / W) := Real.continuous_arctan.comp (by fun_prop)
  fun_prop

/-- The distribution functions of the trapped and the passing electrons agree at the separatrix. -/
lemma sinusoidalWellTrapped_zero (hW : 0 < W) :
    sinusoidalWellTrapped k a W 0 = sinusoidalWellPassing a W 0 := by
  simp [sinusoidalWellTrapped, sinusoidalWellPassing, hW]

/-!

## B. The density and Poisson's equation

-/

/-- The density of the passing electrons that move in one direction. -/
private lemma integral_passing (a : ℝ) (hW : 0 < W) {φ : ℝ} (hφ : 0 ≤ φ) :
    IntegrableOn (fun E => sinusoidalWellPassing a W E / √(E + φ)) (Ioi 0) ∧
      ∫ E in Ioi 0, sinusoidalWellPassing a W E / √(E + φ) = 2 * a * (√(W + φ) - √φ) := by
  have hc : ContinuousOn (fun E => 2 * √(E + φ)) (Icc 0 W) := by fun_prop
  have hd (E : ℝ) (hE : E ∈ Ioo 0 W) : HasDerivAt (fun E => 2 * √(E + φ)) (1 / √(E + φ)) E := by
    have h0 : 0 < E + φ := add_pos_of_pos_of_nonneg hE.1 hφ
    refine ((((hasDerivAt_id E).add_const φ).sqrt h0.ne').const_mul 2).congr_deriv ?_
    simp only [id]
    field_simp
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun E _ => by positivity
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hW.le).mpr hi)
  rw [intervalIntegral.integral_of_le hW.le, integral_Ioc_eq_integral_Ioo] at hI
  have heq : EqOn (fun E => sinusoidalWellPassing a W E / √(E + φ))
      (fun E => a * (1 / √(E + φ))) (Ioo 0 W) := fun E hE => by
    simp only [sinusoidalWellPassing, hE.2, ite_true]
    ring
  have hzero : ∀ E ∈ Ioi 0 \ Ioo 0 W, sinusoidalWellPassing a W E / √(E + φ) = 0 := fun E hE => by
    have h : ¬ E < W := fun h => hE.2 ⟨hE.1, h⟩
    simp only [sinusoidalWellPassing, h, ite_false, zero_div]
  have hsub : Ioo 0 W ⊆ Ioi (0 : ℝ) := fun E hE => hE.1
  have hi' : IntegrableOn (fun E => sinusoidalWellPassing a W E / √(E + φ)) (Ioo 0 W) :=
    (integrableOn_congr_fun heq measurableSet_Ioo).mpr
      (Integrable.const_mul (hi.mono_set Ioo_subset_Ioc_self) a)
  refine ⟨hi'.of_forall_sdiff_eq_zero measurableSet_Ioi hzero, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero,
    setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul, hI, zero_add]
  ring

/-- The Abel transform of the distribution function of the trapped electrons. -/
private lemma abelTransform_trapped (hW : 0 < W) {φ : ℝ} (hφ : 0 ≤ φ) :
    abelTransform (sinusoidalWellTrapped k a W) φ =
      2 * a * √φ - 2 * a * (√(W + φ) - √W) - √2 * k ^ 2 / 2 * φ := by
  have harc : Continuous fun y => Real.arctan √(y / W) := Real.continuous_arctan.comp (by fun_prop)
  have hfun : sinusoidalWellTrapped k a W = fun y => a + ((-(2 * a / Real.pi)) *
      Real.arctan √(y / W) + (-(√2 * k ^ 2 / Real.pi)) * √y) := by
    funext y
    simp only [sinusoidalWellTrapped]
    ring
  rw [hfun, abelTransform_add continuous_const (by fun_prop) hφ,
    abelTransform_add (by fun_prop) (by fun_prop) hφ, abelTransform_const _ hφ,
    abelTransform_const_mul, abelTransform_const_mul, abelTransform_arctan hW hφ,
    abelTransform_sqrt hφ]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-- The electrons have a finite density, which is a linear function of the potential. -/
lemma integral_sinusoidalWell (hW : 0 < W) {φ : ℝ} (hφ : 0 ≤ φ) :
    Integrable (wellDistribution (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ W) W) φ) ∧
      ∫ v, wellDistribution (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ W) W) φ v =
      1 + k ^ 2 * ψ / 2 - k ^ 2 * φ := by
  set a := sinusoidalWellSeparatrix k ψ W with ha
  obtain ⟨hp, hpv⟩ := integral_passing a hW hφ
  obtain ⟨hi, hv⟩ := integral_wellDistribution continuous_sinusoidalWellTrapped hφ hp hp
  refine ⟨hi, ?_⟩
  have hsum : ∫ E in Ioi 0, (sinusoidalWellPassing a W E + sinusoidalWellPassing a W E) / √(E + φ) =
      2 * (2 * a * (√(W + φ) - √φ)) := by
    simp only [add_div]
    rw [integral_add hp hp, hpv]
    ring
  have hW' : √W ≠ 0 := (Real.sqrt_pos.mpr hW).ne'
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2' : (√2)⁻¹ = √2 / 2 := by
    field_simp
    rw [sq, h2]
  have hsep : 2 * √2 * √W * a = 1 + k ^ 2 * ψ / 2 := by
    rw [ha, sinusoidalWellSeparatrix]
    field_simp
  rw [hv, hsum, abelTransform_trapped hW hφ, h2']
  linear_combination hsep - k ^ 2 / 2 * φ * h2

/-- Poisson's equation `φ'' = n - 1` for the potential and the density of the electrons. -/
lemma sinusoidalWell_poisson (hψ : 0 ≤ ψ) (hW : 0 < W) (x : ℝ) :
    deriv (deriv (sinusoidalWell k ψ)) x =
      (∫ v, wellDistribution (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ W) W)
        (sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ W) W) (sinusoidalWell k ψ x) v)
        - 1 := by
  rw [(integral_sinusoidalWell hW (sinusoidalWell_mem_Icc hψ x).1).2]
  have hk (x : ℝ) : HasDerivAt (fun x => k * x) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h1 : deriv (sinusoidalWell k ψ) = fun x => ψ / 2 * (-Real.sin (k * x) * k) :=
    funext fun x => (((hk x).cos.const_add 1).const_mul (ψ / 2)).deriv
  rw [h1, (((hk x).sin.fun_neg.mul_const k).const_mul (ψ / 2)).deriv, sinusoidalWell]
  ring

/-!

## C. The sign of the distribution function

-/

/-- The distribution function of the trapped electrons decreases from the separatrix to the bottom
of the well. -/
lemma sinusoidalWellTrapped_antitone (ha : 0 ≤ a) (hW : 0 < W) :
    Antitone (sinusoidalWellTrapped k a W) := fun y z hyz => by
  have h1 : Real.arctan √(y / W) ≤ Real.arctan √(z / W) :=
    Real.arctan_mono (Real.sqrt_le_sqrt (by gcongr))
  have h2 : √y ≤ √z := Real.sqrt_le_sqrt hyz
  have h3 := Real.pi_pos
  simp only [sinusoidalWellTrapped]
  gcongr

/-- The distribution function of the trapped electrons is nonnegative if and only if it is
nonnegative at the bottom of the well. -/
lemma sinusoidalWellTrapped_nonneg_iff (ha : 0 ≤ a) (hW : 0 < W) (hψ : 0 ≤ ψ) :
    (∀ y ∈ Icc 0 ψ, 0 ≤ sinusoidalWellTrapped k a W y) ↔ 0 ≤ sinusoidalWellTrapped k a W ψ :=
  ⟨fun h => h ψ ⟨hψ, le_rfl⟩, fun h _ hy => h.trans (sinusoidalWellTrapped_antitone ha hW hy.2)⟩

/-- The distribution function at the bottom of the well, if the passing electrons have energies up
to the depth `ψ` of the well. -/
lemma sinusoidalWellTrapped_bottom (hψ : 0 < ψ) :
    sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ ψ) ψ ψ =
      (2 * Real.pi - (16 - Real.pi) * (k ^ 2 * ψ)) / (8 * Real.pi * √2 * √ψ) := by
  have h1 : √ψ ≠ 0 := (Real.sqrt_pos.mpr hψ).ne'
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : √ψ ^ 2 = ψ := Real.sq_sqrt hψ.le
  have hπ := Real.pi_ne_zero
  rw [sinusoidalWellTrapped, div_self hψ.ne', Real.sqrt_one, Real.arctan_one,
    sinusoidalWellSeparatrix]
  field_simp
  rw [h2, h3]
  ring

/-- The condition for an equilibrium in the potential `ψ (1 + cos (k x)) / 2`. The passing electrons
have the constant distribution function `a` for energies up to `ψ`, where `a` is fixed by the
density at the separatrix. There is a continuous and nonnegative distribution function of the
trapped electrons that gives the density required by Poisson's equation if and only if
`(16 - π) k² ψ ≤ 2 π`. -/
lemma exists_sinusoidalWell_equilibrium_iff (hk : k ≠ 0) (hψ : 0 < ψ) :
    (∃ G : ℝ → ℝ, Continuous G ∧ (∀ y ∈ Icc 0 ψ, 0 ≤ G y) ∧ ∀ x,
      deriv (deriv (sinusoidalWell k ψ)) x =
        (∫ v, wellDistribution (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ ψ) ψ)
          (sinusoidalWellPassing (sinusoidalWellSeparatrix k ψ ψ) ψ) G
          (sinusoidalWell k ψ x) v) - 1) ↔
      (16 - Real.pi) * (k ^ 2 * ψ) ≤ 2 * Real.pi := by
  have hπ := Real.pi_pos
  have ha : 0 ≤ sinusoidalWellSeparatrix k ψ ψ := by
    unfold sinusoidalWellSeparatrix
    positivity
  have hden : 0 < 8 * Real.pi * √2 * √ψ := by positivity
  have hiff : 0 ≤ sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ ψ) ψ ψ ↔
      (16 - Real.pi) * (k ^ 2 * ψ) ≤ 2 * Real.pi := by
    rw [sinusoidalWellTrapped_bottom hψ, le_div_iff₀ hden, zero_mul, sub_nonneg]
  rw [← hiff]
  constructor
  · rintro ⟨G, hG, hpos, heq⟩
    have hp (φ : ℝ) (hφ : 0 ≤ φ) := (integral_passing (sinusoidalWellSeparatrix k ψ ψ) hψ hφ).1
    have hsurj (φ : ℝ) (hφ : φ ∈ Icc 0 ψ) : ∃ x, sinusoidalWell k ψ x = φ := by
      refine ⟨Real.arccos (2 * φ / ψ - 1) / k, ?_⟩
      have h1 : 0 ≤ 2 * φ / ψ := div_nonneg (by linarith [hφ.1]) hψ.le
      have h2 : 2 * φ / ψ ≤ 2 := (div_le_iff₀ hψ).mpr (by linarith [hφ.2])
      rw [sinusoidalWell, mul_div_cancel₀ _ hk, Real.cos_arccos (by linarith) (by linarith)]
      field_simp
      ring
    have hEq : ∀ y ∈ Ioo 0 ψ, G y = sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ ψ) ψ y :=
      fun y hy => trappedDistribution_unique hG continuous_sinusoidalWellTrapped hp hp
        (fun φ hφ => by
          obtain ⟨x, rfl⟩ := hsurj φ hφ
          have h1 := heq x
          rw [sinusoidalWell_poisson hψ.le hψ] at h1
          linarith) hy
    have hclosed : IsClosed {y | 0 ≤
        sinusoidalWellTrapped k (sinusoidalWellSeparatrix k ψ ψ) ψ y} :=
      isClosed_le continuous_const continuous_sinusoidalWellTrapped
    have hsub : closure (Ioo 0 ψ) ⊆ _ := hclosed.closure_subset_iff.mpr fun y hy => by
      rw [mem_ofPred_eq, ← hEq y hy]
      exact hpos y (Ioo_subset_Icc_self hy)
    rw [closure_Ioo hψ.ne] at hsub
    exact hsub ⟨hψ.le, le_rfl⟩
  · intro h
    exact ⟨_, continuous_sinusoidalWellTrapped,
      (sinusoidalWellTrapped_nonneg_iff ha hψ hψ.le).mpr h, sinusoidalWell_poisson hψ.le hψ⟩

end Plasma
