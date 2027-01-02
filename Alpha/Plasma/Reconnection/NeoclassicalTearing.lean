/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Reconnection.RutherfordIsland
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The threshold of the neoclassical tearing mode

The island width above which the missing bootstrap current drives growth.

## i. Overview

The pressure is nearly constant inside a magnetic island. The bootstrap current, which is
proportional to the pressure gradient, is therefore missing there. This deficit changes the current
in the island and with it the growth rate. For a uniform deficit `j` of the current density inside
the separatrix the growth rate of the full width `w` is

`dw/dt = C (η / μ₀) (Δ' + β / w)`, `β = -64 μ₀ j / (3 π a)`,

where `C` is the constant of Rutherford's law and `a` the second derivative of the equilibrium flux.
The current density is counted along the unit vector `e` for a magnetic field `e ⨯ ∇ψ` across `e`,
as in `Plasma.rutherford_growth`. The term `β / w` is destabilizing if `j` and `a` have opposite
signs. In a tokamak with a safety factor that increases outward, `a` and the plasma current have
opposite signs. The term is then destabilizing if the bootstrap current has the direction of the
plasma current.

In a narrow island the transport along the field lines does not flatten the pressure completely.
The usual model replaces `1 / w` by `w / (w² + w_d²)` with a width `w_d` that is supplied here. For
a mode with `Δ' < 0` the growth rate is then positive only between two widths

`w_± = (β ± √(β² - 4 Δ'² w_d²)) / (2 |Δ'|)`,

which are real and different if `β > 2 |Δ'| w_d`. An island has to exceed the threshold width `w_-`
in order to grow, and it saturates at the width `w_+`. If `β ≤ 2 |Δ'| w_d` then no island grows.

## ii. Key results

- `Plasma.integral_deficit_eq` : The projection of a uniform deficit of the current.
- `Plasma.rutherford_growth_deficit` : The growth rate with a deficit.
- `Plasma.neoclassicalGrowth` : The model with a finite width `w_d`.
- `Plasma.neoclassicalGrowth_pos_iff` : The range of growing islands.
- `Plasma.exists_neoclassicalGrowth_pos_iff` : The condition for the existence of growing islands.

## iii. Table of contents

- A. The deficit of the current
- B. The threshold

## iv. References

* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
* R. J. La Haye, Neoclassical tearing modes and their control. [ref: lahaye_2006]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open MeasureTheory Set

/-!

## A. The deficit of the current

-/

/-- The projection on `cos α` of a current density that is equal to `j` inside the separatrix
`Ω = 1` and zero outside. It is `4 j w / 3` with the full width `w` of the island. -/
lemma integral_deficit_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℝ) :
    ∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        {x | islandFunction a b x α / b < 1}.indicator (fun _ => j) x =
      4 / 3 * j * (2 * islandHalfWidth a b) := by
  have hπ := Real.pi_pos
  set w := islandHalfWidth a b with hw
  have hw0 : 0 < w := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hb ha))
  have hw2 : w ^ 2 = 4 * b / a := islandHalfWidth_sq ha hb
  have hinner : ∀ α ∈ Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
      {x | islandFunction a b x α / b < 1}.indicator (fun _ => j) x =
        2 * w * j * (Real.cos (α / 2) * Real.cos α) := by
    intro α hα
    have hcos : 0 ≤ Real.cos (α / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hdouble : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul, mul_div_cancel₀ α two_ne_zero]
    have hset : {x | islandFunction a b x α / b < 1} =
        Ioo (-(w * Real.cos (α / 2))) (w * Real.cos (α / 2)) := by
      ext x
      rw [mem_ofPred_eq, mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg x) (mul_nonneg hw0.le hcos),
        sq_abs, mul_pow, hw2, div_lt_one hb, islandFunction, hdouble, div_mul_eq_mul_div,
        lt_div_iff₀ ha]
      constructor <;> intro h <;> linarith
    rw [hset, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le
      (by linarith [mul_nonneg hw0.le hcos]), smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_const_mul,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hprim (α : ℝ) : HasDerivAt (fun α => 2 * Real.sin (α / 2) - 4 / 3 * Real.sin (α / 2) ^ 3)
      (Real.cos (α / 2) * Real.cos α) α := by
    have h1 : HasDerivAt (fun α : ℝ => Real.sin (α / 2)) (Real.cos (α / 2) * (1 / 2)) α :=
      HasDerivAt.comp α (h₂ := Real.sin) (Real.hasDerivAt_sin (α / 2))
        ((hasDerivAt_id' α).div_const 2)
    refine ((h1.const_mul 2).fun_sub ((h1.fun_pow 3).const_mul (4 / 3))).congr_deriv ?_
    have h2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h3 := Real.cos_two_mul (α / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h3
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    rw [h2]
    push_cast
    ring
  have hc : Continuous fun α : ℝ => Real.cos (α / 2) * Real.cos α := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hprim α)
    (hc.intervalIntegrable _ _), neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- The growth of an island with a deficit `j` of the current density inside the separatrix. The
current that responds to the electric field satisfies the assumptions of Rutherford's law. The jump
`Δ'` results from this current and from the missing current `-j`. The deficit contributes the term
`β / w` with `β = -64 μ₀ j / (3 π a)` and the full width `w`. -/
lemma rutherford_growth_deficit {𝓕 : FreeSpace} {a b' η Δ' j t : ℝ} {b : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {J : ℝ → ℝ}
    (ha : 0 < a) (hη : 0 < η) (hb : 0 < b t) (hb' : HasDerivAt b b' t)
    (hφ : ∀ x α, islandFunction a (b t) x α ≠ b t →
      DifferentiableAt ℝ (Function.uncurry φ) (x, α))
    (hper : ∀ x ≠ 0, φ x (-Real.pi) = φ x Real.pi)
    (hohm : ∀ x α, islandFunction a (b t) x α ≠ b t → -(b' * Real.cos α) +
      (deriv (fun x => φ x α) x * deriv (fun α => islandFunction a (b t) x α) α -
        deriv (φ x) α * deriv (fun x => islandFunction a (b t) x α) x) =
          η * J (islandFunction a (b t) x α / b t))
    (hmatch : (∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        𝓕.μ₀ * J (islandFunction a (b t) x α / b t)) +
      (∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        {x | islandFunction a (b t) x α / b t < 1}.indicator (fun _ => 𝓕.μ₀ * -j) x) =
          -(Real.pi * (Δ' * b t))) :
    HasDerivAt (fun t => 2 * islandHalfWidth a (b t))
      (√2 * Real.pi / rutherfordIntegral * (η / 𝓕.μ₀ *
        (Δ' + -(64 * 𝓕.μ₀ * j / (3 * Real.pi * a)) / (2 * islandHalfWidth a (b t))))) t := by
  have hμ := 𝓕.μ₀_pos
  have hπ := Real.pi_pos
  have hw2 := islandHalfWidth_sq ha hb
  have hw0 : 0 < islandHalfWidth a (b t) := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hb ha))
  refine rutherford_growth ha hη hb hb' hφ hper hohm ?_
  rw [integral_deficit_eq ha hb] at hmatch
  rw [eq_sub_of_add_eq hmatch]
  generalize islandHalfWidth a (b t) = w at *
  have hbw : b t = a * w ^ 2 / 4 := by
    rw [hw2]
    field_simp
  rw [hbw]
  field_simp
  ring

/-!

## B. The threshold

-/

/-- The factor `Δ' + β w / (w² + w_d²)` in the growth rate of an island of the width `w`. The
coefficient `β` measures the deficit of the bootstrap current, and `wd` is the width below which the
pressure is not flattened. -/
noncomputable def neoclassicalGrowth (Δ' β wd w : ℝ) : ℝ := Δ' + β * w / (w ^ 2 + wd ^ 2)

/-- The threshold width `(β - √(β² - 4 Δ'² w_d²)) / (2 |Δ'|)`. -/
noncomputable def thresholdWidth (Δ' β wd : ℝ) : ℝ :=
  (β - √(β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2)) / (2 * |Δ'|)

/-- The saturated width `(β + √(β² - 4 Δ'² w_d²)) / (2 |Δ'|)`. -/
noncomputable def saturatedWidth (Δ' β wd : ℝ) : ℝ :=
  (β + √(β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2)) / (2 * |Δ'|)

variable {Δ' β wd w : ℝ}

/-- The growth factor in terms of the two widths at which it vanishes. -/
lemma neoclassicalGrowth_eq (hΔ : Δ' < 0) (hwd : 0 < wd) (hβ : 2 * |Δ'| * wd ≤ β) (w : ℝ) :
    neoclassicalGrowth Δ' β wd w =
      |Δ'| * ((w - thresholdWidth Δ' β wd) * (saturatedWidth Δ' β wd - w)) / (w ^ 2 + wd ^ 2) := by
  have h1 : 0 < |Δ'| := abs_pos.mpr hΔ.ne
  have h2 : 0 ≤ β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2 := by
    have h3 : (2 * |Δ'| * wd) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) hβ 2
    rw [mul_pow, mul_pow, sq_abs] at h3
    linarith
  have h4 := Real.sq_sqrt h2
  have h5 : w ^ 2 + wd ^ 2 ≠ 0 := by positivity
  rw [neoclassicalGrowth, thresholdWidth, saturatedWidth]
  generalize √(β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2) = r at *
  rw [abs_of_neg hΔ]
  have := hΔ.ne
  field_simp
  linear_combination h4

/-- The threshold width is positive. It is smaller than the saturated width if `β > 2 |Δ'| w_d`. -/
lemma thresholdWidth_pos (hΔ : Δ' < 0) (hwd : 0 < wd) (hβ : 2 * |Δ'| * wd < β) :
    0 < thresholdWidth Δ' β wd ∧ thresholdWidth Δ' β wd < saturatedWidth Δ' β wd := by
  have h1 : 0 < |Δ'| := abs_pos.mpr hΔ.ne
  have h0 : 0 < β := lt_of_le_of_lt (by positivity) hβ
  have h2 : 0 < β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2 := by
    have h3 : (2 * |Δ'| * wd) ^ 2 < β ^ 2 := pow_lt_pow_left₀ hβ (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, sq_abs] at h3
    linarith
  have h4 : 0 < √(β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2) := Real.sqrt_pos.mpr h2
  have h5 : √(β ^ 2 - 4 * Δ' ^ 2 * wd ^ 2) < β := by
    rw [Real.sqrt_lt' h0]
    have : 0 < Δ' ^ 2 * wd ^ 2 := mul_pos (sq_pos_of_neg hΔ) (pow_pos hwd 2)
    linarith
  exact ⟨div_pos (by linarith) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- **The threshold of the neoclassical tearing mode.** Let `Δ' < 0` and `β > 2 |Δ'| w_d`. An island
grows if and only if its width lies between the threshold width and the saturated width. -/
lemma neoclassicalGrowth_pos_iff (hΔ : Δ' < 0) (hwd : 0 < wd) (hβ : 2 * |Δ'| * wd < β) :
    0 < neoclassicalGrowth Δ' β wd w ↔
      w ∈ Ioo (thresholdWidth Δ' β wd) (saturatedWidth Δ' β wd) := by
  have h1 : 0 < |Δ'| := abs_pos.mpr hΔ.ne
  have h2 : 0 < w ^ 2 + wd ^ 2 := by positivity
  have h3 := (thresholdWidth_pos hΔ hwd hβ).2
  rw [neoclassicalGrowth_eq hΔ hwd hβ.le, div_pos_iff_of_pos_right h2, mul_pos_iff_of_pos_left h1,
    mem_Ioo]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h4, h5⟩
    exact mul_pos (by linarith) (by linarith)

/-- For a mode with `Δ' < 0` there are growing islands if and only if `β > 2 |Δ'| w_d`. -/
lemma exists_neoclassicalGrowth_pos_iff (hΔ : Δ' < 0) (hwd : 0 < wd) :
    (∃ w > 0, 0 < neoclassicalGrowth Δ' β wd w) ↔ 2 * |Δ'| * wd < β := by
  constructor
  · rintro ⟨w, hw, h⟩
    have h2 : 0 < w ^ 2 + wd ^ 2 := by positivity
    rw [neoclassicalGrowth, ← sub_neg_eq_add, sub_pos, neg_div', ← neg_lt_neg_iff, neg_div,
      neg_neg, lt_div_iff₀ h2] at h
    rw [abs_of_neg hΔ]
    by_contra hcon
    nlinarith [mul_nonneg (neg_pos.mpr hΔ).le (sq_nonneg (w - wd)),
      mul_le_mul_of_nonneg_right (not_lt.mp hcon) hw.le]
  · intro h
    obtain ⟨h1, h2⟩ := thresholdWidth_pos hΔ hwd h
    refine ⟨(thresholdWidth Δ' β wd + saturatedWidth Δ' β wd) / 2, by linarith, ?_⟩
    rw [neoclassicalGrowth_pos_iff hΔ hwd h]
    exact ⟨by linarith, by linarith⟩

end Plasma
