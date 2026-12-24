/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.RateCoefficient.Reactivity
import Mathlib.Analysis.Calculus.ParametricIntegral
/-!

# Bounds for the reactivity

The dependence of the reactivity on the temperature and the cross section.

## i. Overview

The reactivity of a Maxwellian mixture is the integral of the cross section `σ(ε)` with the weight
`ε exp (-ε / (k_B T))`, apart from a factor that depends only on the temperature `T`. The weighted
integral is assumed to converge at some temperature. It then converges at each lower temperature,
where the reactivity is a differentiable function of the temperature. The logarithmic derivative is
`d log ⟨σv⟩ / d log T = ⟨ε⟩ / (k_B T) - 3 / 2`, where `⟨ε⟩` is the mean energy of the pairs that
react.

In practice the cross section is known from a fit `s` on an interval of energies, with a relative
error `δ`, and outside the interval there is at best an upper bound `g`. The error of the reactivity
is then at most the sum of `δ` times the contribution of the fit on the interval and the
contribution of `g` outside. Without a bound outside the interval there is no bound for the
reactivity.

## ii. Key results

- `KineticTheory.reactivity_pos` : The reactivity is positive.
- `KineticTheory.hasDerivAt_reactivity` : The derivative with respect to the temperature.
- `KineticTheory.abs_reactivity_sub_le` : The error of the reactivity that follows from a fit.
- `KineticTheory.exists_reactivity_ge` : A fit on a bounded interval alone gives no upper bound.

## iii. Table of contents

- A. Positivity
- B. The derivative with respect to the temperature
- C. Fitted cross sections

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal
  reactivities. [ref: bosch_hale_1992]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory Set
open scoped Real

variable {σ : ℝ → ℝ} {m : ℝ} {kB : BoltzmannConstant} {T : Temperature}

/-!

## A. Positivity

-/

/-- The reactivity is positive if the cross section is not negative and is positive on a set of
energies of positive measure. -/
lemma reactivity_pos (hm : 0 < m) (hT : 0 < (T : ℝ)) (hσ : ∀ ε, 0 < ε → 0 ≤ σ ε)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0))
    (hsupp : 0 < volume {ε | 0 < ε ∧ σ ε ≠ 0}) : 0 < reactivity m kB T σ := by
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  rw [reactivity_eq_integral_energy hm kB hT]
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · refine hsupp.trans_le (measure_mono fun ε hε => ⟨?_, hε.1⟩)
    exact mul_ne_zero (mul_ne_zero hε.2 hε.1.ne') (Real.exp_ne_zero _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε (hε : 0 < ε)
    have := hσ ε hε
    exact mul_nonneg (mul_nonneg this hε.le) (Real.exp_nonneg _)

/-!

## B. The derivative with respect to the temperature

-/

/-- If the weighted cross section is integrable at some thermal energy, then the same holds for its
product with the energy at each lower thermal energy. -/
lemma integrableOn_mul_energy {W W₁ : ℝ} (hW : 0 < W) (hWW : W < W₁)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / W₁))) (Ioi 0)) :
    IntegrableOn (fun ε => ε * (σ ε * ε * Real.exp (-(ε / W)))) (Ioi 0) := by
  have hW₁ : 0 < W₁ := hW.trans hWW
  have hd : 0 < 1 / W - 1 / W₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hW hWW)
  have h1 (ε : ℝ) : ε * (σ ε * ε * Real.exp (-(ε / W))) =
      ε * Real.exp (-(ε * (1 / W - 1 / W₁))) * (σ ε * ε * Real.exp (-(ε / W₁))) := by
    have h2 : Real.exp (-(ε / W)) =
        Real.exp (-(ε * (1 / W - 1 / W₁))) * Real.exp (-(ε / W₁)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    ring
  simp only [h1]
  refine Integrable.bdd_mul (c := 1 / (1 / W - 1 / W₁)) hint
    (by fun_prop : Continuous fun ε : ℝ =>
      ε * Real.exp (-(ε * (1 / W - 1 / W₁)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hd, one_mul]
  exact (by linarith : ε * (1 / W - 1 / W₁) ≤ ε * (1 / W - 1 / W₁) + 1).trans
    (Real.add_one_le_exp _)

/-- The integral of the cross section over the energies of a Maxwellian mixture is a
differentiable function of the thermal energy `W = k_B T`. -/
lemma hasDerivAt_integral_energy {W W₁ : ℝ} (hW : 0 < W) (hWW : W < W₁)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / W₁))) (Ioi 0)) :
    HasDerivAt (fun W => ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / W)))
      ((∫ ε in Ioi (0 : ℝ), ε * (σ ε * ε * Real.exp (-(ε / W)))) / W ^ 2) W := by
  obtain ⟨W₂, hW₂, hW₂₁⟩ := exists_between hWW
  have hW₂0 : 0 < W₂ := hW.trans hW₂
  have hbase {τ : ℝ} (hτ : 0 < τ) (h : τ < W₁) :
      IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / τ))) (Ioi 0) := by
    have hm1 : AEStronglyMeasurable (fun ε => σ ε * ε * Real.exp (-(ε / τ)))
        (volume.restrict (Ioi 0)) := by
      have h1 (ε : ℝ) : σ ε * ε * Real.exp (-(ε / τ)) =
          Real.exp (ε / W₁ - ε / τ) * (σ ε * ε * Real.exp (-(ε / W₁))) := by
        rw [mul_comm (Real.exp _), mul_assoc _ (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      simp only [h1]
      exact (by fun_prop : Continuous fun ε : ℝ =>
        Real.exp (ε / W₁ - ε / τ)).aestronglyMeasurable.mul hint.aestronglyMeasurable
    refine Integrable.mono hint hm1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε (hε : 0 < ε)
    rw [norm_mul, norm_mul (σ ε * ε), Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    gcongr
  have hmoment := integrableOn_mul_energy hW₂0 hW₂₁ hint
  have hderiv (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) :
      HasDerivAt (fun τ => σ ε * ε * Real.exp (-(ε / τ)))
        (ε * (σ ε * ε * Real.exp (-(ε / τ))) / τ ^ 2) τ := by
    have h1 : HasDerivAt (fun τ => -(ε / τ)) (ε / τ ^ 2) τ := by
      have h2 := ((hasDerivAt_inv hτ.ne').const_mul ε).fun_neg
      simp only [← div_eq_mul_inv] at h2
      refine h2.congr_deriv ?_
      ring
    refine (h1.exp.const_mul (σ ε * ε)).congr_deriv ?_
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun τ ε => σ ε * ε * Real.exp (-(ε / τ)))
    (F' := fun τ ε => ε * (σ ε * ε * Real.exp (-(ε / τ))) / τ ^ 2) (x₀ := W)
    (bound := fun ε => ‖ε * (σ ε * ε * Real.exp (-(ε / W₂)))‖ / (W / 2) ^ 2)
    (Ioo_mem_nhds (half_lt_self hW) hW₂) ?_ (hbase hW hWW) ?_ ?_ (hmoment.norm.div_const _) ?_).2
  · simpa only [integral_div] using h
  · filter_upwards [Ioo_mem_nhds (half_lt_self hW) hWW] with τ hτ
    exact (hbase ((half_pos hW).trans hτ.1) hτ.2).aestronglyMeasurable
  · exact ((integrableOn_mul_energy hW hWW hint).div_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε (hε : 0 < ε) τ hτ
    have hτ0 : 0 < τ := (half_pos hW).trans hτ.1
    have h1 : W / 2 ≤ τ := hτ.1.le
    have h2 : τ ≤ W₂ := hτ.2.le
    rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 2), norm_mul ε,
      norm_mul ε, norm_mul (σ ε * ε), norm_mul (σ ε * ε), Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    gcongr
  · exact .of_forall fun ε τ hτ => hderiv ε ((half_pos hW).trans hτ.1)

/-- The derivative of the reactivity with respect to the temperature. The integral of `ε σ ε`
divided by the integral of `σ ε`, both with the weight `ε exp (-ε / (k_B T))`, is the mean energy of
the pairs that react. -/
lemma hasDerivAt_reactivity (hm : 0 < m) (hT : 0 < (T : ℝ)) {T₁ : ℝ} (hTT : (T : ℝ) < T₁)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / (kB * T₁)))) (Ioi 0)) :
    HasDerivAt (fun t : ℝ => reactivity m kB (Temperature.ofNNReal t.toNNReal) σ)
      (√(8 / (π * m)) * (kB * T) ^ (-(3 / 2) : ℝ) *
        ((∫ ε in Ioi (0 : ℝ), ε * (σ ε * ε * Real.exp (-(ε / (kB * T))))) / (kB * T) -
          3 / 2 * ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / (kB * T)))) / T) T := by
  have hkB := kB.val_pos
  have hW : 0 < kB * (T : ℝ) := mul_pos hkB hT
  have hWW : kB * (T : ℝ) < kB * T₁ := mul_lt_mul_of_pos_left hTT hkB
  have h1 := ((Real.hasDerivAt_rpow_const (x := kB * (T : ℝ)) (p := -(3 / 2))
    (Or.inl hW.ne')).const_mul (√(8 / (π * m)))).fun_mul (hasDerivAt_integral_energy hW hWW hint)
  have h2 := h1.comp (T : ℝ) ((hasDerivAt_id (T : ℝ)).const_mul (kB : ℝ))
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hT] with t ht
    have hcoe : ((Temperature.ofNNReal t.toNNReal : Temperature) : ℝ) = t :=
      Real.coe_toNNReal t ht.le
    rw [reactivity_eq_integral_energy hm kB (hcoe.symm ▸ ht), hcoe]
    rfl
  · have h3 : (kB * (T : ℝ)) ^ (-(3 / 2) - 1 : ℝ) =
        (kB * (T : ℝ)) ^ (-(3 / 2) : ℝ) / (kB * T) := by
      rw [Real.rpow_sub_one hW.ne']
    rw [h3]
    field_simp
    ring

/-- The logarithmic derivative of the reactivity is `⟨ε⟩ / (k_B T) - 3 / 2`, where `⟨ε⟩` is the mean
energy of the pairs that react. -/
lemma logDeriv_reactivity (hm : 0 < m) (hT : 0 < (T : ℝ)) {T₁ : ℝ} (hTT : (T : ℝ) < T₁)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / (kB * T₁)))) (Ioi 0))
    (hne : ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / (kB * T))) ≠ 0) :
    T * deriv (fun t : ℝ => reactivity m kB (Temperature.ofNNReal t.toNNReal) σ) T /
        reactivity m kB T σ =
      (∫ ε in Ioi (0 : ℝ), ε * (σ ε * ε * Real.exp (-(ε / (kB * T))))) /
        (∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / (kB * T)))) / (kB * T) - 3 / 2 := by
  have hkB := kB.val_pos
  have h1 : √(8 / (π * m)) ≠ 0 := by positivity
  have h2 : (kB * (T : ℝ)) ^ (-(3 / 2) : ℝ) ≠ 0 := by positivity
  rw [(hasDerivAt_reactivity hm hT hTT hint).deriv, reactivity_eq_integral_energy hm kB hT]
  generalize (∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / (kB * T)))) = I at hne ⊢
  generalize (∫ ε in Ioi (0 : ℝ), ε * (σ ε * ε * Real.exp (-(ε / (kB * T))))) = J
  field_simp

/-!

## C. Fitted cross sections

-/

/-- The error of the reactivity that is calculated from a fit `s` of the cross section on a set
`D` of energies. The relative error of the fit on `D` is at most `δ`, and outside `D` the cross
section is at most `g`. -/
lemma abs_reactivity_sub_le {s g : ℝ → ℝ} {D : Set ℝ} {δ : ℝ} (hm : 0 < m) (hT : 0 < (T : ℝ))
    (hfit : ∀ ε ∈ D, 0 < ε → |σ ε - s ε| ≤ δ * s ε)
    (htail : ∀ ε, ε ∉ D → 0 < ε → |σ ε| ≤ g ε)
    (hσ : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0))
    (hs : IntegrableOn (fun ε => D.indicator s ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0))
    (hg : IntegrableOn (fun ε => Dᶜ.indicator g ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0)) :
    |reactivity m kB T σ - reactivity m kB T (D.indicator s)| ≤
      δ * reactivity m kB T (D.indicator s) + reactivity m kB T (Dᶜ.indicator g) := by
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  simp only [reactivity_eq_integral_energy hm kB hT]
  set c := √(8 / (π * m)) * (kB * T) ^ (-(3 / 2) : ℝ)
  have hc : 0 ≤ c := by positivity
  have h1 : δ * (c * ∫ ε in Ioi (0 : ℝ), D.indicator s ε * ε * Real.exp (-(ε / (kB * T)))) +
      c * ∫ ε in Ioi (0 : ℝ), Dᶜ.indicator g ε * ε * Real.exp (-(ε / (kB * T))) =
      c * ∫ ε in Ioi (0 : ℝ), (δ * (D.indicator s ε * ε * Real.exp (-(ε / (kB * T)))) +
        Dᶜ.indicator g ε * ε * Real.exp (-(ε / (kB * T)))) := by
    rw [integral_add (hs.const_mul δ) hg, integral_const_mul]
    ring
  rw [h1, ← mul_sub, ← integral_sub hσ hs, abs_mul, abs_of_nonneg hc,
    ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (g := fun ε =>
      δ * (D.indicator s ε * ε * Real.exp (-(ε / (kB * T)))) +
      Dᶜ.indicator g ε * ε * Real.exp (-(ε / (kB * T)))) ((hs.const_mul δ).add hg) ?_) hc
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε (hε : 0 < ε)
  have hw : 0 ≤ ε * Real.exp (-(ε / (kB * T))) := by positivity
  have h2 : σ ε * ε * Real.exp (-(ε / (kB * T))) -
      D.indicator s ε * ε * Real.exp (-(ε / (kB * T))) =
      (σ ε - D.indicator s ε) * (ε * Real.exp (-(ε / (kB * T)))) := by ring
  have h3 : δ * (D.indicator s ε * ε * Real.exp (-(ε / (kB * T)))) +
      Dᶜ.indicator g ε * ε * Real.exp (-(ε / (kB * T))) =
      (δ * D.indicator s ε + Dᶜ.indicator g ε) * (ε * Real.exp (-(ε / (kB * T)))) := by ring
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_right ?_ hw).trans_eq h3.symm
  by_cases hD : ε ∈ D
  · simpa [hD] using hfit ε hD hε
  · simpa [hD] using htail ε hD hε

/-- The values of the cross section at energies up to `b` give no upper bound for the reactivity.
For each number `K` some nonnegative cross section has the same values up to `b` and a
reactivity of at least `K`. -/
lemma exists_reactivity_ge (hm : 0 < m) (hT : 0 < (T : ℝ)) (hσ : ∀ ε, 0 < ε → 0 ≤ σ ε)
    (hint : IntegrableOn (fun ε => σ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0)) (b K : ℝ) :
    ∃ σ' : ℝ → ℝ, (∀ ε ≤ b, σ' ε = σ ε) ∧ (∀ ε, 0 < ε → 0 ≤ σ' ε) ∧
      K ≤ reactivity m kB T σ' := by
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  set χ : ℝ → ℝ := (Ioi b).indicator fun _ => 1
  have hχ0 (ε : ℝ) : 0 ≤ χ ε := indicator_nonneg (fun _ _ => zero_le_one) ε
  have hw : IntegrableOn (fun ε : ℝ => ε * Real.exp (-(ε / (kB * T)))) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 2) two_pos
    have h1 := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ ((2 : ℝ) - 1)) 0 (inv_pos.mpr hW)).mpr (by simpa using h)
    have h2 := h1.const_mul (kB * (T : ℝ))
    refine h2.congr ?_
    filter_upwards with ε
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [show (kB * (T : ℝ))⁻¹ * ε = ε / (kB * T) by ring]
    field_simp
  have hχ : IntegrableOn (fun ε => χ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0) := by
    have h1 : (fun ε => χ ε * ε * Real.exp (-(ε / (kB * T)))) =
        (Ioi b).indicator fun ε => ε * Real.exp (-(ε / (kB * T))) := by
      ext ε
      by_cases h : ε ∈ Ioi b <;> simp [χ, h]
    rw [h1]
    exact hw.indicator measurableSet_Ioi
  have hpos : 0 < reactivity m kB T χ := by
    refine reactivity_pos hm hT (fun ε _ => hχ0 ε) hχ ?_
    refine lt_of_lt_of_le (b := volume (Ioo (max b 0) (max b 0 + 1))) (by simp)
      (measure_mono fun ε hε => ?_)
    have h1 : b < ε := (le_max_left b 0).trans_lt hε.1
    exact ⟨(le_max_right b 0).trans_lt hε.1, by simp [χ, h1]⟩
  set C := |K| / reactivity m kB T χ
  have hC : 0 ≤ C := by positivity
  refine ⟨fun ε => σ ε + C * χ ε, fun ε hε => ?_, fun ε hε => ?_, ?_⟩
  · simp [χ, not_lt.mpr hε]
  · exact add_nonneg (hσ ε hε) (mul_nonneg hC (hχ0 ε))
  · have h1 : reactivity m kB T (fun ε => σ ε + C * χ ε) =
        reactivity m kB T σ + C * reactivity m kB T χ := by
      simp only [reactivity_eq_integral_energy hm kB hT]
      have h2 (ε : ℝ) : (σ ε + C * χ ε) * ε * Real.exp (-(ε / (kB * T))) =
          σ ε * ε * Real.exp (-(ε / (kB * T))) +
            C * (χ ε * ε * Real.exp (-(ε / (kB * T)))) := by ring
      simp only [h2]
      rw [integral_add hint (hχ.const_mul C), integral_const_mul]
      ring
    rw [h1, div_mul_cancel₀ _ hpos.ne']
    have h2 : 0 ≤ reactivity m kB T σ := by
      rw [reactivity_eq_integral_energy hm kB hT]
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun ε hε => ?_)
      exact mul_nonneg (mul_nonneg (hσ ε hε) (le_of_lt hε)) (Real.exp_nonneg _)
    linarith [le_abs_self K]

end KineticTheory
