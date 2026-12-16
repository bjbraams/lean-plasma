/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
/-!

# The bathtub principle

A weighted integral is least for a function that decreases with the weight.

## i. Overview

Let `w` be a nonnegative weight on a measure space. Among the sets of a given finite measure, the
integral of `w` is smallest for a set on which the values of `w` are at most those outside the set.
By integration over the superlevel sets the integral of `w f` is smallest, among functions `f` with
given measures of the superlevel sets, for a function that decreases with `w`.

## ii. Key results

- `MeasureTheory.setLIntegral_le_of_measure_eq` : The bathtub principle for sets.
- `MeasureTheory.lintegral_mul_le_of_measure_eq` : The bathtub principle for functions.

## iii. Table of contents

- A. The inequality

## iv. References

* None.
-/

public section

open Set

namespace MeasureTheory

/-!

## A. The inequality

-/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The bathtub principle for sets. The set `B` contains the points with the smallest values of the
weight `w`, and the set `A` has the same finite measure. -/
lemma setLIntegral_le_of_measure_eq {w : α → ENNReal} {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hw : ∀ x ∈ B, ∀ y ∉ B, w x ≤ w y) (hμ : μ B = μ A) (hfin : μ A ≠ ⊤) :
    ∫⁻ x in B, w x ∂μ ≤ ∫⁻ x in A, w x ∂μ := by
  have hdiff : μ (B \ A) = μ (A \ B) := by
    have h1 := measure_inter_add_sdiff B hA (μ := μ)
    have h2 := measure_inter_add_sdiff A hB (μ := μ)
    rw [inter_comm, hμ, ← h2] at h1
    exact (ENNReal.add_right_inj (measure_ne_top_of_subset inter_subset_left hfin)).mp h1
  set c := ⨅ y ∈ A \ B, w y with hc
  have hle : ∫⁻ x in B \ A, w x ∂μ ≤ ∫⁻ x in A \ B, w x ∂μ := calc
    _ ≤ ∫⁻ _ in B \ A, c ∂μ := setLIntegral_mono' (hB.diff hA) fun x hx =>
        le_iInf₂ fun y hy => hw x hx.1 y hy.2
    _ = ∫⁻ _ in A \ B, c ∂μ := by rw [setLIntegral_const, setLIntegral_const, hdiff]
    _ ≤ _ := setLIntegral_mono' (hA.diff hB) fun x hx => iInf₂_le x hx
  rw [← lintegral_inter_add_sdiff w B hA, ← lintegral_inter_add_sdiff w A hB, inter_comm B A]
  gcongr

/-- The bathtub principle for functions. The superlevel sets of `f` and `g` have the same finite
measures. If `g` decreases with the weight `w`, its weighted integral is at most that of `f`. -/
lemma lintegral_mul_le_of_measure_eq {w : α → ENNReal} (hw : Measurable w) {f g : α → ENNReal}
    (hf : Measurable f) (hg : Measurable g) (hmono : ∀ x y, g y < g x → w x ≤ w y)
    (hμ : ∀ t ≠ 0, μ {x | t < g x} = μ {x | t < f x}) (hfin : ∀ t ≠ 0, μ {x | t < f x} ≠ ⊤) :
    ∫⁻ x, w x * g x ∂μ ≤ ∫⁻ x, w x * f x ∂μ := by
  have hlayer {h : α → ENNReal} (hh : Measurable h) : ∫⁻ x, w x * h x ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal t < h x}, w x ∂μ := by
    have h1 := lintegral_withDensity_eq_lintegral_mul μ hw hh
    simp only [Pi.mul_apply] at h1
    have h2 := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ.withDensity w)
      hh.aemeasurable one_pos
    simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
      mul_one] at h2
    rw [← h1, h2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    exact withDensity_apply _ (measurableSet_lt measurable_const hh)
  rw [hlayer hg, hlayer hf]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht' : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  refine setLIntegral_le_of_measure_eq (measurableSet_lt measurable_const hf)
    (measurableSet_lt measurable_const hg) (fun x hx y hy => ?_) (hμ _ ht') (hfin _ ht')
  exact hmono x y ((not_lt.mp hy).trans_lt hx)

end MeasureTheory
