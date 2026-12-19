/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Alpha.Mathematics.ForMathlib.AbelTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!

# Sublevel sets and Abel inversion

The measure of sublevel sets is determined by integrals with a square root.

## i. Overview

For a positive function `g` and a finite measure `μ` the integrals `∫ √(y - g) / g dμ` as a function
of `y` determine the measures of the sets `g < z`. The integrand is zero where `g` exceeds `y`.

The proof applies the Abel transform, which gives the integrals of `(x - g)₊ / g`. Two more
elementary steps give the integrals of `(x - g)₊`, and their increments are bounded on both sides
by the measures of the sets `g < z`.

## ii. Key results

- `measureReal_lt_eq_of_integral_sqrt_eq` : The sublevel sets have equal measures if the integrals
  are equal.

## iii. Table of contents

- A. Measures of sublevel sets

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

/-!

## A. Measures of sublevel sets

-/

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ} {δ : ℝ}

/-- The Abel transform of a truncated square root. -/
private lemma integral_sqrt_sub_div_sqrt {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, √(t - a) / √(x - t) = Real.pi / 2 * max (x - a) 0 := by
  rcases le_or_gt x a with h | h
  · rw [max_eq_right (by linarith), mul_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp only
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith [ht.2]), zero_div]
  · have hi : IntervalIntegrable (fun t => √(t - a) / √(x - t)) volume 0 x := by
      exact intervalIntegrable_div_sqrt_sub (by fun_prop) hx
    have hsub1 : uIcc 0 a ⊆ uIcc 0 x := by
      rw [uIcc_of_le ha.le, uIcc_of_le hx]
      exact Icc_subset_Icc le_rfl h.le
    have hsub2 : uIcc a x ⊆ uIcc 0 x := by
      rw [uIcc_of_le h.le, uIcc_of_le hx]
      exact Icc_subset_Icc ha.le le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub1)
      (hi.mono_set hsub2), max_eq_left (by linarith)]
    have h1 : ∫ t in (0 : ℝ)..a, √(t - a) / √(x - t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le ha.le] at ht
      simp only
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith [ht.2]), zero_div]
    have h2 := abelTransform_sqrt (x := x - a) (by linarith)
    rw [abelTransform_def] at h2
    have h3 := intervalIntegral.integral_comp_sub_right (a := a) (b := x)
      (fun s => √s / √(x - a - s)) a
    rw [sub_self, h2] at h3
    rw [h1, zero_add, ← h3]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2
    ring

/-- The integrals `∫ √(y - g) / g dμ` determine the integrals of `(x - g)₊ / g`. -/
private lemma integral_integral_sqrt (hg : Continuous g) (hδ : 0 < δ) (hle : ∀ ζ, δ ≤ g ζ) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (∫ ζ, √(t - g ζ) / g ζ ∂μ) / √(x - t) =
      Real.pi / 2 * ∫ ζ, max (x - g ζ) 0 / g ζ ∂μ := by
  have hg0 (ζ : ℝ) : 0 < g ζ := hδ.trans_le (hle ζ)
  have hint : Integrable (Function.uncurry fun t ζ => √(t - g ζ) / g ζ / √(x - t))
      ((volume.restrict (Ioc 0 x)).prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => 1 / √(x - p.1) * 1)
        ((volume.restrict (Ioc 0 x)).prod μ) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
        (intervalIntegrable_div_sqrt_sub continuous_const hx)).mul_prod (integrable_const (1 : ℝ))
    have hc : Continuous fun p : ℝ × ℝ => √(p.1 - g p.2) / g p.2 :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => (hg0 p.2).ne'
    refine (h1.const_mul (√x / δ)).mono'
      (hc.aestronglyMeasurable.mul h1.aestronglyMeasurable |>.congr
        (.of_forall fun p => by simp [Function.uncurry, div_eq_mul_inv])) ?_
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioc 0 x)).prod μ, p.1 ∈ Ioc 0 x :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2] with p hp
    rw [Function.uncurry, Real.norm_of_nonneg (by have := (hg0 p.2).le; positivity), mul_one,
      ← div_eq_mul_one_div]
    have h3 : √(p.1 - g p.2) ≤ √x := Real.sqrt_le_sqrt (by linarith [hp.2, (hg0 p.2).le])
    have := hle p.2
    gcongr
  rw [intervalIntegral.integral_of_le hx]
  simp only [← integral_div]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only
  rw [← intervalIntegral.integral_of_le hx]
  have h1 (t : ℝ) : √(t - g ζ) / g ζ / √(x - t) = (g ζ)⁻¹ * (√(t - g ζ) / √(x - t)) := by ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_sub_div_sqrt (hg0 ζ) hx]
  ring

/-- The truncated difference divided by `g` is bounded. -/
private lemma integrable_max_div (hg : Continuous g) (hδ : 0 < δ) (hle : ∀ ζ, δ ≤ g ζ) (x : ℝ) :
    Integrable (fun ζ => max (x - g ζ) 0 / g ζ) μ := by
  have hg0 (ζ : ℝ) : 0 < g ζ := hδ.trans_le (hle ζ)
  refine Integrable.of_bound (Continuous.aestronglyMeasurable
    (Continuous.div (by fun_prop) hg fun ζ => (hg0 ζ).ne')) (|x| / δ) (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (hg0 ζ).le)]
  have h1 : max (x - g ζ) 0 ≤ |x| :=
    max_le (by linarith [le_abs_self x, (hg0 ζ).le]) (abs_nonneg x)
  have := hle ζ
  gcongr

/-- The truncated difference is bounded. -/
private lemma integrable_max (hg : Continuous g) (hδ : 0 < δ) (hle : ∀ ζ, δ ≤ g ζ) (x : ℝ) :
    Integrable (fun ζ => max (x - g ζ) 0) μ := by
  have hg0 (ζ : ℝ) : 0 < g ζ := hδ.trans_le (hle ζ)
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) |x|
    (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self x, (hg0 ζ).le]) (abs_nonneg x)

/-- The primitive of a truncated difference. -/
private lemma integral_max_sub {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, max (t - a) 0 = max (x - a) 0 ^ 2 / 2 := by
  have hc : Continuous fun t : ℝ => max (t - a) 0 := by fun_prop
  rcases le_or_gt x a with h | h
  · rw [max_eq_right (by linarith), intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [uIcc_of_le hx] at ht
      exact max_eq_right (by linarith [ht.2])
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a x), max_eq_left (by linarith),
      intervalIntegral.integral_congr (g := fun _ => 0) (a := 0) (b := a),
      intervalIntegral.integral_congr (g := fun t => t - a) (a := a) (b := x)]
    · simp only [intervalIntegral.integral_zero, zero_add]
      rw [intervalIntegral.integral_comp_sub_right (fun t => t) a, integral_id]
      ring
    · intro t ht
      rw [uIcc_of_le h.le] at ht
      exact max_eq_left (by linarith [ht.1])
    · intro t ht
      rw [uIcc_of_le ha.le] at ht
      exact max_eq_right (by linarith [ht.2])

/-- The integrals of `(x - g)₊` are determined by the integrals of `(t - g)₊ / g` for `t ≤ x`. -/
private lemma integral_max_eq (hg : Continuous g) (hδ : 0 < δ) (hle : ∀ ζ, δ ≤ g ζ) {x : ℝ}
    (hx : 0 ≤ x) : ∫ ζ, max (x - g ζ) 0 ∂μ = x * (∫ ζ, max (x - g ζ) 0 / g ζ ∂μ) -
      2 * ∫ t in (0 : ℝ)..x, ∫ ζ, max (t - g ζ) 0 / g ζ ∂μ := by
  have hg0 (ζ : ℝ) : 0 < g ζ := hδ.trans_le (hle ζ)
  have hc : Continuous (Function.uncurry fun t ζ => max (t - g ζ) 0 / g ζ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun p => (hg0 p.2).ne'
  have hint : Integrable (Function.uncurry fun t ζ => max (t - g ζ) 0 / g ζ)
      ((volume.restrict (Ioc 0 x)).prod μ) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (x / δ) ?_
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioc 0 x)).prod μ, p.1 ∈ Ioc 0 x :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2] with p hp
    rw [Function.uncurry, Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (hg0 p.2).le)]
    have h1 : max (p.1 - g p.2) 0 ≤ x := max_le (by linarith [hp.2, (hg0 p.2).le]) hx
    have := hle p.2
    gcongr
  have h1 : ∫ t in (0 : ℝ)..x, ∫ ζ, max (t - g ζ) 0 / g ζ ∂μ =
      ∫ ζ, max (x - g ζ) 0 ^ 2 / 2 / g ζ ∂μ := by
    rw [intervalIntegral.integral_of_le hx, integral_integral_swap hint]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_div,
      integral_max_sub (hg0 ζ) hx]
  have h2 (ζ : ℝ) : max (x - g ζ) 0 ^ 2 / 2 / g ζ =
      1 / 2 * (x * (max (x - g ζ) 0 / g ζ) - max (x - g ζ) 0) := by
    have := (hg0 ζ).ne'
    rcases le_total (x - g ζ) 0 with h | h
    · rw [max_eq_right h]
      simp
    · rw [max_eq_left h]
      field_simp
  rw [h1]
  simp only [h2]
  rw [integral_const_mul, integral_sub ((integrable_max_div hg hδ hle x).const_mul x)
    (integrable_max hg hδ hle x), integral_const_mul]
  ring

/-- A lower bound for the difference of the integrals of `(z - g)₊` and `(x - g)₊` in terms of the
measure of a sublevel set. -/
private lemma sub_mul_measureReal_le_integral (hg : Continuous g) (hδ : 0 < δ)
    (hle : ∀ ζ, δ ≤ g ζ) {x z : ℝ} (hx : x < z) :
    (z - x) * μ.real {ζ | g ζ < x} ≤ ∫ ζ, (max (z - g ζ) 0 - max (x - g ζ) 0) ∂μ := by
  have hm : MeasurableSet {ζ | g ζ < x} := (isOpen_lt hg continuous_const).measurableSet
  have h3 : (z - x) * μ.real {ζ | g ζ < x} =
      ∫ ζ, {ζ | g ζ < x}.indicator (fun _ => z - x) ζ ∂μ := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  rw [h3]
  refine integral_mono ((integrable_const _).indicator hm)
    ((integrable_max hg hδ hle z).sub (integrable_max hg hδ hle x)) fun ζ => ?_
  by_cases hζ : g ζ < x
  · simp only [indicator_of_mem (show ζ ∈ {ζ | g ζ < x} from hζ)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · simp only [indicator_of_notMem (show ζ ∉ {ζ | g ζ < x} from hζ)]
    exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))

/-- An upper bound for the difference of the integrals of `(z - g)₊` and `(x - g)₊` in terms of the
measure of a sublevel set. -/
private lemma integral_le_sub_mul_measureReal (hg : Continuous g) (hδ : 0 < δ)
    (hle : ∀ ζ, δ ≤ g ζ) {x z : ℝ} (hx : x < z) :
    ∫ ζ, (max (z - g ζ) 0 - max (x - g ζ) 0) ∂μ ≤ (z - x) * μ.real {ζ | g ζ < z} := by
  have hm : MeasurableSet {ζ | g ζ < z} := (isOpen_lt hg continuous_const).measurableSet
  have h3 : (z - x) * μ.real {ζ | g ζ < z} =
      ∫ ζ, {ζ | g ζ < z}.indicator (fun _ => z - x) ζ ∂μ := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  rw [h3]
  refine integral_mono ((integrable_max hg hδ hle z).sub (integrable_max hg hδ hle x))
    ((integrable_const _).indicator hm) fun ζ => ?_
  by_cases hζ : g ζ < z
  · simp only [indicator_of_mem (show ζ ∈ {ζ | g ζ < z} from hζ)]
    rw [max_eq_left (by linarith)]
    linarith [le_max_left (x - g ζ) 0]
  · simp only [indicator_of_notMem (show ζ ∉ {ζ | g ζ < z} from hζ)]
    rw [max_eq_right (by linarith [not_lt.mp hζ]), max_eq_right (by linarith [not_lt.mp hζ]),
      sub_zero]

/-- One of the two inequalities for the measures of the sublevel sets. -/
private lemma measureReal_lt_le {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (hδ : 0 < δ) (hle₁ : ∀ ζ, δ ≤ g₁ ζ)
    (hle₂ : ∀ ζ, δ ≤ g₂ ζ) {z : ℝ}
    (h : ∀ x ≤ z, ∫ ζ, max (x - g₁ ζ) 0 ∂μ₁ = ∫ ζ, max (x - g₂ ζ) 0 ∂μ₂) :
    μ₁.real {ζ | g₁ ζ < z} ≤ μ₂.real {ζ | g₂ ζ < z} := by
  have key (x : ℝ) (hx : x < z) : μ₁.real {ζ | g₁ ζ < x} ≤ μ₂.real {ζ | g₂ ζ < z} := by
    have e1 := sub_mul_measureReal_le_integral (μ := μ₁) h₁ hδ hle₁ hx
    have e2 := integral_le_sub_mul_measureReal (μ := μ₂) h₂ hδ hle₂ hx
    rw [integral_sub (integrable_max h₁ hδ hle₁ z) (integrable_max h₁ hδ hle₁ x), h z le_rfl,
      h x hx.le, ← integral_sub (integrable_max h₂ hδ hle₂ z) (integrable_max h₂ hδ hle₂ x)] at e1
    exact le_of_mul_le_mul_left (e1.trans e2) (sub_pos.mpr hx)
  -- the set is the increasing union of smaller sublevel sets
  have hlim : Tendsto (fun n : ℕ => μ₁.real {ζ | g₁ ζ < z - 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (μ₁.real {ζ | g₁ ζ < z})) := by
    have hU : {ζ | g₁ ζ < z} = ⋃ n : ℕ, {ζ | g₁ ζ < z - 1 / ((n : ℝ) + 1)} := by
      ext ζ
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hζ
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hζ)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop fun n m hnm ζ hζ => ?_)
    have h3 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by simpa using (Nat.cast_le (α := ℝ)).mpr hnm : (n : ℝ) + 1 ≤ (m : ℝ) + 1)
    simp only [mem_ofPred_eq] at hζ ⊢
    linarith
  exact le_of_tendsto' hlim fun n => key _ (sub_lt_self z (by positivity))

/-- **The sublevel sets from the Abel transform.** Let `g₁` and `g₂` be continuous functions with a
positive lower bound, and let `μ₁` and `μ₂` be finite measures. If the integrals of `√(y - g) / g`
are equal for each `y < Y`, then the sets `g₁ < z` and `g₂ < z` have the same measure for each
`z < Y`. -/
lemma measureReal_lt_eq_of_integral_sqrt_eq {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (hδ : 0 < δ)
    (hle₁ : ∀ ζ, δ ≤ g₁ ζ) (hle₂ : ∀ ζ, δ ≤ g₂ ζ) {Y : ℝ}
    (h : ∀ y < Y, ∫ ζ, √(y - g₁ ζ) / g₁ ζ ∂μ₁ = ∫ ζ, √(y - g₂ ζ) / g₂ ζ ∂μ₂) {z : ℝ} (hz : z < Y) :
    μ₁.real {ζ | g₁ ζ < z} = μ₂.real {ζ | g₂ ζ < z} := by
  have hK (x : ℝ) (hx : 0 ≤ x) (hxY : x < Y) :
      ∫ ζ, max (x - g₁ ζ) 0 / g₁ ζ ∂μ₁ = ∫ ζ, max (x - g₂ ζ) 0 / g₂ ζ ∂μ₂ := by
    have e1 := integral_integral_sqrt (μ := μ₁) h₁ hδ hle₁ hx
    have e2 := integral_integral_sqrt (μ := μ₂) h₂ hδ hle₂ hx
    have e3 : ∫ t in (0 : ℝ)..x, (∫ ζ, √(t - g₁ ζ) / g₁ ζ ∂μ₁) / √(x - t) =
        ∫ t in (0 : ℝ)..x, (∫ ζ, √(t - g₂ ζ) / g₂ ζ ∂μ₂) / √(x - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      rw [h t (ht.2.trans_lt hxY)]
    rw [e1, e2] at e3
    exact mul_left_cancel₀ (by positivity) e3
  have hM (x : ℝ) (hxY : x < Y) : ∫ ζ, max (x - g₁ ζ) 0 ∂μ₁ = ∫ ζ, max (x - g₂ ζ) 0 ∂μ₂ := by
    rcases le_total 0 x with hx | hx
    · rw [integral_max_eq h₁ hδ hle₁ hx, integral_max_eq h₂ hδ hle₂ hx, hK x hx hxY]
      congr 2
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      exact hK t ht.1 (ht.2.trans_lt hxY)
    · have h3 {g : ℝ → ℝ} (hle : ∀ ζ, δ ≤ g ζ) (ζ : ℝ) : max (x - g ζ) 0 = 0 :=
        max_eq_right (by linarith [hle ζ])
      simp only [h3 hle₁, h3 hle₂, integral_zero]
  exact le_antisymm (measureReal_lt_le h₁ h₂ hδ hle₁ hle₂ fun x hx => hM x (hx.trans_lt hz))
    (measureReal_lt_le h₂ h₁ hδ hle₂ hle₁ fun x hx => (hM x (hx.trans_lt hz)).symm)
