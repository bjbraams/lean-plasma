/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
/-!

# Volterra equations of convolution type

Exponential decay of the solution for a small kernel.

## i. Overview

Let `y t = S t + ∫_0^t K (t - s) y s ds` for `t ≥ 0`, where `S` is bounded by `A exp (-γ t)`. If the
integral of `|K τ| exp (γ τ)` over the half-line is at most `θ < 1`, then `y` is bounded by
`A / (1 - θ) exp (-γ t)`. A negative `γ` gives a bound for exponential growth that holds for every
bounded kernel. It implies uniqueness. If `S` and `K` are bounded and continuous, then a solution
exists. It is the fixed point of a contraction on the bounded continuous functions `exp (-Λ t) y t`
with a large `Λ`.

## ii. Key results

- `norm_le_of_volterra` : The bound for the solution.
- `norm_le_exp_of_volterra` : A solution grows at most exponentially.
- `eqOn_of_volterra` : The solution is unique.
- `exists_volterra_solution_of_bounded` : The solution exists.

## iii. Table of contents

- A. Existence, uniqueness and decay

## iv. References

* None.
-/

public section

open MeasureTheory Set

/-!

## A. Existence, uniqueness and decay

-/

/-- The integral of `φ (t - s)` over `0 ≤ s ≤ t` is at most the integral of a nonnegative function
`φ` over the positive half-line. -/
private lemma intervalIntegral_comp_sub_left_le {φ : ℝ → ℝ} (h0 : ∀ τ, 0 ≤ φ τ)
    (hφ : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => φ (t - s)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, φ (t - s) ≤ ∫ τ in Ioi 0, φ τ := by
  constructor
  · have hφi : IntervalIntegrable φ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hφ.mono_set Ioc_subset_Ioi_self)
    simpa using (hφi.comp_sub_left t).symm
  · rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hφ (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

/-- A continuous solution of a Volterra equation of convolution type decays at the exponential rate
`γ` if the inhomogeneous term does and the norm of the kernel with the weight `exp (γ τ)` is less
than one. -/
lemma norm_le_of_volterra {y S K : ℝ → ℂ} {A γ θ : ℝ} (hy : ContinuousOn y (Ici 0))
    (hS : ∀ t, 0 ≤ t → ‖S t‖ ≤ A * Real.exp (-(γ * t)))
    (hK : IntegrableOn (fun τ => ‖K τ‖ * Real.exp (γ * τ)) (Ioi 0))
    (hθ : ∫ τ in Ioi 0, ‖K τ‖ * Real.exp (γ * τ) ≤ θ) (hθ1 : θ < 1)
    (h : ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ≤ A / (1 - θ) * Real.exp (-(γ * t)) := by
  -- The largest value of `‖y s‖ exp (γ s)` on the interval `[0, t]`.
  have hcont : ContinuousOn (fun s => ‖y s‖ * Real.exp (γ * s)) (Icc 0 t) :=
    (hy.mono Icc_subset_Ici_self).norm.mul (by fun_prop)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hcont
  set M := ‖y t₀‖ * Real.exp (γ * t₀) with hM
  have hM0 : 0 ≤ M := by positivity
  have hle : ∀ s ∈ Icc 0 t, ‖y s‖ * Real.exp (γ * s) ≤ M := fun s hs => hmax hs
  set φ : ℝ → ℝ := fun τ => ‖K τ‖ * Real.exp (γ * τ) with hφ
  obtain ⟨hφi', hφt⟩ := intervalIntegral_comp_sub_left_le (φ := φ) (fun τ => by positivity) hK ht₀.1
  have hint : ‖∫ s in (0 : ℝ)..t₀, K (t₀ - s) * y s‖ ≤ M * θ * Real.exp (-(γ * t₀)) := by
    have h1 : ‖∫ s in (0 : ℝ)..t₀, K (t₀ - s) * y s‖ ≤
        ∫ s in (0 : ℝ)..t₀, M * Real.exp (-(γ * t₀)) * φ (t₀ - s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht₀.1
        (Filter.Eventually.of_forall fun s hs => ?_) (hφi'.const_mul _)
      have h2 := hle s ⟨hs.1.le, hs.2.trans ht₀.2⟩
      have h3 : Real.exp (-(γ * t₀)) * Real.exp (γ * (t₀ - s)) * Real.exp (γ * s) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        congr 1
        ring
      rw [norm_mul]
      calc ‖K (t₀ - s)‖ * ‖y s‖ = ‖K (t₀ - s)‖ * (Real.exp (-(γ * t₀)) *
            Real.exp (γ * (t₀ - s))) * (‖y s‖ * Real.exp (γ * s)) := by
            linear_combination -(‖K (t₀ - s)‖ * ‖y s‖) * h3
        _ ≤ ‖K (t₀ - s)‖ * (Real.exp (-(γ * t₀)) * Real.exp (γ * (t₀ - s))) * M := by gcongr
        _ = M * Real.exp (-(γ * t₀)) * φ (t₀ - s) := by rw [hφ]; ring
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc M * Real.exp (-(γ * t₀)) * ∫ s in (0 : ℝ)..t₀, φ (t₀ - s)
        ≤ M * Real.exp (-(γ * t₀)) * θ := by gcongr; exact hφt.trans hθ
      _ = _ := by ring
  have hMle : M ≤ A + M * θ := by
    have h1 : ‖y t₀‖ ≤ (A + M * θ) * Real.exp (-(γ * t₀)) := by
      rw [h t₀ ht₀.1, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hS t₀ ht₀.1) hint)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (γ * t₀)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← hM] at h2
  have hMA : M ≤ A / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h1 := (hle t (right_mem_Icc.mpr ht)).trans hMA
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(γ * t))).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

/-- The integral of a bounded kernel with a decreasing exponential weight. -/
private lemma integral_weight {K : ℝ → ℂ} {B Λ : ℝ} (hΛ : 0 < Λ) (hKc : ContinuousOn K (Ici 0))
    (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B) :
    IntegrableOn (fun τ => ‖K τ‖ * Real.exp (-Λ * τ)) (Ioi 0) ∧
      ∫ τ in Ioi 0, ‖K τ‖ * Real.exp (-Λ * τ) ≤ B / Λ := by
  have h1 : IntegrableOn (fun τ : ℝ => B * Real.exp (-Λ * τ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul B
  have h2 (τ : ℝ) (hτ : τ ∈ Ioi (0 : ℝ)) :
      ‖K τ‖ * Real.exp (-Λ * τ) ≤ B * Real.exp (-Λ * τ) := by
    gcongr
    exact hK τ (le_of_lt hτ)
  have h3 : IntegrableOn (fun τ => ‖K τ‖ * Real.exp (-Λ * τ)) (Ioi 0) := by
    refine h1.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ => ?_))
    · exact (hKc.mono Ioi_subset_Ici_self).norm.mul (Continuous.continuousOn (by fun_prop))
    · rw [Real.norm_of_nonneg (by positivity)]
      exact h2 τ hτ
  refine ⟨h3, (setIntegral_mono_on h3 h1 measurableSet_Ioi h2).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div,
    div_neg, neg_neg, mul_one_div]

/-- A continuous solution of a Volterra equation with an inhomogeneous term bounded by `A` and a
continuous kernel bounded by `B` is bounded by `2 A exp ((2 B + 1) t)`. -/
lemma norm_le_exp_of_volterra {y S K : ℝ → ℂ} {A B : ℝ} (hy : ContinuousOn y (Ici 0))
    (hKc : ContinuousOn K (Ici 0)) (hS : ∀ t, 0 ≤ t → ‖S t‖ ≤ A) (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B)
    (h : ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ≤ 2 * A * Real.exp ((2 * B + 1) * t) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hS 0 le_rfl)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hK 0 le_rfl)
  obtain ⟨h1, h2⟩ := integral_weight (Λ := 2 * B + 1) (by linarith) hKc hK
  have h3 : B / (2 * B + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have key := norm_le_of_volterra (γ := -(2 * B + 1)) (θ := 1 / 2) (A := A) hy (fun t ht => ?_) h1
    (h2.trans h3) (by norm_num) h ht
  · refine key.trans_eq ?_
    rw [neg_mul, neg_neg]
    ring
  · refine (hS t ht).trans (le_mul_of_one_le_right hA (Real.one_le_exp ?_))
    rw [neg_mul, neg_neg]
    positivity

/-- A Volterra equation with a bounded continuous kernel has at most one continuous solution. -/
lemma eqOn_of_volterra {y z S K : ℝ → ℂ} {B : ℝ} (hy : ContinuousOn y (Ici 0))
    (hz : ContinuousOn z (Ici 0)) (hKc : ContinuousOn K (Ici 0)) (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B)
    (hy' : ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s)
    (hz' : ∀ t, 0 ≤ t → z t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * z s) :
    EqOn y z (Ici 0) := by
  intro t ht
  have hint {w : ℝ → ℂ} (hw : ContinuousOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
      IntervalIntegrable (fun s => K (t - s) * w s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (hKc.comp (t := Ici 0) (Continuous.continuousOn (by fun_prop))
      fun s (hs : s ∈ Icc 0 t) => sub_nonneg.mpr hs.2).mul (hw.mono Icc_subset_Ici_self)
  have key := norm_le_exp_of_volterra (y := fun t => y t - z t) (S := fun _ => 0) (A := 0)
    (hy.sub hz) hKc (by simp) hK (fun t ht => by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub (hint hy ht) (hint hz ht), hy' t ht, hz' t ht]
      ring) ht
  simpa [sub_eq_zero] using key

/-- A bounded function `u` is integrated against a kernel with a bound `B` and the exponential
weight `exp (-Λ t)`. For `2 B ≤ Λ` the result is at most half the bound of `u`. -/
private lemma norm_integral_weight_mul_le {K u : ℝ → ℂ} {B M Λ t : ℝ} (hΛ : 0 < Λ)
    (hBΛ : 2 * B ≤ Λ) (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B) (hu : ∀ s, ‖u s‖ ≤ M) (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, Real.exp (-Λ * max (t - s) 0) * K (max (t - s) 0) * u s‖ ≤ M / 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hK 0 le_rfl)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0)
  have h4 : IntegrableOn (fun τ : ℝ => B * M * Real.exp (-Λ * τ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  obtain ⟨h5, h6⟩ := intervalIntegral_comp_sub_left_le (fun τ => by positivity) h4 ht
  have h1 : ‖∫ s in (0 : ℝ)..t, Real.exp (-Λ * max (t - s) 0) * K (max (t - s) 0) * u s‖ ≤
      ∫ s in (0 : ℝ)..t, B * M * Real.exp (-Λ * (t - s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs => ?_) h5
    have h2 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    rw [max_eq_left h2, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-Λ * (t - s)) * ‖K (t - s)‖ * ‖u s‖ ≤ Real.exp (-Λ * (t - s)) * B * M := by
          gcongr
          · exact hK _ h2
          · exact hu s
      _ = _ := by ring
  refine (h1.trans h6).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div,
    div_neg, neg_neg, mul_one_div, div_le_iff₀ hΛ]
  linarith [mul_le_mul_of_nonneg_left hBΛ hM]

open scoped BoundedContinuousFunction in
/-- A Volterra equation with a bounded continuous inhomogeneous term and a continuous kernel has a
bounded continuous solution if the integral operator reduces the bound of each function by a factor
of two. The solution is the fixed point of a contraction. -/
private lemma exists_volterra_solution_of_contraction {S K : ℝ → ℂ} {A : ℝ} (hSc : Continuous S)
    (hKc : Continuous K) (hS : ∀ t, ‖S t‖ ≤ A)
    (hK : ∀ t, 0 ≤ t → ∀ (u : ℝ → ℂ) (M : ℝ), (∀ s, ‖u s‖ ≤ M) →
      ‖∫ s in (0 : ℝ)..t, K (t - s) * u s‖ ≤ M / 2) :
    ∃ u : ℝ → ℂ, Continuous u ∧
      ∀ t, 0 ≤ t → u t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * u s := by
  have hcont (u : ℝ →ᵇ ℂ) :
      Continuous fun t : ℝ => S t + ∫ s in (0 : ℝ)..max t 0, K (max t 0 - s) * u s := by
    refine hSc.add ?_
    have h1 : Continuous (Function.uncurry fun (t s : ℝ) => K (max t 0 - s) * u s) := by
      have h2 : Continuous fun p : ℝ × ℝ => K (max p.1 0 - p.2) := hKc.comp (by fun_prop)
      exact h2.mul (u.continuous.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h1 (by fun_prop)
  let Φ (u : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ => S t + ∫ s in (0 : ℝ)..max t 0, K (max t 0 - s) * u s) (hcont u) (A + ‖u‖ / 2)
    fun t => (norm_add_le _ _).trans
      (add_le_add (hS t) (hK _ (le_max_right _ _) u _ u.norm_coe_le_norm))
  have hΦ (u : ℝ →ᵇ ℂ) (t : ℝ) :
      Φ u t = S t + ∫ s in (0 : ℝ)..max t 0, K (max t 0 - s) * u s := rfl
  have hlip : ContractingWith (1 / 2) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hi (v : ℝ →ᵇ ℂ) : IntervalIntegrable (fun s => K (max t 0 - s) * v s) volume 0
        (max t 0) :=
      Continuous.intervalIntegrable ((hKc.comp (by fun_prop)).mul v.continuous) _ _
    rw [dist_eq_norm, hΦ, hΦ, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hi u) (hi w)]
    simp only [← mul_sub]
    refine (hK _ (le_max_right _ _) (fun s => u s - w s) (dist u w) fun s => ?_).trans_eq ?_
    · rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist s
    · push_cast
      ring
  obtain ⟨u, hu⟩ : ∃ u, Φ u = u := ⟨_, hlip.fixedPoint_isFixedPt⟩
  refine ⟨u, u.continuous, fun t ht => ?_⟩
  have h1 := hΦ u t
  rwa [hu, max_eq_left ht] at h1

/-- A Volterra equation of convolution type has a continuous solution if the inhomogeneous term and
the kernel are continuous and bounded on the half-line. -/
lemma exists_volterra_solution_of_bounded {S K : ℝ → ℂ} {A B : ℝ} (hSc : ContinuousOn S (Ici 0))
    (hKc : ContinuousOn K (Ici 0)) (hS : ∀ t, 0 ≤ t → ‖S t‖ ≤ A) (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B) :
    ∃ y : ℝ → ℂ, Continuous y ∧
      ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hK 0 le_rfl)
  set Λ : ℝ := 2 * B + 1 with hΛ
  have hΛ0 : 0 < Λ := by linarith
  -- The functions with the weight `exp (-Λ t)`, extended by constants to negative times.
  set S₁ : ℝ → ℂ := fun t => Real.exp (-Λ * max t 0) * S (max t 0) with hS₁
  set K₁ : ℝ → ℂ := fun t => Real.exp (-Λ * max t 0) * K (max t 0) with hK₁
  have hS₁c : Continuous S₁ := Continuous.mul (by fun_prop)
    (hSc.comp_continuous (by fun_prop) fun t => le_max_right t 0)
  have hK₁c : Continuous K₁ := Continuous.mul (by fun_prop)
    (hKc.comp_continuous (by fun_prop) fun t => le_max_right t 0)
  have hS₁b (t : ℝ) : ‖S₁ t‖ ≤ A := by
    rw [hS₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-Λ * max t 0) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      positivity
    calc _ ≤ 1 * A := by gcongr; exact hS _ (le_max_right _ _)
      _ = A := one_mul A
  obtain ⟨u, huc, hu⟩ := exists_volterra_solution_of_contraction hS₁c hK₁c hS₁b
    fun t ht u M hM => norm_integral_weight_mul_le hΛ0 (by linarith) hK hM ht
  -- The weight is removed from the solution.
  refine ⟨fun t => Real.exp (Λ * t) * u t, by fun_prop, fun t ht => ?_⟩
  have h2 (x : ℝ) : ((Real.exp (Λ * x) : ℝ) : ℂ) * ((Real.exp (-Λ * x) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  simp only
  rw [hu t ht, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · simp only [hS₁, max_eq_left ht]
    rw [← mul_assoc, h2, one_mul]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have h3 : ((Real.exp (Λ * t) : ℝ) : ℂ) =
        ((Real.exp (Λ * (t - s)) : ℝ) : ℂ) * ((Real.exp (Λ * s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    simp only [hK₁, max_eq_left (sub_nonneg.mpr hs.2)]
    rw [h3]
    linear_combination (K (t - s) * ((Real.exp (Λ * s) : ℝ) : ℂ) * u s) * h2 (t - s)
