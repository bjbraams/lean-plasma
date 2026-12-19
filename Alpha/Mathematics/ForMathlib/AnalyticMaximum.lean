/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!

# An analytic coordinate at a nondegenerate maximum

An analytic change of variable makes a nondegenerate maximum exactly quadratic.

## i. Overview

Let `f` be a real analytic function of a real variable with a nondegenerate maximum at zero. There
is an analytic function `S` with `S 0 = 0` and `f (S x) = f 0 - x²`. The two solutions `s` of
`f s = f 0 - x²` close to zero are thus `S x` and `S (-x)`.

## ii. Key results

- `exists_analytic_coordinate_of_max` : The function `S`, on an interval that depends only on simple
  bounds for `f`.

## iii. Table of contents

- A. The coordinate at a maximum

## iv. References

* None.
-/

@[expose] public section

open Set Filter Topology

/-!

## A. The coordinate at a maximum

-/

/-- A function whose derivative is positive to the left of zero and negative to the right, up to the
distance `r`, is smaller than its value at zero up to this distance. -/
private lemma lt_of_deriv_mul_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f) {r : ℝ}
    (hd : ∀ s, s ≠ 0 → |s| ≤ r → deriv f s * s < 0) {s : ℝ} (hs : |s| ≤ r) (hs0 : s ≠ 0) :
    f s < f 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  rcases lt_or_gt_of_ne hs0 with h | h
  · have hmono : StrictMonoOn f (Icc s 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have h3 := hd t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])
      nlinarith [ht.2]
    exact hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  · have hanti : StrictAntiOn f (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      exact neg_of_mul_neg_left
        (hd t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2.le.trans h2)) ht.1.le
    exact hanti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

/-- A real analytic function that vanishes at zero together with its first derivative is the product
of `s²` and an analytic function. The value of this function at zero is half the second
derivative. -/
private lemma exists_eq_sq_mul_of_deriv_eq_zero {q : ℝ → ℝ} (hq : ∀ s, AnalyticAt ℝ q s)
    (h0 : q 0 = 0) (hd0 : deriv q 0 = 0) : ∃ k : ℝ → ℝ, (∀ s, AnalyticAt ℝ k s) ∧
      (∀ s, q s = s ^ 2 * k s) ∧ deriv (deriv q) 0 = 2 * k 0 := by
  set k : ℝ → ℝ := dslope (dslope q 0) 0 with hk
  have hka (s : ℝ) : AnalyticAt ℝ k s := ((hq s).dslope 0).dslope 0
  have hqk (s : ℝ) : q s = s ^ 2 * k s := by
    have h1 := sub_smul_dslope q 0 s
    have h2 := sub_smul_dslope (dslope q 0) 0 s
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at h1
    rw [dslope_same, hd0, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [← h1, ← h2]
    ring
  refine ⟨k, hka, hqk, ?_⟩
  have h1 (s : ℝ) : deriv q s = 2 * s * k s + s ^ 2 * deriv k s := by
    rw [show q = fun s => s ^ 2 * k s from funext hqk]
    exact ((((hasDerivAt_id' s).fun_pow 2).fun_mul
      (hka s).differentiableAt.hasDerivAt).congr_deriv (by norm_num)).deriv
  rw [funext h1]
  refine HasDerivAt.deriv ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_mul
    (hka 0).differentiableAt.hasDerivAt).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).fun_mul
      (hka 0).deriv.differentiableAt.hasDerivAt))).congr_deriv ?_)
  norm_num

/-- If `e²` is equal to `g` near `s`, and both `e` and the derivative of `g` have the sign of `s`,
then the derivative of `e` is positive. -/
private lemma deriv_pos_of_sq_eventuallyEq {e g : ℝ → ℝ} {g' s : ℝ} (he : DifferentiableAt ℝ e s)
    (hg : HasDerivAt g g' s) (h : (fun t => e t ^ 2) =ᶠ[𝓝 s] g) (hs : 0 < s * e s)
    (hg' : 0 < g' * s) : 0 < deriv e s := by
  have h1 : 2 * e s * deriv e s = g' :=
    ((he.hasDerivAt.fun_pow 2).congr_deriv (by norm_num)).unique (hg.congr_of_eventuallyEq h)
  have h2 : 2 * (s * e s) * deriv e s = g' * s := by linear_combination s * h1
  exact pos_of_mul_pos_right (by rw [h2]; exact hg') (by positivity)

/-- The root of `f 0 - f s` with the sign of `s` is an analytic function with a positive derivative,
if `f` is analytic with a nondegenerate maximum at zero. -/
private lemma exists_analytic_root_of_max {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {r : ℝ}
    (hr : 0 < r) (hd : ∀ s, s ≠ 0 → |s| ≤ r → deriv f s * s < 0) (hdd : deriv (deriv f) 0 < 0) :
    ∃ e : ℝ → ℝ, e 0 = 0 ∧ ∀ s, |s| ≤ r →
      AnalyticAt ℝ e s ∧ e s ^ 2 = f 0 - f s ∧ 0 < deriv e s := by
  have hfd : Differentiable ℝ f := fun s => (hf s (mem_univ s)).differentiableAt
  have hlt (s : ℝ) (hs : |s| ≤ r) (hs0 : s ≠ 0) : f s < f 0 := lt_of_deriv_mul_neg hfd hd hs hs0
  -- the derivative is zero at the maximum
  have hd0 : deriv f 0 = 0 := by
    refine IsLocalMax.deriv_eq_zero ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · exact le_rfl
    · exact (hlt s (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) hs0).le
  -- the difference from the maximum is `s² k(s)`
  have hqd (s : ℝ) : HasDerivAt (fun s => f 0 - f s) (-deriv f s) s :=
    (hfd s).hasDerivAt.const_sub (f 0)
  obtain ⟨k, hka, hqk, hk2⟩ := exists_eq_sq_mul_of_deriv_eq_zero (q := fun s => f 0 - f s)
    (fun s => analyticAt_const.sub (hf s (mem_univ s))) (sub_self _)
    (by rw [(hqd 0).deriv, hd0, neg_zero])
  have hkpos (s : ℝ) (hs : |s| ≤ r) : 0 < k s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [funext fun s => (hqd s).deriv, deriv.fun_neg] at hk2
      linarith
    · have h1 := sub_pos.mpr (hlt s hs hs0)
      rw [hqk] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg s)
  have hsqrt (s : ℝ) (hs : |s| ≤ r) : AnalyticAt ℝ (fun s => √(k s)) s :=
    AnalyticAt.comp (g := Real.sqrt)
      (Real.contDiffAt_sqrt (n := ⊤) (hkpos s hs).ne').analyticAt (hka s)
  have hsq (s : ℝ) (hk : 0 < k s) : (s * √(k s)) ^ 2 = f 0 - f s := by
    rw [hqk, mul_pow, Real.sq_sqrt hk.le]
  refine ⟨fun s => s * √(k s), zero_mul _, fun s hs =>
    ⟨analyticAt_id.mul (hsqrt s hs), hsq s (hkpos s hs), ?_⟩⟩
  have hroot : 0 < √(k s) := Real.sqrt_pos.mpr (hkpos s hs)
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [((hasDerivAt_id' (0 : ℝ)).fun_mul (hsqrt 0 hs).differentiableAt.hasDerivAt).deriv]
    simpa using hroot
  · refine deriv_pos_of_sq_eventuallyEq (analyticAt_id.mul (hsqrt s hs)).differentiableAt (hqd s)
      ?_ ?_ (by linarith [hd s hs0 hs])
    · filter_upwards [(hka s).continuousAt.eventually (lt_mem_nhds (hkpos s hs))] with t ht
      exact hsq t ht
    · rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hs0) hroot

/-- A real function that is analytic with a positive derivative on a closed interval `[a, b]` has an
analytic inverse on each open interval `(p, q)` with `e a ≤ p` and `q ≤ e b`. -/
lemma exists_analytic_inverse_of_deriv_pos {e : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (he : ∀ s ∈ Icc a b, AnalyticAt ℝ e s) (hd : ∀ s ∈ Icc a b, 0 < deriv e s) (hp : e a ≤ p)
    (hq : q ≤ e b) : ∃ S : ℝ → ℝ, AnalyticOnNhd ℝ S (Ioo p q) ∧
      ∀ x ∈ Ioo p q, S x ∈ Ioo a b ∧ e (S x) = x := by
  have hcont : ContinuousOn e (Icc a b) := fun s hs => (he s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn e (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun s hs => hd s (interior_subset hs)
  have hsurj (x : ℝ) (hx : x ∈ Ioo p q) : ∃ s ∈ Ioo a b, e s = x := by
    obtain ⟨s, hs, h1⟩ := intermediate_value_Icc hab hcont
      (show x ∈ Icc (e a) (e b) from ⟨hp.trans hx.1.le, hx.2.le.trans hq⟩)
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, h1⟩
    · rintro rfl
      linarith [hx.1]
    · rintro rfl
      linarith [hx.2]
  choose! S hSmem hS using hsurj
  refine ⟨S, fun x hx => ?_, fun x hx => ⟨hSmem x hx, hS x hx⟩⟩
  -- near `x` the function `S` agrees with the inverse from the inverse function theorem
  have hs := hSmem x hx
  have ha := he (S x) (Ioo_subset_Icc_self hs)
  have hne := (hd (S x) (Ioo_subset_Icc_self hs)).ne'
  have h1 := ha.analyticAt_localInverse hne
  set ℓ := ha.hasStrictDerivAt.localInverse _ _ _ hne with hℓ
  have h2 : ∀ᶠ y in 𝓝 (e (S x)), e (ℓ y) = y := HasStrictFDerivAt.eventually_right_inverse _
  have h3 : ℓ (e (S x)) = S x := HasStrictFDerivAt.localInverse_apply_image _
  have h4 : ∀ᶠ y in 𝓝 (e (S x)), ℓ y ∈ Ioo a b :=
    h1.continuousAt.eventually_mem (by rw [h3]; exact isOpen_Ioo.mem_nhds hs)
  rw [hS x hx] at h1 h2 h4
  refine h1.congr ?_
  filter_upwards [h2, h4, isOpen_Ioo.mem_nhds hx] with y h5 h6 h7
  exact hmono.injOn (Ioo_subset_Icc_self h6) (Ioo_subset_Icc_self (hSmem y h7))
    (h5.trans (hS y h7).symm)

/-- **An analytic coordinate at a maximum.** The function `f` is analytic, its derivative is
positive to the left of zero and negative to the right up to the distance `r`, and the second
derivative at zero is negative. If `f` decreases by at least `c²` up to the distance `r` on both
sides, then there is an analytic function `S` on `(-c, c)` with `f (S x) = f 0 - x²`, where `S x`
has the sign of `x`. -/
lemma exists_analytic_coordinate_of_max {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hd : ∀ s, s ≠ 0 → |s| ≤ r → deriv f s * s < 0)
    (hdd : deriv (deriv f) 0 < 0) (hright : c ^ 2 ≤ f 0 - f r) (hleft : c ^ 2 ≤ f 0 - f (-r)) :
    ∃ S : ℝ → ℝ, AnalyticOnNhd ℝ S (Ioo (-c) c) ∧ S 0 = 0 ∧
      (∀ x ∈ Ioo (-c) c, S x ∈ Ioo (-r) r ∧ f (S x) = f 0 - x ^ 2) ∧
      (∀ x ∈ Ioo 0 c, 0 < S x) ∧ ∀ x ∈ Ioo (-c) 0, S x < 0 := by
  obtain ⟨e, he0, he⟩ := exists_analytic_root_of_max hf hr hd hdd
  have he' (s : ℝ) (hs : s ∈ Icc (-r) r) := he s (abs_le.mpr hs)
  have hemono : StrictMonoOn e (Icc (-r) r) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (he' s hs).1.continuousAt.continuousWithinAt)
      fun s hs => (he' s (interior_subset hs)).2.2
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hu : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have her : c ≤ e r := by
    have h1 := hemono h0 hu hr
    rw [he0] at h1
    refine le_of_sq_le_sq ?_ h1.le
    rw [(he' r hu).2.1]
    exact hright
  have hel : e (-r) ≤ -c := by
    have h1 := hemono hl h0 (neg_lt_zero.mpr hr)
    rw [he0] at h1
    have h2 : c ≤ -e (-r) := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [neg_sq, (he' _ hl).2.1]
      exact hleft
    linarith
  -- the inverse function
  obtain ⟨S, hSa, hS⟩ := exists_analytic_inverse_of_deriv_pos (hl.2) (fun s hs => (he' s hs).1)
    (fun s hs => (he' s hs).2.2) hel her
  have hmem (x : ℝ) (hx : x ∈ Ioo (-c) c) : S x ∈ Icc (-r) r := Ioo_subset_Icc_self (hS x hx).1
  have h0c : (0 : ℝ) ∈ Ioo (-c) c := ⟨by linarith, hc⟩
  refine ⟨S, hSa, hemono.injOn (hmem 0 h0c) h0 ((hS 0 h0c).2.trans he0.symm), fun x hx =>
    ⟨(hS x hx).1, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (he' (S x) (hmem x hx)).2.1
    rw [(hS x hx).2] at h1
    linarith
  · have hx' : x ∈ Ioo (-c) c := ⟨by linarith [hx.1], hx.2⟩
    rw [← hemono.lt_iff_lt h0 (hmem x hx'), he0, (hS x hx').2]
    exact hx.1
  · have hx' : x ∈ Ioo (-c) c := ⟨hx.1, by linarith [hx.2]⟩
    rw [← hemono.lt_iff_lt (hmem x hx') h0, he0, (hS x hx').2]
    exact hx.2
