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
  have hfd (s : ℝ) : HasDerivAt f (deriv f s) s :=
    (hf s (mem_univ s)).differentiableAt.hasDerivAt
  have hf'a (s : ℝ) : AnalyticAt ℝ (deriv f) s := (hf s (mem_univ s)).deriv
  -- the derivative is zero at the maximum
  have hd0 : deriv f 0 = 0 := by
    have h1 : Tendsto (deriv f) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      (hf'a 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (deriv f) (𝓝[<] 0) (𝓝 (deriv f 0)) :=
      (hf'a 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto h1 ?_) (ge_of_tendsto h2 ?_)
    · filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have h3 := hd s hs.1.ne' (by rw [abs_of_pos hs.1]; exact hs.2.le)
      exact (neg_of_mul_neg_left h3 hs.1.le).le
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr)] with s hs
      have h3 := hd s hs.2.ne (by rw [abs_of_neg hs.2]; linarith [hs.1])
      nlinarith [hs.2]
  -- the difference from the maximum is `s² k(s)`
  set q : ℝ → ℝ := fun s => f 0 - f s with hq
  have hqa (s : ℝ) : AnalyticAt ℝ q s := analyticAt_const.sub (hf s (mem_univ s))
  have hqd (s : ℝ) : HasDerivAt q (-deriv f s) s := (hfd s).const_sub (f 0)
  set k : ℝ → ℝ := dslope (dslope q 0) 0 with hk
  have hka (s : ℝ) : AnalyticAt ℝ k s := ((hqa s).dslope 0).dslope 0
  have hqk (s : ℝ) : q s = s ^ 2 * k s := by
    have h1 := sub_smul_dslope q 0 s
    have h2 := sub_smul_dslope (dslope q 0) 0 s
    have h3 : dslope q 0 0 = 0 := by rw [dslope_same, (hqd 0).deriv, hd0, neg_zero]
    have h4 : q 0 = 0 := sub_self _
    rw [h4, sub_zero, sub_zero, smul_eq_mul] at h1
    rw [h3, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [← h1, ← h2]
    ring
  have hk0 : 0 < k 0 := by
    have h1 (s : ℝ) : -deriv f s = 2 * s * k s + s ^ 2 * deriv k s := by
      have h2 : HasDerivAt q (2 * s * k s + s ^ 2 * deriv k s) s := by
        rw [show q = fun s => s ^ 2 * k s from funext hqk]
        exact (((hasDerivAt_id' s).fun_pow 2).fun_mul
          (hka s).differentiableAt.hasDerivAt).congr_deriv (by norm_num)
      exact (hqd s).unique h2
    have h3 : HasDerivAt (fun s => -deriv f s) (-deriv (deriv f) 0) 0 :=
      (hf'a 0).differentiableAt.hasDerivAt.fun_neg
    rw [funext h1] at h3
    have h4 : HasDerivAt (fun s => 2 * s * k s + s ^ 2 * deriv k s) (2 * k 0) 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_mul
        (hka 0).differentiableAt.hasDerivAt).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).fun_mul
          (hka 0).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
      norm_num
    linarith [h3.unique h4]
  -- the sign of the difference
  have hanti : StrictAntiOn f (Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s _ => (hfd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    exact neg_of_mul_neg_left (hd s hs.1.ne' (by rw [abs_of_pos hs.1]; exact hs.2.le)) hs.1.le
  have hmono : StrictMonoOn f (Icc (-r) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hfd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have h3 := hd s hs.2.ne (by rw [abs_of_neg hs.2]; linarith [hs.1])
    nlinarith [hs.2]
  have hqpos (s : ℝ) (hs : |s| ≤ r) (hs0 : s ≠ 0) : 0 < q s := by
    obtain ⟨h1, h2⟩ := abs_le.mp hs
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact sub_pos.mpr (hmono ⟨h1, h.le⟩ ⟨by linarith, le_rfl⟩ h)
    · exact sub_pos.mpr (hanti ⟨le_rfl, hr.le⟩ ⟨h.le, h2⟩ h)
  have hkpos (s : ℝ) (hs : |s| ≤ r) : 0 < k s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hk0
    · have h1 := hqpos s hs hs0
      rw [hqk] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg s)
  -- the coordinate
  set e : ℝ → ℝ := fun s => s * √(k s) with he
  have hea (s : ℝ) (hs : |s| ≤ r) : AnalyticAt ℝ e s := by
    refine analyticAt_id.mul ?_
    have h1 : AnalyticAt ℝ Real.sqrt (k s) :=
      (Real.contDiffAt_sqrt (n := ⊤) (hkpos s hs).ne').analyticAt
    exact h1.comp (hka s)
  have hesq (s : ℝ) (hs : |s| ≤ r) : e s ^ 2 = q s := by
    rw [he, hqk]
    simp only [mul_pow, Real.sq_sqrt (hkpos s hs).le]
  have hepos (s : ℝ) (hs : |s| ≤ r) : 0 < deriv e s := by
    have h1 := (hea s hs).differentiableAt.hasDerivAt
    rcases eq_or_ne s 0 with rfl | hs0
    · have h2 : AnalyticAt ℝ (fun s => √(k s)) 0 :=
        AnalyticAt.comp (g := Real.sqrt)
          (Real.contDiffAt_sqrt (n := ⊤) hk0.ne').analyticAt (hka 0)
      have h3 : HasDerivAt e (√(k 0)) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).fun_mul h2.differentiableAt.hasDerivAt).congr_deriv (by simp)
      rw [h3.deriv]
      exact Real.sqrt_pos.mpr hk0
    · -- the derivative of `√(k s)` follows from that of `q`
      have h2 : HasDerivAt (fun s => s ^ 2 * k s) (-deriv f s) s := by
        rw [← show q = fun s => s ^ 2 * k s from funext hqk]
        exact hqd s
      have h3 : HasDerivAt (fun s => e s ^ 2) (2 * e s * deriv e s) s :=
        (h1.fun_pow 2).congr_deriv (by norm_num)
      have h4 : (fun s => e s ^ 2) =ᶠ[𝓝 s] fun s => s ^ 2 * k s := by
        filter_upwards [(hka s).continuousAt.eventually (lt_mem_nhds (hkpos s hs))] with t ht
        simp only [he, mul_pow, Real.sq_sqrt ht.le]
      have h5 := h3.unique (h2.congr_of_eventuallyEq h4)
      have h6 := hd s hs0 hs
      have h7 : 0 < √(k s) := Real.sqrt_pos.mpr (hkpos s hs)
      have h8 : 2 * (s ^ 2 * √(k s)) * deriv e s = -(deriv f s * s) := by
        have : e s = s * √(k s) := rfl
        rw [this] at h5
        linear_combination s * h5
      have h9 : 0 < 2 * (s ^ 2 * √(k s)) := by positivity
      exact pos_of_mul_pos_right (by rw [h8]; linarith) h9.le
  have hmem {s : ℝ} (hs : s ∈ Icc (-r) r) : |s| ≤ r := abs_le.mpr hs
  have hecont : ContinuousOn e (Icc (-r) r) := fun s hs =>
    (hea s (hmem hs)).continuousAt.continuousWithinAt
  have hemono : StrictMonoOn e (Icc (-r) r) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hecont fun s hs =>
      hepos s (hmem (interior_subset hs))
  have hrr : -r ≤ r := by linarith
  have hlarge {s : ℝ} (hs : |s| = r) (hfs : c ^ 2 ≤ f 0 - f s) : c ≤ |e s| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, hesq s hs.le]
    exact hfs
  have her : c ≤ e r := by
    have h1 := hlarge (abs_of_pos hr) hright
    rwa [abs_of_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg _))] at h1
  have hel : e (-r) ≤ -c := by
    have h1 := hlarge (by rw [abs_neg, abs_of_pos hr]) hleft
    rw [abs_of_nonpos (by
      have := mul_nonneg hr.le (Real.sqrt_nonneg (k (-r)))
      simp only [he]
      linarith)] at h1
    linarith
  -- the inverse function
  have hsurj (x : ℝ) (hx : x ∈ Ioo (-c) c) : ∃ s ∈ Ioo (-r) r, e s = x := by
    obtain ⟨s, hs, h1⟩ := intermediate_value_Icc hrr hecont
      (show x ∈ Icc (e (-r)) (e r) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, h1⟩
    · rintro rfl
      linarith [hx.1]
    · rintro rfl
      linarith [hx.2]
  choose! S hSmem hS using hsurj
  have he0 : e 0 = 0 := by simp [he]
  have h0c : (0 : ℝ) ∈ Ioo (-c) c := ⟨by linarith, hc⟩
  have hS0 : S 0 = 0 := hemono.injOn (Ioo_subset_Icc_self (hSmem 0 h0c)) ⟨by linarith, hr.le⟩
    ((hS 0 h0c).trans he0.symm)
  refine ⟨S, fun x hx => ?_, hS0, fun x hx => ⟨hSmem x hx, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have hs := hSmem x hx
    have ha := hea (S x) (hmem (Ioo_subset_Icc_self hs))
    have hne := (hepos (S x) (hmem (Ioo_subset_Icc_self hs))).ne'
    have h1 := ha.analyticAt_localInverse hne
    set ℓ := ha.hasStrictDerivAt.localInverse _ _ _ hne with hℓ
    have h2 : ∀ᶠ y in 𝓝 (e (S x)), e (ℓ y) = y :=
      HasStrictFDerivAt.eventually_right_inverse _
    have h3 : ℓ (e (S x)) = S x := HasStrictFDerivAt.localInverse_apply_image _
    have h4 : ∀ᶠ y in 𝓝 (e (S x)), ℓ y ∈ Ioo (-r) r :=
      h1.continuousAt.eventually_mem (by rw [h3]; exact isOpen_Ioo.mem_nhds hs)
    rw [hS x hx] at h1 h2 h4
    refine h1.congr ?_
    filter_upwards [h2, h4, isOpen_Ioo.mem_nhds hx] with y h5 h6 h7
    exact hemono.injOn (Ioo_subset_Icc_self h6) (Ioo_subset_Icc_self (hSmem y h7))
      (h5.trans (hS y h7).symm)
  · have h1 := hesq (S x) (hmem (Ioo_subset_Icc_self (hSmem x hx)))
    rw [hS x hx] at h1
    simp only [hq] at h1
    linarith
  · have hx' : x ∈ Ioo (-c) c := ⟨by linarith [hx.1], hx.2⟩
    by_contra hcon
    have h1 := hemono.monotoneOn (Ioo_subset_Icc_self (hSmem x hx')) ⟨by linarith, hr.le⟩
      (not_lt.mp hcon)
    rw [hS x hx', he0] at h1
    linarith [hx.1]
  · have hx' : x ∈ Ioo (-c) c := ⟨hx.1, by linarith [hx.2]⟩
    by_contra hcon
    have h1 := hemono.monotoneOn ⟨by linarith, hr.le⟩ (Ioo_subset_Icc_self (hSmem x hx'))
      (not_lt.mp hcon)
    rw [hS x hx', he0] at h1
    linarith [hx.2]
