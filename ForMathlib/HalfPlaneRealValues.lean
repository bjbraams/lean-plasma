/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.IntermediateValue
/-!

# Positive real values of a holomorphic function on the upper half-plane

The boundary values control the positive real values in the open half-plane.

## i. Overview

Let `f` be continuous on the closed upper half-plane, holomorphic on the open upper half-plane and
zero in the limit at infinity. Let `S` be the set of the positive numbers `κ` for which `f u = κ`
has a solution `u` in the open half-plane. The endpoints of `S` are controlled by the values of `f`
on the real axis. This replaces the argument principle in questions about the existence of
solutions.

## ii. Key results

- `exists_real_gt_of_im_pos` : If `S` is not empty then its supremum is the value of `f` at some
  real number, and `S` does not contain its supremum.
- `exists_im_pos_eq_of_mem_Ioo` : If `f` has no value in the interval `(a, b)` on the real axis,
  then `S` contains all of the interval or no part of it.
- `exists_im_pos_eq_near` : A real value at a real number `x` is a limit of elements of `S` if the
  derivative of `f` at `x` is not real. The sign of its imaginary part gives the side.

## iii. Table of contents

- A. Positive real values

## iv. References

* None.
-/

public section

open Complex Filter Topology Set Metric Bornology

/-!

## A. Positive real values

-/

variable {f : ℂ → ℂ}

/-- A function that tends to zero at infinity in the closed upper half-plane is small outside of a
large disc. -/
lemma exists_forall_norm_lt_of_tendsto
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ u : ℂ, 0 ≤ u.im → R < ‖u‖ → ‖f u‖ < ε := by
  have h1 := h0 (ball_mem_nhds 0 hε)
  rw [mem_map, mem_inf_principal, ← comap_norm_atTop, mem_comap] at h1
  obtain ⟨t, ht, hts⟩ := h1
  obtain ⟨R, hR⟩ := mem_atTop_sets.mp ht
  refine ⟨R, fun u hu huR => ?_⟩
  have h2 := hts (hR ‖u‖ huR.le : u ∈ norm ⁻¹' t) hu
  simpa using h2

/-- The part of the closed upper half-plane in a closed ball is compact. -/
lemma isCompact_closedBall_inter_im_nonneg (R : ℝ) :
    IsCompact (closedBall (0 : ℂ) R ∩ {u | 0 ≤ u.im}) :=
  (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_im)

/-- A nonzero limit of values on the open upper half-plane is a value on the closed half-plane. -/
private lemma exists_eq_of_mem_closure (hc : ContinuousOn f {u | 0 ≤ u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ : ℂ} (hκ : κ ≠ 0)
    (h : κ ∈ closure (f '' {u | 0 < u.im})) : ∃ u : ℂ, 0 ≤ u.im ∧ f u = κ := by
  have hκ' : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 (half_pos hκ')
  have hK : IsClosed (f '' (closedBall (0 : ℂ) R ∩ {u | 0 ≤ u.im})) :=
    ((isCompact_closedBall_inter_im_nonneg R).image_of_continuousOn
      (hc.mono inter_subset_right)).isClosed
  have hsub : f '' {u | 0 < u.im} ⊆
      f '' (closedBall (0 : ℂ) R ∩ {u | 0 ≤ u.im}) ∪ closedBall 0 (‖κ‖ / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : 0 < u.im := hu
    by_cases h1 : ‖u‖ ≤ R
    · exact Or.inl ⟨u, ⟨by simpa using h1, hu'.le⟩, rfl⟩
    · exact Or.inr (by simpa using (hR u hu'.le (not_le.mp h1)).le)
  rcases closure_minimal hsub (hK.union isClosed_closedBall) h with ⟨u, hu, hfu⟩ | h1
  · exact ⟨u, hu.2, hfu⟩
  · rw [mem_closedBall_zero_iff] at h1
    linarith

/-- The set of real numbers that are values on the open upper half-plane is open if it has a nonzero
element. -/
private lemma isOpen_setOf_real (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ : ℝ} (hκ : κ ≠ 0)
    (h : ∃ u : ℂ, 0 < u.im ∧ f u = κ) : IsOpen {κ : ℝ | ∃ u : ℂ, 0 < u.im ∧ f u = κ} := by
  have hU : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const continuous_im
  rcases (hd.analyticOnNhd hU).is_constant_or_isOpen
    (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | hopen
  · exfalso
    obtain ⟨u, hu, hfu⟩ := h
    have hwκ : ‖w‖ = |κ| := by rw [← hw u hu, hfu, norm_real, Real.norm_eq_abs]
    obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 (abs_pos.mpr hκ)
    have h1 : 0 < ((|R| + 1 : ℝ) * I : ℂ).im := by
      rw [im_ofReal_mul, I_im, mul_one]
      positivity
    have h2 := hR _ h1.le (by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R])
    rw [hw _ h1, hwκ] at h2
    exact lt_irrefl _ h2
  · exact (hopen _ subset_rfl hU).preimage continuous_ofReal

/-- Let `f` be continuous on the closed upper half-plane, holomorphic on the open half-plane and
zero at infinity. If `f` has a positive real value on the open half-plane, then the supremum of
these values is larger than each of them and is the value of `f` at a real number. -/
lemma exists_real_gt_of_im_pos (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ : ℝ} (hκ : 0 < κ)
    (h : ∃ u : ℂ, 0 < u.im ∧ f u = κ) :
    ∃ x κ₁ : ℝ, f x = κ₁ ∧ κ < κ₁ ∧ ∀ κ' : ℝ, (∃ u : ℂ, 0 < u.im ∧ f u = κ') → κ' < κ₁ := by
  set S := {κ : ℝ | ∃ u : ℂ, 0 < u.im ∧ f u = κ} with hS
  have hopen : IsOpen S := isOpen_setOf_real hd h0 hκ.ne' h
  have hne : S.Nonempty := ⟨κ, h⟩
  have hbdd : BddAbove S := by
    obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 one_pos
    obtain ⟨M, hM⟩ := (isCompact_closedBall_inter_im_nonneg R).exists_bound_of_continuousOn
      (hc.mono inter_subset_right)
    refine ⟨max M 1, ?_⟩
    rintro κ' ⟨u, hu, hfu⟩
    have h1 : κ' ≤ ‖f u‖ := by
      rw [hfu, norm_real]
      exact le_abs_self κ'
    refine h1.trans ?_
    by_cases h2 : ‖u‖ ≤ R
    · exact (hM u ⟨by simpa using h2, le_of_lt hu⟩).trans (le_max_left _ _)
    · exact (hR u (le_of_lt hu) (not_le.mp h2)).le.trans (le_max_right _ _)
  have hlt : ∀ κ' ∈ S, κ' < sSup S := fun κ' hκ' => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen κ' hκ'
    have h1 : κ' + ε / 2 ∈ S := hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    linarith [le_csSup hbdd h1]
  have hpos : 0 < sSup S := hκ.trans (hlt κ h)
  have hcl : ((sSup S : ℝ) : ℂ) ∈ closure (f '' {u | 0 < u.im}) := by
    refine map_mem_closure continuous_ofReal (csSup_mem_closure hne hbdd) ?_
    rintro κ' ⟨u, hu, hfu⟩
    exact ⟨u, hu, hfu⟩
  obtain ⟨u, hu, hfu⟩ := exists_eq_of_mem_closure hc h0 (ofReal_ne_zero.mpr hpos.ne') hcl
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · refine ⟨u.re, sSup S, ?_, hlt κ h, hlt⟩
    rw [← hfu]
    congr 1
    exact Complex.ext (by simp) (by simp [← hu0])
  · exact absurd (hlt _ ⟨u, hu0, hfu⟩) (lt_irrefl _)

/-- Let `f` be continuous on the closed upper half-plane, holomorphic on the open half-plane and
zero at infinity. If no value of `f` on the real axis lies in the interval `(a, b)` of positive
numbers and one element of the interval is a value of `f` on the open half-plane, then all
elements are. -/
lemma exists_im_pos_eq_of_mem_Ioo (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {a b κ κ' : ℝ} (ha : 0 ≤ a)
    (hab : ∀ x : ℝ, ∀ κ ∈ Ioo a b, f x ≠ κ) (hκ : κ ∈ Ioo a b) (hκ' : κ' ∈ Ioo a b)
    (h : ∃ u : ℂ, 0 < u.im ∧ f u = κ) : ∃ u : ℂ, 0 < u.im ∧ f u = κ' := by
  have hopen := isOpen_setOf_real hd h0 (ha.trans_lt hκ.1).ne' h
  refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ⟨κ, hκ, h⟩ ?_ hκ'
  rintro κ₁ ⟨hκ₁, hκ₁'⟩
  have hcl : (κ₁ : ℂ) ∈ closure (f '' {u | 0 < u.im}) := by
    refine map_mem_closure continuous_ofReal hκ₁ ?_
    rintro κ' ⟨u, hu, hfu⟩
    exact ⟨u, hu, hfu⟩
  obtain ⟨u, hu, hfu⟩ :=
    exists_eq_of_mem_closure hc h0 (ofReal_ne_zero.mpr (ha.trans_lt hκ₁'.1).ne') hcl
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · refine absurd ?_ (hab u.re κ₁ hκ₁')
    rw [← hfu]
    congr 1
    exact Complex.ext (by simp) (by simp [← hu0])
  · exact ⟨u, hu0, hfu⟩

/-- For `a ≥ 0` and `b > 0` there is a number `η` between zero and one with `η a < b`. -/
private lemma exists_pos_lt_one_mul_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η * a < b := by
  have hden : 0 < b + a + 1 := by positivity
  refine ⟨b / (b + a + 1), by positivity, ?_, ?_⟩
  · rw [div_lt_one hden]
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith

/-- For a number `c` that is not real and small enough `|θ|` the direction `t (1 + i θ) / c` points
into the upper half-plane if the real number `t` has the sign opposite to that of `Im c`. -/
private lemma im_add_mul_div_pos {x t θ η : ℝ} {c : ℂ} (ht : 0 < -t * c.im)
    (hη : η * |c.re| < |c.im|) (hθ : |θ| ≤ η) : 0 < (x + t * (1 + θ * I) / c : ℂ).im := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at ht
  have ht0 : 0 < |t| := abs_pos.mpr fun h => by simp [h] at ht
  have h1 : (x + t * (1 + θ * I) / c : ℂ).im = (t * θ * c.re + -t * c.im) / normSq c := by
    simp only [add_im, ofReal_im, div_im, mul_im, mul_re, ofReal_re, add_re, one_re, one_im,
      I_re, I_im]
    ring
  have h2 : |t * θ * c.re| < -t * c.im := by
    calc |t * θ * c.re| = |t| * (|θ| * |c.re|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ |t| * (η * |c.re|) := by gcongr
      _ < |t| * |c.im| := by gcongr
      _ = -t * c.im := by rw [← abs_mul, ← abs_neg, ← neg_mul, abs_of_pos ht]
  rw [h1]
  exact div_pos (by linarith [(abs_lt.mp h2).1]) (normSq_pos.mpr hc0)

/-- The points `x + t (1 + i θ) / c` with `|θ| ≤ 1` have at most the distance `2 |t| / |c|` from
`x`. -/
private lemma norm_mul_div_le {t θ : ℝ} (c : ℂ) (hθ : |θ| ≤ 1) :
    ‖(t * (1 + θ * I) / c : ℂ)‖ ≤ 2 * |t| / ‖c‖ := by
  have h3 : ‖(1 + θ * I : ℂ)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    linarith
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, mul_comm 2]
  gcongr

/-- If a continuous function `h` is close to `t (1 + i θ)` for `|θ| ≤ η`, then it has a real value,
and this value is close to `t`. -/
private lemma exists_im_eq_zero_of_norm_sub_le {h : ℝ → ℂ} {t η : ℝ} (ht : t ≠ 0) (hη : 0 < η)
    (hc : ContinuousOn h (Icc (-η) η))
    (herr : ∀ θ : ℝ, |θ| ≤ η → ‖h θ - t * (1 + θ * I)‖ ≤ |t| * η / 2) :
    ∃ θ : ℝ, |θ| ≤ η ∧ (h θ).im = 0 ∧ |(h θ).re - t| ≤ |t| * η / 2 := by
  have him {θ : ℝ} (hθ : |θ| ≤ η) : |t * (h θ).im - t ^ 2 * θ| ≤ t ^ 2 * η / 2 := by
    have h1 := (abs_im_le_norm _).trans (herr θ hθ)
    have h2 : (h θ - t * (1 + θ * I)).im = (h θ).im - t * θ := by
      rw [sub_im, im_ofReal_mul]
      simp
    rw [h2] at h1
    calc |t * (h θ).im - t ^ 2 * θ| = |t| * |(h θ).im - t * θ| := by
          rw [← abs_mul]
          congr 1
          ring
      _ ≤ |t| * (|t| * η / 2) := by gcongr
      _ = t ^ 2 * η / 2 := by
          rw [← sq_abs t]
          ring
  have hηabs : |η| = η := abs_of_pos hη
  have hpos : 0 < t ^ 2 * η := by positivity
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (by linarith : -η ≤ η)
    (continuousOn_const.fun_mul (continuous_im.comp_continuousOn hc) :
      ContinuousOn (fun θ => t * (h θ).im) (Icc (-η) η))
    (show (0 : ℝ) ∈ Icc _ _ from by
      have h1 := abs_le.mp (him (θ := -η) (by rw [abs_neg, hηabs]))
      have h2 := abs_le.mp (him (θ := η) hηabs.le)
      constructor <;> linarith [h1.2, h2.1])
  have hθ' : |θ| ≤ η := abs_le.mpr hθ
  refine ⟨θ, hθ', (mul_eq_zero.mp hθ0).resolve_left ht, ?_⟩
  have h1 := (abs_re_le_norm _).trans (herr θ hθ')
  have h2 : (h θ - t * (1 + θ * I)).re = (h θ).re - t := by
    rw [sub_re, re_ofReal_mul]
    simp
  rwa [h2] at h1

/-- Let `f` be continuous on the open upper half-plane with the real value `κ₀` and the derivative
`c` at the real number `x`. If `c` is not real, then the open half-plane contains points at which
`f` has real values arbitrarily close to `κ₀`. These values are smaller than `κ₀` if `Im c > 0` and
larger if `Im c < 0`. -/
lemma exists_im_pos_eq_near {x κ₀ : ℝ} {c : ℂ} (hc : ContinuousOn f {u | 0 < u.im})
    (hd : HasDerivWithinAt f c {u | 0 < u.im} x) (hx : f x = κ₀) (hci : c.im ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u : ℂ, ∃ κ : ℝ, 0 < u.im ∧ f u = κ ∧ |κ - κ₀| < ε ∧ 0 < (κ₀ - κ) * c.im := by
  have hc0 : c ≠ 0 := fun h => hci (by simp [h])
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hai : 0 < |c.im| := abs_pos.mpr hci
  obtain ⟨η, hη0, hη1, hηc⟩ := exists_pos_lt_one_mul_lt (abs_nonneg c.re) hai
  set ρ : ℝ := η * ‖c‖ / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivWithinAt_iff_isLittleO.mp hd).def hρ0)
  set r : ℝ := min (ε / 2) (δ * ‖c‖ / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrε : r ≤ ε / 2 := min_le_left _ _
  have hrδ : 4 * r ≤ δ * ‖c‖ := by linarith [min_le_right (ε / 2) (δ * ‖c‖ / 4)]
  -- The sign of `t` is such that the direction `t / c` points into the half-plane.
  obtain ⟨t, htr, htc⟩ : ∃ t : ℝ, |t| = r ∧ 0 < -t * c.im := by
    rcases lt_or_gt_of_ne hci with h | h
    · exact ⟨r, abs_of_pos hr0, mul_pos_of_neg_of_neg (by linarith) h⟩
    · exact ⟨-r, by rw [abs_neg, abs_of_pos hr0], mul_pos (by linarith) h⟩
  have ht0 : t ≠ 0 := fun h => by simp [h] at htc
  set g : ℝ → ℂ := fun θ => x + t * (1 + θ * I) / c with hg
  have hgim {θ : ℝ} (hθ : |θ| ≤ η) : 0 < (g θ).im := im_add_mul_div_pos htc hηc hθ
  have herr (θ : ℝ) (hθ : |θ| ≤ η) : ‖f (g θ) - κ₀ - t * (1 + θ * I)‖ ≤ |t| * η / 2 := by
    have h1 : ‖g θ - x‖ ≤ 2 * |t| / ‖c‖ := by
      simpa only [hg, add_sub_cancel_left] using norm_mul_div_le c (hθ.trans hη1.le)
    have h4 : g θ ∈ ball (x : ℂ) δ := by
      rw [mem_ball, dist_eq_norm]
      refine h1.trans_lt ?_
      rw [div_lt_iff₀ hcn]
      linarith
    have h5 := hball ⟨h4, hgim hθ⟩
    have h6 : (g θ - x) • c = t * (1 + θ * I) := by
      simp only [hg, add_sub_cancel_left, smul_eq_mul]
      field_simp
    rw [mem_ofPred_eq, hx, h6] at h5
    refine h5.trans ?_
    calc ρ * ‖g θ - x‖ ≤ ρ * (2 * |t| / ‖c‖) := by gcongr
      _ = |t| * η / 2 := by rw [hρ]; field_simp; ring
  have hgc : ContinuousOn (fun θ => f (g θ) - κ₀) (Icc (-η) η) :=
    (hc.comp (by fun_prop : Continuous g).continuousOn fun θ hθ =>
      hgim (abs_le.mpr hθ)).sub continuousOn_const
  obtain ⟨θ, hθ, him0, hre⟩ := exists_im_eq_zero_of_norm_sub_le ht0 hη0 hgc herr
  rw [sub_im, ofReal_im, sub_zero] at him0
  rw [sub_re, ofReal_re, htr] at hre
  have hrη : r * η < r := by nlinarith
  refine ⟨g θ, (f (g θ)).re, hgim hθ, Complex.ext (by simp) (by simpa using him0), ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub ((f (g θ)).re - κ₀) t
    linarith
  · have h1 : 0 < t * ((f (g θ)).re - κ₀) := by
      rcases abs_cases t with h | h <;> nlinarith [abs_le.mp hre]
    have h2 := mul_pos h1 htc
    nlinarith [sq_nonneg t]
