/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!

# The equation `(∂_ζ + ι ∂_θ) f = g` on the torus at a Liouville number

Smooth right-hand sides without a continuous solution.

## i. Overview

For a Liouville number `ι` the divisors `n + ι m` with integers `m` and `n` are smaller than any
power of `1 / (1 + |m| + |n|)` along a sequence of pairs `(m, n)`. Let `d j` be such a sequence of
positive divisors with `d (j + 1) ≤ d j / 4`. The function `g = ∑ d j cos (m j θ + n j ζ)` is smooth
and its mean value is zero. Along the line through the origin a solution of the equation is
`∑ sin (d j t)` up to a constant. There are arbitrarily large `N` and `t` such that the first `N`
terms are at least `1 / 2` and the sum of the others is bounded. Hence no solution is bounded, and
in particular none is continuous and periodic.

## ii. Key results

- `Liouville.exists_small_divisor` : The small divisors of a Liouville number.
- `exists_sin_ge_of_lacunary` : A common point where many sines are at least `1 / 2`.
- `Liouville.exists_smooth_not_transport` : Smooth data without a bounded solution.
- `Liouville.exists_smooth_not_continuous_transport` : Smooth data without a continuous periodic
  solution.

## iii. Table of contents

- A. A smooth source without a solution

## iv. References

* None.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Real

/-!

## A. A smooth source without a solution

-/

/-- For a Liouville number `ι` there are integers `m ≠ 0` and `n` for which `n + ι m` is positive
and smaller than `ε (1 + |m| + |n|) ^ (-k)`. -/
lemma Liouville.exists_small_divisor {ι : ℝ} (hι : Liouville ι) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℤ, m ≠ 0 ∧ 0 < n + ι * m ∧ (n + ι * m) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k < ε := by
  set K : ℝ := 3 + |ι| with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos hε (pow_pos hK0 k))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨a, b, hb, hne, hlt⟩ := hι (k + s + 1)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hd : |b * ι - a| < 1 / (b : ℝ) ^ (k + s) := by
    have h1 : b * ι - a = b * (ι - a / b) := by field_simp
    rw [h1, abs_mul, abs_of_pos hb0]
    calc (b : ℝ) * |ι - a / b| < b * (1 / (b : ℝ) ^ (k + s + 1)) := by gcongr
      _ = 1 / (b : ℝ) ^ (k + s) := by rw [pow_succ]; field_simp
  have hd0 : 0 < |b * ι - a| := by
    refine abs_pos.mpr fun h => hne ?_
    field_simp
    linarith
  have hd1 : |b * ι - a| < 1 := hd.trans_le (by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hb1.le)
  have ha : |(a : ℝ)| ≤ b * |ι| + 1 := by
    have h1 : (a : ℝ) = b * ι - (b * ι - a) := by ring
    calc |(a : ℝ)| = |b * ι - (b * ι - a)| := by rw [← h1]
      _ ≤ |b * ι| + |b * ι - a| := abs_sub _ _
      _ ≤ b * |ι| + 1 := by rw [abs_mul, abs_of_pos hb0]; linarith
  have hW : 1 + |(b : ℝ)| + |(a : ℝ)| ≤ K * b := by
    rw [abs_of_pos hb0, hK]
    nlinarith
  have hmain : |b * ι - a| * (1 + |(b : ℝ)| + |(a : ℝ)|) ^ k < ε := by
    calc |b * ι - a| * (1 + |(b : ℝ)| + |(a : ℝ)|) ^ k
        ≤ 1 / (b : ℝ) ^ (k + s) * (K * b) ^ k := by gcongr
      _ = K ^ k * (1 / (b : ℝ)) ^ s := by rw [pow_add, mul_pow, one_div_pow]; field_simp
      _ ≤ K ^ k * (1 / 2) ^ s := by gcongr
      _ < K ^ k * (ε / K ^ k) := by gcongr
      _ = ε := by field_simp
  rcases le_total 0 (b * ι - a) with h | h
  · refine ⟨b, -a, by omega, ?_, ?_⟩ <;> push_cast
    · rw [abs_of_nonneg h] at hd0; linarith
    · rw [abs_of_nonneg h] at hmain
      rw [abs_neg, show -(a : ℝ) + ι * b = b * ι - a by ring]
      exact hmain
  · refine ⟨-b, a, by omega, ?_, ?_⟩ <;> push_cast
    · rw [abs_of_nonpos h] at hd0; linarith
    · rw [abs_of_nonpos h] at hmain
      rw [abs_neg, show (a : ℝ) + ι * -b = -(b * ι - a) by ring]
      exact hmain

/-- Let `d` be a sequence of positive numbers with `d (j + 1) ≤ d j / 4`. Each interval of length
`8 π / (3 d N)` has a point `t` at which `sin (d j t) ≥ 1 / 2` for all `j ≤ N`. -/
lemma exists_sin_ge_of_lacunary {d : ℕ → ℝ} (hd : ∀ j, 0 < d j)
    (hd4 : ∀ j, d (j + 1) ≤ d j / 4) (N : ℕ) (x : ℝ) :
    ∃ t, x ≤ t ∧ t ≤ x + 8 * π / 3 / d N ∧ ∀ j ≤ N, 1 / 2 ≤ Real.sin (d j * t) := by
  have hπ := Real.pi_pos
  have hstart (e : ℝ) (he : 0 < e) (x : ℝ) : ∃ y, x ≤ y ∧ y ≤ x + 2 * π / e ∧
      ∀ t, y ≤ t → t ≤ y + 2 * π / 3 / e → 1 / 2 ≤ Real.sin (e * t) := by
    set k : ℤ := ⌈(e * x - π / 6) / (2 * π)⌉
    have h1 : (e * x - π / 6) / (2 * π) ≤ k := Int.le_ceil _
    have h2 : (k : ℝ) < (e * x - π / 6) / (2 * π) + 1 := Int.ceil_lt_add_one _
    rw [div_le_iff₀ (by positivity)] at h1
    have h3 : (k : ℝ) * (2 * π) < e * x - π / 6 + 2 * π := by
      have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < 2 * π)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
    refine ⟨(π / 6 + k * (2 * π)) / e, ?_, ?_, fun t ht1 ht2 => ?_⟩
    · rw [le_div_iff₀ he]; linarith
    · rw [div_le_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']; linarith
    · rw [div_le_iff₀ he] at ht1
      rw [← add_div, le_div_iff₀ he] at ht2
      rw [← Real.sin_sub_int_mul_two_pi _ k, ← Real.cos_sub_pi_div_two, ← Real.cos_abs,
        ← Real.cos_pi_div_three]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_le]
      constructor <;> linarith
  induction N generalizing x with
  | zero =>
    obtain ⟨y, hy1, hy2, hy⟩ := hstart (d 0) (hd 0) x
    refine ⟨y, hy1, hy2.trans ?_, fun j hj => ?_⟩
    · have := hd 0
      gcongr
      linarith
    · rw [Nat.le_zero.mp hj]
      exact hy y le_rfl (le_add_of_nonneg_right (by have := hd 0; positivity))
  | succ N ih =>
    obtain ⟨y, hy1, hy2, hy⟩ := hstart (d (N + 1)) (hd _) x
    obtain ⟨t, ht1, ht2, ht⟩ := ih y
    have h0 := hd N
    have h1 := hd (N + 1)
    have hstep : 8 * π / 3 / d N ≤ 2 * π / 3 / d (N + 1) := by
      rw [div_le_div_iff₀ h0 h1]
      nlinarith [hd4 N]
    refine ⟨t, hy1.trans ht1, ?_, fun j hj => ?_⟩
    · calc t ≤ x + 2 * π / d (N + 1) + 2 * π / 3 / d (N + 1) := by linarith
        _ = x + 8 * π / 3 / d (N + 1) := by ring
    · rcases Nat.le_succ_iff.mp hj with h | h
      · exact ht j h
      · rw [h]
        exact hy t ht1 (ht2.trans (by linarith))

/-- The sum of the sines of a lacunary sequence of frequencies is not bounded. -/
lemma not_bddAbove_tsum_sin_of_lacunary {d : ℕ → ℝ} (hd : ∀ j, 0 < d j)
    (hd4 : ∀ j, d (j + 1) ≤ d j / 4) (C : ℝ) : ∃ t, C < ∑' j, Real.sin (d j * t) := by
  have hπ := Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + 4))
  obtain ⟨t, ht0, ht1, ht⟩ := exists_sin_ge_of_lacunary hd hd4 N 0
  rw [zero_add, le_div_iff₀ (hd N)] at ht1
  have hgeo (j : ℕ) : d (j + (N + 1)) ≤ d N / 4 * (1 / 4) ^ j := by
    induction j with
    | zero => simpa using hd4 N
    | succ j ih =>
      calc d (j + 1 + (N + 1)) = d (j + (N + 1) + 1) := by congr 1; ring
        _ ≤ d (j + (N + 1)) / 4 := hd4 _
        _ ≤ d N / 4 * (1 / 4) ^ j / 4 := by gcongr
        _ = d N / 4 * (1 / 4) ^ (j + 1) := by ring
  have hsg : HasSum (fun j : ℕ => t * (d N / 4 * (1 / 4 : ℝ) ^ j)) (t * (d N / 4 * (4 / 3))) := by
    have h1 : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ j) (4 / 3) := by
      have h := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      rwa [show (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at h
    exact (h1.mul_left (d N / 4)).mul_left t
  have hb (j : ℕ) : ‖Real.sin (d (j + (N + 1)) * t)‖ ≤ t * (d N / 4 * (1 / 4 : ℝ) ^ j) := by
    rw [Real.norm_eq_abs]
    calc |Real.sin (d (j + (N + 1)) * t)| ≤ |d (j + (N + 1)) * t| := Real.abs_sin_le_abs
      _ = d (j + (N + 1)) * t := abs_of_nonneg (mul_nonneg (hd _).le ht0)
      _ ≤ d N / 4 * (1 / 4) ^ j * t := by gcongr; exact hgeo j
      _ = _ := by ring
  have hsum : Summable fun j => Real.sin (d (j + (N + 1)) * t) :=
    .of_norm_bounded hsg.summable hb
  have htail : |∑' j, Real.sin (d (j + (N + 1)) * t)| ≤ t * (d N / 4 * (4 / 3)) :=
    tsum_of_norm_bounded hsg hb
  have hfin : ((N : ℝ) + 1) / 2 ≤ ∑ j ∈ Finset.range (N + 1), Real.sin (d j * t) := by
    calc ((N : ℝ) + 1) / 2 = ∑ _j ∈ Finset.range (N + 1), (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj => ht j (by simpa [Nat.lt_succ_iff] using hj)
  refine ⟨t, ?_⟩
  have hall : Summable fun j => Real.sin (d j * t) := (summable_nat_add_iff (N + 1)).mp hsum
  rw [← hall.sum_add_tsum_nat_add (N + 1)]
  have h1 := neg_abs_le (∑' j, Real.sin (d (j + (N + 1)) * t))
  have h2 : t * (d N / 4 * (4 / 3)) ≤ 8 * π / 9 := by linarith
  have h3 := Real.pi_le_four
  linarith

/-- For a Liouville number `ι` there are pairs `(m j, n j)` whose divisors `n j + ι m j` are
positive, decrease at least by a factor of four, and decay faster than any power of the pair. -/
private lemma exists_divisor_sequence {ι : ℝ} (hι : Liouville ι) :
    ∃ m n : ℕ → ℤ, (∀ j, m j ≠ 0) ∧ (∀ j, 0 < n j + ι * m j) ∧
      (∀ j, n (j + 1) + ι * m (j + 1) ≤ (n j + ι * m j) / 4) ∧
      ∀ j, (n j + ι * m j) * (1 + |(m j : ℝ)| + |(n j : ℝ)|) ^ j ≤ (1 / 2 : ℝ) ^ j := by
  have hex (k : ℕ) (ε : {ε : ℝ // 0 < ε}) : ∃ p : ℤ × ℤ, p.1 ≠ 0 ∧ 0 < p.2 + ι * p.1 ∧
      (p.2 + ι * p.1) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ k < ε := by
    obtain ⟨m, n, h⟩ := hι.exists_small_divisor k ε.2
    exact ⟨(m, n), h⟩
  choose P hP0 hP1 hP2 using hex
  let S : ℕ → {p : ℤ × ℤ // 0 < p.2 + ι * p.1} := fun j => Nat.rec
    ⟨P 0 ⟨1, one_pos⟩, hP1 _ _⟩
    (fun j p => ⟨P (j + 1) ⟨min ((1 / 2) ^ (j + 1)) ((p.1.2 + ι * p.1.1) / 4),
      lt_min (by positivity) (div_pos p.2 (by norm_num))⟩, hP1 _ _⟩) j
  refine ⟨fun j => (S j).1.1, fun j => (S j).1.2, fun j => ?_, fun j => (S j).2, fun j => ?_,
    fun j => ?_⟩
  · cases j <;> exact hP0 _ _
  · have h := (hP2 (j + 1) ⟨min ((1 / 2) ^ (j + 1)) (((S j).1.2 + ι * (S j).1.1) / 4),
      lt_min (by positivity) (div_pos (S j).2 (by norm_num))⟩).le.trans (min_le_right _ _)
    refine le_trans (le_mul_of_one_le_right (S (j + 1)).2.le (one_le_pow₀ ?_)) h
    have := abs_nonneg ((S (j + 1)).1.1 : ℝ)
    have := abs_nonneg ((S (j + 1)).1.2 : ℝ)
    linarith
  · cases j with
    | zero => exact (hP2 0 ⟨1, one_pos⟩).le.trans (pow_zero (1 / 2 : ℝ)).ge
    | succ j =>
      exact (hP2 (j + 1) ⟨min ((1 / 2) ^ (j + 1)) (((S j).1.2 + ι * (S j).1.1) / 4),
        lt_min (by positivity) (div_pos (S j).2 (by norm_num))⟩).le.trans (min_le_left _ _)

/-- A sequence that decays faster than any power of a weight `W j ≥ 1` is summable with each power
of the weight. -/
private lemma summable_mul_pow_of_le_geometric {d W : ℕ → ℝ} (hd : ∀ j, 0 < d j)
    (hW : ∀ j, 1 ≤ W j) (hdec : ∀ j, d j * W j ^ j ≤ (1 / 2 : ℝ) ^ j) (k : ℕ) :
    Summable fun j => d j * W j ^ k := by
  refine (summable_nat_add_iff k).mp (.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_nat_add_iff k).mpr (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))))
  · exact mul_nonneg (hd _).le (pow_nonneg (zero_le_one.trans (hW _)) _)
  · refine le_trans ?_ (hdec (j + k))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW _) (by omega)) (hd _).le

/-- The norm of the linear form `a x + b y` is at most `|a| + |b|`. -/
private lemma norm_smul_fst_add_smul_snd_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have h1 := norm_fst_le p
  have h2 := norm_snd_le p
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  calc ‖a * p.1 + b * p.2‖ ≤ |a| * ‖p.1‖ + |b| * ‖p.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs b]
    _ ≤ |a| * ‖p‖ + |b| * ‖p‖ := by gcongr
    _ = (|a| + |b|) * ‖p‖ := by ring

/-- The derivatives of order `k` of the cosine of a linear form `L` are at most `‖L‖ ^ k`. -/
private lemma norm_iteratedFDeriv_cos_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (k : ℕ) (p : E) : ‖iteratedFDeriv ℝ k (Real.cos ∘ L) p‖ ≤ ‖L‖ ^ k := by
  rw [L.iteratedFDeriv_comp_right Real.contDiff_cos p (le_refl (k : WithTop ℕ∞))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one _ _)

/-- A double cosine series is smooth if its coefficients decay faster than each power of the size
`W j` of the wavevector `(a j, b j)`. -/
private lemma contDiff_tsum_mul_cos {d W a b : ℕ → ℝ} (hd : ∀ j, 0 < d j)
    (hW : ∀ j, |a j| + |b j| ≤ W j) (hs : ∀ k : ℕ, Summable fun j => d j * W j ^ k) :
    ContDiff ℝ ∞ (Function.uncurry fun θ ζ => ∑' j, d j * Real.cos (a j * θ + b j * ζ)) := by
  let L (j : ℕ) : ℝ × ℝ →L[ℝ] ℝ :=
    a j • ContinuousLinearMap.fst ℝ ℝ ℝ + b j • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : (Function.uncurry fun θ ζ => ∑' j, d j * Real.cos (a j * θ + b j * ζ)) =
      fun p => ∑' j, d j • Real.cos (L j p) := by
    funext p
    simp [L, Function.uncurry]
  rw [h1]
  refine contDiff_tsum (v := fun k j => d j * W j ^ k) (fun j => ?_) (fun k _ => hs k)
    fun k j p _ => ?_
  · exact (Real.contDiff_cos.comp (L j).contDiff).const_smul _
  · have hc : ContDiff ℝ k (Real.cos ∘ L j) := Real.contDiff_cos.comp (L j).contDiff
    have h2 := iteratedFDeriv_const_smul_apply (a := d j) (x := p) hc.contDiffAt
    rw [show (fun p => d j • Real.cos (L j p)) = d j • (Real.cos ∘ L j) from rfl, h2, norm_smul,
      Real.norm_eq_abs, abs_of_pos (hd j)]
    refine mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_cos_comp_le (L j) k p).trans ?_)
      (hd j).le
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_smul_fst_add_smul_snd_le _ _).trans (hW j)) k

/-- The terms of a cosine series are bounded by the coefficients. -/
private lemma norm_mul_cos_le {d : ℝ} (hd : 0 < d) (x : ℝ) : ‖d * Real.cos x‖ ≤ d := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hd]
  exact mul_le_of_le_one_right hd.le (Real.abs_cos_le_one _)

/-- A cosine series without terms that are independent of `θ` has the mean value zero on each
circle of constant `ζ`. -/
private lemma integral_tsum_mul_cos_eq_zero {d : ℕ → ℝ} {m n : ℕ → ℤ} (hd : ∀ j, 0 < d j)
    (hs : Summable d) (hm : ∀ j, m j ≠ 0) (ζ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ∑' j, d j * Real.cos (m j * θ + n j * ζ) = 0 := by
  have hterm (θ : ℝ) (j : ℕ) := norm_mul_cos_le (hd j) (m j * θ + n j * ζ)
  have hint (j : ℕ) : ∫ θ in (0 : ℝ)..2 * π, d j * Real.cos (m j * θ + n j * ζ) = 0 := by
    have hmj : (m j : ℝ) ≠ 0 := by exact_mod_cast hm j
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun x => Real.cos x) hmj, integral_cos,
      show (m j : ℝ) * (2 * π) + n j * ζ = m j * 0 + n j * ζ + m j * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi]
    simp
  have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * π)
    (F := fun j θ => d j * Real.cos (m j * θ + n j * ζ))
    (f := fun θ => ∑' j, d j * Real.cos (m j * θ + n j * ζ))
    (fun j _ => d j) (fun j => (by fun_prop : Continuous fun θ : ℝ =>
      d j * Real.cos (m j * θ + n j * ζ)).aestronglyMeasurable)
    (fun j => .of_forall fun θ _ => hterm θ j) (.of_forall fun _ _ => hs)
    intervalIntegrable_const
    (.of_forall fun θ _ => (Summable.of_norm_bounded hs (hterm θ)).hasSum)
  simp only [hint] at h1
  exact h1.unique hasSum_zero

/-- The derivative of the sum of the sines with the frequencies `d j`. -/
private lemma hasDerivAt_tsum_sin {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (hs : Summable d) (t : ℝ) :
    HasDerivAt (fun t => ∑' j, Real.sin (d j * t)) (∑' j, d j * Real.cos (d j * t)) t :=
  hasDerivAt_tsum (𝕜 := ℝ) (y₀ := (0 : ℝ)) hs (g := fun j t => Real.sin (d j * t))
    (g' := fun j t => d j * Real.cos (d j * t))
    (fun j t => by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (d j)).sin)
    (fun j _ => norm_mul_cos_le (hd j) _) (by simp) t

/-- A solution of `(∂_ζ + ι ∂_θ) f = g` is differentiable along the line through the origin. -/
private lemma hasDerivAt_line_of_transport {ι : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ∀ θ ζ, HasDerivAt (fun t => f (θ + ι * t) (ζ + t)) (g θ ζ) 0) (t : ℝ) :
    HasDerivAt (fun t => f (ι * t) t) (g (ι * t) t) t := by
  have h1 : HasDerivAt (fun s => f (ι * t + ι * s) (t + s)) (g (ι * t) t) (t - t) := by
    rw [sub_self]
    exact hf _ _
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
  change f (ι * s) s = f (ι * t + ι * (s - t)) (t + (s - t))
  congr 1 <;> ring

/-- **Small divisors without a solution.** For each Liouville number `ι` there is a smooth function
`g` on the torus with the mean value zero, even on each circle of constant `ζ`, for which the
equation `(∂_ζ + ι ∂_θ) f = g` has no bounded solution. -/
lemma Liouville.exists_smooth_not_transport {ι : ℝ} (hι : Liouville ι) :
    ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧ (∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) ∧
      (∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) ∧ (∀ ζ, ∫ θ in (0 : ℝ)..2 * π, g θ ζ = 0) ∧
      ¬ ∃ f : ℝ → ℝ → ℝ, (∃ C, ∀ θ ζ, |f θ ζ| ≤ C) ∧
        ∀ θ ζ, HasDerivAt (fun t => f (θ + ι * t) (ζ + t)) (g θ ζ) 0 := by
  obtain ⟨m, n, hm, hd, hd4, hdec⟩ := exists_divisor_sequence hι
  set d : ℕ → ℝ := fun j => n j + ι * m j with hddef
  have hsumk := summable_mul_pow_of_le_geometric hd (fun j => by
    linarith [abs_nonneg (m j : ℝ), abs_nonneg (n j : ℝ)]) hdec
  have hsumd : Summable d := by simpa using hsumk 0
  refine ⟨fun θ ζ => ∑' j, d j * Real.cos (m j * θ + n j * ζ),
    contDiff_tsum_mul_cos hd (fun j => by linarith) hsumk, fun θ ζ => ?_, fun θ ζ => ?_,
    integral_tsum_mul_cos_eq_zero hd hsumd hm, ?_⟩
  · refine tsum_congr fun j => ?_
    rw [show (m j : ℝ) * (θ + 2 * π) + n j * ζ = m j * θ + n j * ζ + m j * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  · refine tsum_congr fun j => ?_
    rw [show (m j : ℝ) * θ + n j * (ζ + 2 * π) = m j * θ + n j * ζ + n j * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  · rintro ⟨f, ⟨C, hC⟩, hf⟩
    -- the difference from a sum of sines is constant along the line through the origin
    have hdiff (t : ℝ) : HasDerivAt (fun t => f (ι * t) t - ∑' j, Real.sin (d j * t)) 0 t := by
      refine ((hasDerivAt_line_of_transport hf t).fun_sub
        (hasDerivAt_tsum_sin hd hsumd t)).congr_deriv (sub_eq_zero.mpr (tsum_congr fun j => ?_))
      rw [show (m j : ℝ) * (ι * t) + n j * t = d j * t by simp only [hddef]; ring]
    have hconst (t : ℝ) : f (ι * t) t - ∑' j, Real.sin (d j * t) = f 0 0 := by
      have h1 := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
        (fun t => (hdiff t).deriv) t 0
      simpa using h1
    obtain ⟨t, ht⟩ := not_bddAbove_tsum_sin_of_lacunary hd hd4 (2 * C)
    have h1 := hconst t
    have h2 := (abs_le.mp (hC (ι * t) t)).2
    have h3 := (abs_le.mp (hC 0 0)).1
    linarith

/-- For each Liouville number `ι` there is a smooth function `g` on the torus with the mean value
zero for which `(∂_ζ + ι ∂_θ) f = g` has no continuous periodic solution. -/
lemma Liouville.exists_smooth_not_continuous_transport {ι : ℝ} (hι : Liouville ι) :
    ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧ (∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) ∧
      (∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) ∧ (∀ ζ, ∫ θ in (0 : ℝ)..2 * π, g θ ζ = 0) ∧
      ¬ ∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
        (∀ θ ζ, f (θ + 2 * π) ζ = f θ ζ) ∧ (∀ θ ζ, f θ (ζ + 2 * π) = f θ ζ) ∧
        ∀ θ ζ, HasDerivAt (fun t => f (θ + ι * t) (ζ + t)) (g θ ζ) 0 := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := hι.exists_smooth_not_transport
  refine ⟨g, h1, h2, h3, h4, fun ⟨f, hc, hθ, hζ, hf⟩ => h5 ⟨f, ?_, hf⟩⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun θ ζ => ?_⟩
  have hπ := Real.two_pi_pos
  have hp1 : Function.Periodic (fun θ => f θ ζ) (2 * π) := fun θ => hθ θ ζ
  obtain ⟨θ', hθ', e1⟩ := hp1.exists_mem_Ico₀ hπ θ
  have hp2 : Function.Periodic (f θ') (2 * π) := fun ζ => hζ θ' ζ
  obtain ⟨ζ', hζ', e2⟩ := hp2.exists_mem_Ico₀ hπ ζ
  have h := hC (θ', ζ') ⟨⟨hθ'.1, hθ'.2.le⟩, ⟨hζ'.1, hζ'.2.le⟩⟩
  simp only [Function.uncurry, Real.norm_eq_abs] at h
  rwa [show f θ ζ = f θ' ζ from e1, show f θ' ζ = f θ' ζ' from e2]
