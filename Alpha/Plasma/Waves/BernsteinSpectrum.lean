/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.BernsteinModes
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
/-!

# The spectrum of the Bernstein modes

There is one wave frequency in each interval between harmonics of the gyrofrequency.

## i. Overview

The dielectric function of electrostatic waves across a magnetic field in a Maxwellian plasma is

`1 - (1 / κ) ∑ⱼ exp (-b) I_|j|(b) (j Ω)² / (ω² - (j Ω)²)`,

with `κ = k² λ_D²` and `b = k² T / (m Ω²)`. Its zeros are the frequencies of the Bernstein modes.
All weights are positive. On the real axis each term therefore decreases between two successive
harmonics of the gyrofrequency. The sum takes every real value once between `n |Ω|` and
`(n + 1) |Ω|` if `n ≥ 1`, so that there is exactly one mode with a frequency in this interval. Below
`|Ω|` the dielectric function is greater than one, and there is no mode.

If `ω²` is not real, then the imaginary parts of all terms have the same sign. The dielectric
function therefore has no complex zeros.

The dielectric function is derived from the linearized Vlasov equation in
`Alpha.Plasma.Waves.BernsteinModes` for frequencies in the upper half-plane. There it has no zeros,
so that no such wave grows. The modes are found here as zeros of the function on the real axis. That
they belong to solutions of the linearized equations is not proved.

## ii. Key results

- `Plasma.existsUnique_bernsteinMode` : There is one mode between two successive harmonics.
- `Plasma.exists_mem_Ioo_of_bernsteinDielectric_eq_zero` : There are no other modes.

## iii. Table of contents

- A. The sum over the harmonics
- B. The modes between the harmonics
- C. The reality of the frequencies

## iv. References

* I. B. Bernstein, Waves in a plasma in a magnetic field, Physical Review 109, 10 (1958).
  [ref: bernstein_1958]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Filter Set Topology

variable {κ b Ω : ℝ}

/-!

## A. The sum over the harmonics

-/

/-- The function `(j Ω)² / (x² - (j Ω)²)` of a real frequency `x`. -/
noncomputable def realHarmonicCoeff (Ω x : ℝ) (j : ℤ) : ℝ := (j * Ω) ^ 2 / (x ^ 2 - (j * Ω) ^ 2)

/-- The sum `∑ⱼ exp (-b) I_|j|(b) (j Ω)² / (x² - (j Ω)²)` for a real frequency `x`. -/
noncomputable def harmonicSum (b Ω x : ℝ) : ℝ :=
  ∑' j : ℤ, besselWeight b j * realHarmonicCoeff Ω x j

/-- The weights are positive. -/
lemma besselWeight_pos (hb : 0 < b) (n : ℤ) : 0 < besselWeight b n := by
  rw [besselWeight_def]
  exact mul_pos (Real.exp_pos _)
    (Real.besselI_pos (neg_one_lt_zero.trans_le n.natAbs.cast_nonneg) hb)

/-- The series over the harmonics converges absolutely. -/
lemma summable_besselWeight_mul_harmonicCoeff (hΩ : Ω ≠ 0) {ω : ℂ} (hω : ∀ j : ℤ, ω ≠ j * Ω) :
    Summable fun j : ℤ => (besselWeight b j : ℂ) * harmonicCoeff Ω ω j := by
  have h1 := (summable_besselWeight_mul_resonance hΩ b ω).of_norm
  have h2 := (Equiv.neg ℤ).summable_iff.mpr h1
  have h3 : Summable fun j : ℤ => (besselWeight b j : ℂ) :=
    (hasSum_ofReal.mpr (hasSum_besselWeight b)).summable
  refine (((h1.add h2).div_const 2).sub h3).congr fun j => ?_
  have h4 : ω - j * Ω ≠ 0 := sub_ne_zero.mpr (hω j)
  have h5 : ω + j * Ω ≠ 0 := fun h => hω (-j) (by
    push_cast
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h)
  have h6 : ω ^ 2 - (j * Ω) ^ 2 = (ω - j * Ω) * (ω + j * Ω) := by ring
  simp only [Function.comp_apply, Equiv.neg_apply, besselWeight_neg, harmonicCoeff, h6]
  push_cast
  rw [neg_mul, sub_neg_eq_add]
  field_simp
  ring

/-- A frequency between two harmonics is not a harmonic. -/
lemma ne_harmonic_of_mem_Ioo {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|)) (j : ℤ) :
    x ^ 2 ≠ (j * Ω) ^ 2 := by
  have h0 : 0 ≤ (n : ℝ) * |Ω| := by positivity
  have hx0 : 0 < x := h0.trans_lt hx.1
  have hΩ : 0 < |Ω| := by nlinarith [hx.1, hx.2]
  intro h
  have h1 : x = |(j : ℝ)| * |Ω| := by
    rw [← abs_mul, ← abs_of_pos hx0]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp h
  rw [h1] at hx
  have h2 : (n : ℝ) < |(j : ℝ)| := lt_of_mul_lt_mul_right hx.1 hΩ.le
  have h3 : |(j : ℝ)| < n + 1 := lt_of_mul_lt_mul_right hx.2 hΩ.le
  have h4 : ((n : ℤ) : ℝ) < (|j| : ℤ) := by exact_mod_cast h2
  have h5 : ((|j| : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by exact_mod_cast h3
  have h6 := Int.cast_lt.mp h4
  have h7 := Int.cast_lt.mp h5
  omega

/-- The complex coefficients have real values at real frequencies. -/
lemma harmonicCoeff_ofReal (Ω x : ℝ) (j : ℤ) :
    harmonicCoeff Ω (x : ℂ) j = (realHarmonicCoeff Ω x j : ℂ) := by
  rw [harmonicCoeff, realHarmonicCoeff]
  push_cast
  rfl

/-- The real series converges. -/
lemma summable_besselWeight_mul_realHarmonicCoeff (hΩ : Ω ≠ 0) {x : ℝ}
    (hx : ∀ j : ℤ, x ^ 2 ≠ (j * Ω) ^ 2) :
    Summable fun j : ℤ => besselWeight b j * realHarmonicCoeff Ω x j := by
  have h1 := summable_besselWeight_mul_harmonicCoeff (b := b) hΩ (ω := x) fun j h => hx j (by
    have h2 : x = j * Ω := by exact_mod_cast h
    rw [h2])
  simp only [harmonicCoeff_ofReal] at h1
  exact_mod_cast h1

/-- The dielectric function at a real frequency. -/
lemma bernsteinDielectric_ofReal (hΩ : Ω ≠ 0) {x : ℝ} (hx : ∀ j : ℤ, x ^ 2 ≠ (j * Ω) ^ 2) :
    bernsteinDielectric κ b Ω x = ((1 - harmonicSum b Ω x / κ : ℝ) : ℂ) := by
  rw [bernsteinDielectric_eq_tsum hΩ κ b fun j h => hx j (by
    have h2 : x = j * Ω := by exact_mod_cast h
    rw [h2])]
  simp only [harmonicCoeff_ofReal, harmonicSum]
  push_cast
  rfl

/-- Each coefficient decreases between two successive harmonics. -/
lemma realHarmonicCoeff_le {n : ℕ} {x y : ℝ} (hx : x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|))
    (hy : y ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|)) (hxy : x ≤ y) (j : ℤ) :
    realHarmonicCoeff Ω y j ≤ realHarmonicCoeff Ω x j := by
  have h0 : 0 ≤ (n : ℝ) * |Ω| := by positivity
  have hx0 : 0 < x := h0.trans_lt hx.1
  have hΩ : 0 < |Ω| := by nlinarith [hx.1, hx.2]
  have hsq : (j * Ω) ^ 2 = (|(j : ℝ)| * |Ω|) ^ 2 := by rw [← abs_mul, sq_abs]
  have hxy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0.le hxy 2
  rw [realHarmonicCoeff, realHarmonicCoeff]
  rcases le_or_gt |j| (n : ℤ) with hj | hj
  · have h1 : |(j : ℝ)| ≤ n := by exact_mod_cast hj
    have h2 : (j * Ω) ^ 2 < x ^ 2 := by
      rw [hsq]
      exact pow_lt_pow_left₀ ((mul_le_mul_of_nonneg_right h1 hΩ.le).trans_lt hx.1)
        (by positivity) two_ne_zero
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · have h1 : (n : ℝ) + 1 ≤ |(j : ℝ)| := by exact_mod_cast hj
    have h2 : y ^ 2 < (j * Ω) ^ 2 := by
      rw [hsq]
      exact pow_lt_pow_left₀ (hy.2.trans_le (mul_le_mul_of_nonneg_right h1 hΩ.le))
        (hx0.le.trans hxy) two_ne_zero
    rw [← neg_le_neg_iff, ← div_neg, ← div_neg, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

/-- The sum over the harmonics decreases at least as much as each of its terms. -/
lemma mul_sub_le_harmonicSum_sub (hb : 0 < b) (hΩ : Ω ≠ 0) {n : ℕ} {x y : ℝ}
    (hx : x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|)) (hy : y ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|))
    (hxy : x ≤ y) (j : ℤ) :
    besselWeight b j * (realHarmonicCoeff Ω x j - realHarmonicCoeff Ω y j) ≤
      harmonicSum b Ω x - harmonicSum b Ω y := by
  have h1 := summable_besselWeight_mul_realHarmonicCoeff (b := b) hΩ (ne_harmonic_of_mem_Ioo hx)
  have h2 := summable_besselWeight_mul_realHarmonicCoeff (b := b) hΩ (ne_harmonic_of_mem_Ioo hy)
  rw [harmonicSum, harmonicSum, ← h1.tsum_sub h2, mul_sub]
  refine (h1.sub h2).le_tsum j fun i _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (besselWeight_pos hb i).le (sub_nonneg.mpr (realHarmonicCoeff_le hx hy hxy i))

/-!

## B. The modes between the harmonics

-/

/-- The sum decreases strictly between two successive harmonics. -/
lemma strictAntiOn_harmonicSum (hb : 0 < b) (hΩ : Ω ≠ 0) (n : ℕ) :
    StrictAntiOn (harmonicSum b Ω) (Ioo (n * |Ω|) ((n + 1) * |Ω|)) := by
  intro x hx y hy hxy
  have h1 := mul_sub_le_harmonicSum_sub hb hΩ hx hy hxy.le (n + 1)
  have hx0 : 0 < x := (by positivity : 0 ≤ (n : ℝ) * |Ω|).trans_lt hx.1
  have h2 : y ^ 2 < (((n + 1 : ℤ) : ℝ) * Ω) ^ 2 := by
    rw [← sq_abs (((n + 1 : ℤ) : ℝ) * Ω), abs_mul]
    refine pow_lt_pow_left₀ (hy.2.trans_le (le_of_eq ?_)) (hx0.trans hxy).le two_ne_zero
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  have h3 : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx0.le two_ne_zero
  have h4 : realHarmonicCoeff Ω y (n + 1) < realHarmonicCoeff Ω x (n + 1) := by
    rw [realHarmonicCoeff, realHarmonicCoeff, ← neg_lt_neg_iff, ← div_neg, ← div_neg, neg_sub,
      neg_sub]
    exact div_lt_div_of_pos_left ((sq_nonneg y).trans_lt h2) (by linarith) (by linarith)
  have h5 := mul_pos (besselWeight_pos hb (n + 1)) (sub_pos.mpr h4)
  linarith

/-- The sum is a continuous function between two successive harmonics. -/
lemma continuousOn_harmonicSum (hΩ : Ω ≠ 0) (n : ℕ) :
    ContinuousOn (harmonicSum b Ω) (Ioo (n * |Ω|) ((n + 1) * |Ω|)) := by
  intro x hx
  obtain ⟨c, hc1, hc2⟩ := exists_between hx.1
  obtain ⟨d, hd1, hd2⟩ := exists_between hx.2
  have hc : c ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) := ⟨hc1, hc2.trans hx.2⟩
  have hd : d ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) := ⟨hx.1.trans hd1, hd2⟩
  have hsub {y : ℝ} (hy : y ∈ Icc c d) : y ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) :=
    ⟨hc1.trans_le hy.1, hy.2.trans_lt hd2⟩
  have hs := (summable_besselWeight_mul_realHarmonicCoeff (b := b) hΩ
    (ne_harmonic_of_mem_Ioo hc)).abs.add (summable_besselWeight_mul_realHarmonicCoeff (b := b) hΩ
      (ne_harmonic_of_mem_Ioo hd)).abs
  have h1 : ContinuousOn (harmonicSum b Ω) (Icc c d) := by
    refine continuousOn_tsum (fun j y hy => ?_) hs fun j y hy => ?_
    · refine ContinuousAt.continuousWithinAt ?_
      unfold realHarmonicCoeff
      have h2 : y ^ 2 - (j * Ω) ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_harmonic_of_mem_Ioo (hsub hy) j)
      exact continuousAt_const.mul (continuousAt_const.div (by fun_prop) h2)
    · have h2 := realHarmonicCoeff_le (hsub hy) hd hy.2 j
      have h3 := realHarmonicCoeff_le hc (hsub hy) hy.1 j
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
      · linarith [neg_abs_le (realHarmonicCoeff Ω d j), abs_nonneg (realHarmonicCoeff Ω c j)]
      · linarith [le_abs_self (realHarmonicCoeff Ω c j), abs_nonneg (realHarmonicCoeff Ω d j)]
  exact (h1.continuousAt (Icc_mem_nhds hc2 hd1)).continuousWithinAt

/-- The coefficient of the harmonic `n` is unbounded above this harmonic. -/
private lemma tendsto_realHarmonicCoeff_right {a : ℝ} {j : ℤ} (ha : 0 < a)
    (hj : (j * Ω) ^ 2 = a ^ 2) :
    Tendsto (fun x => realHarmonicCoeff Ω x j) (𝓝[>] a) atTop := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 - a ^ 2) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have hc : Continuous fun x : ℝ => x ^ 2 - a ^ 2 := by fun_prop
      simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    · exact sub_pos.mpr (pow_lt_pow_left₀ hx ha.le two_ne_zero)
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (pow_pos ha 2)
  refine h2.congr fun x => ?_
  rw [realHarmonicCoeff, hj, div_eq_mul_inv, Function.comp_apply]

/-- The coefficient of the harmonic `n` is unbounded below this harmonic. -/
private lemma tendsto_realHarmonicCoeff_left {a : ℝ} {j : ℤ} (ha : 0 < a)
    (hj : (j * Ω) ^ 2 = a ^ 2) :
    Tendsto (fun x => realHarmonicCoeff Ω x j) (𝓝[<] a) atBot := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 - a ^ 2) (𝓝[<] a) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun x : ℝ => x ^ 2 - a ^ 2 := by fun_prop
      simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ha] with x hx
      exact sub_neg.mpr (pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero)
  have h2 := (tendsto_inv_nhdsLT_zero.comp h1).const_mul_atBot (pow_pos ha 2)
  refine h2.congr fun x => ?_
  rw [realHarmonicCoeff, hj, div_eq_mul_inv, Function.comp_apply]

/-- Between two successive harmonics the sum takes every real value exactly once. -/
lemma existsUnique_harmonicSum_eq (hb : 0 < b) (hΩ : Ω ≠ 0) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ∃! x, x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) ∧ harmonicSum b Ω x = y := by
  have hΩ' : 0 < |Ω| := abs_pos.mpr hΩ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) * |Ω| := by positivity
  have hlt : (n : ℝ) * |Ω| < (n + 1) * |Ω| := by nlinarith
  obtain ⟨m, hm⟩ := exists_between hlt
  obtain ⟨c, hc, hcm, hcy⟩ : ∃ c ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|), c ≤ m ∧
      y ≤ harmonicSum b Ω c := by
    have h1 := tendsto_realHarmonicCoeff_right (Ω := Ω) (j := n) ha (by
      rw [mul_pow, mul_pow, sq_abs]
      norm_cast)
    obtain ⟨c, hc1, hc2⟩ := ((h1.eventually_ge_atTop (realHarmonicCoeff Ω m n +
      |y - harmonicSum b Ω m| / besselWeight b n)).and (Ioo_mem_nhdsGT hm.1)).exists
    have hc : c ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) := ⟨hc2.1, hc2.2.trans hm.2⟩
    refine ⟨c, hc, hc2.2.le, ?_⟩
    have h2 := mul_sub_le_harmonicSum_sub hb hΩ hc hm hc2.2.le n
    have h3 : |y - harmonicSum b Ω m| ≤
        besselWeight b n * (realHarmonicCoeff Ω c n - realHarmonicCoeff Ω m n) := by
      rw [mul_comm, ← div_le_iff₀ (besselWeight_pos hb n)]
      linarith
    linarith [le_abs_self (y - harmonicSum b Ω m)]
  obtain ⟨d, hd, hmd, hdy⟩ : ∃ d ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|), m ≤ d ∧
      harmonicSum b Ω d ≤ y := by
    have h1 := tendsto_realHarmonicCoeff_left (Ω := Ω) (j := n + 1) (ha.trans hlt) (by
      rw [mul_pow, mul_pow, sq_abs]
      push_cast
      rfl)
    obtain ⟨d, hd1, hd2⟩ := ((h1.eventually_le_atBot (realHarmonicCoeff Ω m (n + 1) -
      |y - harmonicSum b Ω m| / besselWeight b (n + 1))).and (Ioo_mem_nhdsLT hm.2)).exists
    have hd : d ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) := ⟨hm.1.trans hd2.1, hd2.2⟩
    refine ⟨d, hd, hd2.1.le, ?_⟩
    have h2 := mul_sub_le_harmonicSum_sub hb hΩ hm hd hd2.1.le (n + 1)
    have h3 : |y - harmonicSum b Ω m| ≤ besselWeight b (n + 1) *
        (realHarmonicCoeff Ω m (n + 1) - realHarmonicCoeff Ω d (n + 1)) := by
      rw [mul_comm, ← div_le_iff₀ (besselWeight_pos hb (n + 1))]
      linarith
    linarith [neg_abs_le (y - harmonicSum b Ω m)]
  have hcont := (continuousOn_harmonicSum (b := b) hΩ n).mono fun x (hx : x ∈ Icc c d) =>
    (⟨hc.1.trans_le hx.1, hx.2.trans_lt hd.2⟩ : x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|))
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' (hcm.trans hmd) hcont ⟨hdy, hcy⟩
  refine ⟨x, ⟨⟨hc.1.trans_le hx.1, hx.2.trans_lt hd.2⟩, hxy⟩, fun z hz => ?_⟩
  exact (strictAntiOn_harmonicSum hb hΩ n).injOn hz.1
    ⟨hc.1.trans_le hx.1, hx.2.trans_lt hd.2⟩ (hz.2.trans hxy.symm)

/-- There is exactly one Bernstein mode with a frequency between two successive harmonics `n |Ω|`
and `(n + 1) |Ω|` of the gyrofrequency, `n ≥ 1`. -/
lemma existsUnique_bernsteinMode (hκ : 0 < κ) (hb : 0 < b) (hΩ : Ω ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃! x : ℝ, x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) ∧ bernsteinDielectric κ b Ω x = 0 := by
  have h1 (x : ℝ) (hx : x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|)) :
      bernsteinDielectric κ b Ω x = 0 ↔ harmonicSum b Ω x = κ := by
    rw [bernsteinDielectric_ofReal hΩ (ne_harmonic_of_mem_Ioo hx), ofReal_eq_zero, sub_eq_zero,
      eq_comm, div_eq_one_iff_eq hκ.ne']
  obtain ⟨x, hx, huniq⟩ := existsUnique_harmonicSum_eq hb hΩ hn κ
  exact ⟨x, ⟨hx.1, (h1 x hx.1).mpr hx.2⟩, fun y hy => huniq y ⟨hy.1, (h1 y hy.1).mp hy.2⟩⟩

/-!

## C. The reality of the frequencies

-/

/-- The imaginary part of a coefficient. -/
private lemma harmonicCoeff_im (Ω : ℝ) (ω : ℂ) (j : ℤ) :
    (harmonicCoeff Ω ω j).im = -(ω ^ 2).im * ((j * Ω) ^ 2 / normSq (ω ^ 2 - (j * Ω) ^ 2)) := by
  have h1 : ((j : ℂ) * Ω) ^ 2 = (((j * Ω) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [harmonicCoeff, h1, div_im, ofReal_re, ofReal_im, sub_im, ofReal_im]
  ring

/-- If the sum over the harmonics with positive weights has a real value then the square of the
frequency is real. -/
private lemma im_sq_eq_zero_of_hasSum (hb : 0 < b) (hΩ : Ω ≠ 0) {ω : ℂ}
    (hne : ω ^ 2 - (Ω : ℂ) ^ 2 ≠ 0)
    (h : HasSum (fun j : ℤ => (besselWeight b j : ℂ) * harmonicCoeff Ω ω j) κ) :
    (ω ^ 2).im = 0 := by
  by_contra h0
  have h1 := hasSum_im (h)
  simp only [im_ofReal_mul, harmonicCoeff_im, ofReal_im] at h1
  have h2 : HasSum (fun j : ℤ => besselWeight b j *
      ((j * Ω) ^ 2 / normSq (ω ^ 2 - (j * Ω) ^ 2))) 0 := by
    have h3 := h1.mul_left (-((ω ^ 2).im)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr_fun fun j => ?_
    field_simp
  have hnn (j : ℤ) : 0 ≤ besselWeight b j *
      ((j * Ω) ^ 2 / normSq (ω ^ 2 - (j * Ω) ^ 2)) :=
    mul_nonneg (besselWeight_pos hb j).le (div_nonneg (sq_nonneg _) (normSq_nonneg _))
  have h4 := congrFun ((hasSum_zero_iff_of_nonneg hnn).mp h2) 1
  have h5 : 0 < besselWeight b 1 * ((((1 : ℤ) : ℝ) * Ω) ^ 2 /
      normSq (ω ^ 2 - (((1 : ℤ) : ℂ) * Ω) ^ 2)) := by
    refine mul_pos (besselWeight_pos hb 1) (div_pos ?_ (normSq_pos.mpr ?_))
    · rw [Int.cast_one, one_mul]
      positivity
    · rwa [Int.cast_one, one_mul]
  exact h5.ne' h4

/-- If the sum over the harmonics has a positive value and the square `s` of the frequency is real
then `s` exceeds the square of the gyrofrequency. -/
private lemma sq_lt_of_hasSum (hκ : 0 < κ) (hb : 0 < b) {ω : ℂ} {s : ℝ} (hs' : ω ^ 2 = s)
    (h : HasSum (fun j : ℤ => (besselWeight b j : ℂ) * harmonicCoeff Ω ω j) κ) :
    Ω ^ 2 < s := by
  by_contra hle
  rw [not_lt] at hle
  have hterm (j : ℤ) : ((besselWeight b j : ℂ) * harmonicCoeff Ω ω j).re ≤ 0 := by
    have h1 : harmonicCoeff Ω ω j = (((j * Ω) ^ 2 / (s - (j * Ω) ^ 2) : ℝ) : ℂ) := by
      rw [harmonicCoeff, hs']
      push_cast
      rfl
    rw [h1, re_ofReal_mul, ofReal_re]
    refine mul_nonpos_of_nonneg_of_nonpos (besselWeight_pos hb j).le ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · refine div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
      have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have h3 : 1 ≤ j ^ 2 := by
          have := Int.one_le_abs hj
          nlinarith [sq_abs j]
        exact_mod_cast h3
      nlinarith [mul_pow (j : ℝ) Ω 2, sq_nonneg Ω]
  have h1 := hasSum_re (h)
  have h2 := hasSum_le hterm h1 hasSum_zero
  rw [ofReal_re] at h2
  linarith

/-- All Bernstein modes have real frequencies above the gyrofrequency. A zero of the dielectric
function that is not a harmonic is `x` or `-x`, with `x` between two successive harmonics. -/
lemma exists_mem_Ioo_of_bernsteinDielectric_eq_zero (hκ : 0 < κ) (hb : 0 < b) (hΩ : Ω ≠ 0) {ω : ℂ}
    (hω : ∀ j : ℤ, ω ≠ j * Ω) (h : bernsteinDielectric κ b Ω ω = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ, x ∈ Ioo (n * |Ω|) ((n + 1) * |Ω|) ∧ (ω = x ∨ ω = -x) := by
  have hs := summable_besselWeight_mul_harmonicCoeff (b := b) hΩ hω
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have hsum : ∑' j : ℤ, (besselWeight b j : ℂ) * harmonicCoeff Ω ω j = κ := by
    rw [bernsteinDielectric_eq_tsum hΩ κ b hω, sub_eq_zero, eq_comm, div_eq_one_iff_eq hκ'] at h
    exact h
  have hΩ' : 0 < |Ω| := abs_pos.mpr hΩ
  have hne (j : ℤ) : ω ^ 2 - (j * Ω) ^ 2 ≠ 0 := by
    have h1 : ω ^ 2 - (j * Ω) ^ 2 = (ω - j * Ω) * (ω + j * Ω) := by ring
    rw [h1]
    refine mul_ne_zero (sub_ne_zero.mpr (hω j)) fun h2 => hω (-j) ?_
    push_cast
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h2
  have hsum' := hsum ▸ hs.hasSum
  have him : (ω ^ 2).im = 0 := im_sq_eq_zero_of_hasSum hb hΩ (by simpa using hne 1) hsum'
  obtain ⟨s, hs'⟩ : ∃ s : ℝ, ω ^ 2 = s := ⟨(ω ^ 2).re, Complex.ext rfl (by simpa using him)⟩
  have hgt : Ω ^ 2 < s := sq_lt_of_hasSum hκ hb hs' hsum'
  have hs0 : 0 < s := (sq_nonneg Ω).trans_lt hgt
  set x := √s with hxdef
  have hx0 : 0 < x := Real.sqrt_pos.mpr hs0
  have hx2 : x ^ 2 = s := Real.sq_sqrt hs0.le
  have hωx : ω = x ∨ ω = -x := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [hs', ← hx2]
    push_cast
    rfl
  have hxΩ : |Ω| < x := by
    refine lt_of_pow_lt_pow_left₀ 2 hx0.le ?_
    rwa [sq_abs, hx2]
  set n := ⌊x / |Ω|⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hΩ', one_mul]
    exact hxΩ.le)
  have hle : (n : ℝ) * |Ω| ≤ x := (le_div_iff₀ hΩ').mp (Nat.floor_le (by positivity))
  have hlt : x < (n + 1) * |Ω| := (div_lt_iff₀ hΩ').mp (Nat.lt_floor_add_one _)
  refine ⟨n, hn1, x, ⟨hle.lt_of_ne fun heq => ?_, hlt⟩, hωx⟩
  refine hne n ?_
  rw [hs', ← hx2, ← heq, sub_eq_zero]
  push_cast
  rw [mul_pow, mul_pow, ← ofReal_pow, sq_abs, ofReal_pow]

end Plasma
