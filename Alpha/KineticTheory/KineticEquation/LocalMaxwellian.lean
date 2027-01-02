/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.BiMaxwellian
public import Alpha.KineticTheory.KineticEquation.DecayingVelocities
/-!

# The decay of local Maxwellians

Maxwellians with variable density, flow and temperature have finite moments.

## i. Overview

A local Maxwellian has a density `n`, a mean velocity `u` and a temperature `T` that depend on time
and position. If these functions are continuously differentiable and the temperature is positive,
then the distribution function and its first derivatives decay at large velocities faster than
every power of `|v|`, uniformly near every time and position. The derivatives contain factors such
as `|v - u|² / v_T²` from the variation of the temperature, and the exponential function dominates
them.

The proof applies to a general product `a exp φ`. The factor `a(t, x, v)` and the exponent
`φ(t, x, v)` and their derivatives grow at most as a power of `|v|`, and `φ` is bounded by
`d - c |v|²` with `c > 0`. Besides Maxwellians this includes bi-Maxwellians and the products of a
Maxwellian and a polynomial in the velocity that occur in expansions about local equilibrium.

## ii. Key results

- `KineticTheory.HasLocalPolynomialGrowth.hasDecayingVelocities_mul_exp` : The decay of `a exp φ`.
- `KineticTheory.hasDecayingVelocities_gaussianDistribution` : The decay of a local Gaussian
  distribution.
- `KineticTheory.hasDecayingVelocities_maxwellian`,
  `KineticTheory.hasDecayingVelocities_biMaxwellian` : The decay of local
  Maxwellians and bi-Maxwellians.

## iii. Table of contents

- A. Products with an exponential function
- B. Local Gaussian distributions
- C. Local Maxwellians

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the
  Maxwellian velocity distribution. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open ClassicalMechanics
open MeasureTheory Filter Topology KineticTheory.VelocityDistribution ProbabilityTheory
open scoped NNReal

namespace KineticTheory

namespace HasLocalPolynomialGrowth

variable {a b h : Time × Space × EuclideanSpace ℝ (Fin 3) → ℝ} {k l : ℕ}

/-!

## A. Products with an exponential function

-/

/-- The exponential function of a negative quadratic function dominates every power. -/
private lemma one_add_pow_mul_exp_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (d : ℝ) (M : ℕ) :
    (1 + r) ^ M * Real.exp (d - c * r ^ 2) ≤
      M.factorial * Real.exp (1 + 1 / (4 * c) + d) := by
  have h1 : (1 + r) ^ M ≤ M.factorial * Real.exp (1 + r) := by
    have h := Real.pow_div_factorial_le_exp (1 + r) (by positivity) M
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h2 : 1 + r ≤ 1 + 1 / (4 * c) + c * r ^ 2 := by
    have h : 0 ≤ c * (r - 1 / (2 * c)) ^ 2 := by positivity
    have he : c * (r - 1 / (2 * c)) ^ 2 = c * r ^ 2 - r + 1 / (4 * c) := by
      field_simp
      ring
    linarith
  calc (1 + r) ^ M * Real.exp (d - c * r ^ 2)
      ≤ M.factorial * Real.exp (1 + r) * Real.exp (d - c * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = M.factorial * Real.exp (1 + r + (d - c * r ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith

/-- The product `a exp φ` decays faster than every power of the velocity if `a` and `φ` grow at most
as a power and `φ ≤ d - c |v|²` with `c > 0`, where `c` and `d` may be chosen uniformly near every
time and position. -/
lemma hasDecayingVelocities_mul_exp {φ : Time × Space × EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : HasLocalPolynomialGrowth a k) (hφ : HasLocalPolynomialGrowth φ l)
    (hb : ∀ q : Time × Space, ∃ c > 0, ∃ d, ∀ᶠ p in 𝓝 q, ∀ v : EuclideanSpace ℝ (Fin 3),
      φ (p.1, p.2, v) ≤ d - c * ‖v‖ ^ 2) (N : ℕ) :
    HasDecayingVelocities (fun t x v => a (t, x, v) * Real.exp (φ (t, x, v))) N := by
  refine ⟨ha.contDiff.mul hφ.contDiff.exp, fun q => ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha.exists_nonneg_bound q
  obtain ⟨D, hD0, hD⟩ := hφ.exists_nonneg_bound q
  obtain ⟨c, hc, d, hd⟩ := hb q
  set K : ℝ := (k + l + N).factorial * Real.exp (1 + 1 / (4 * c) + d) with hK
  refine ⟨C * (1 + D) * K, ?_⟩
  filter_upwards [hC, hD, hd] with p hp1 hp2 hp3 v
  have hr : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hexp : (1 + ‖v‖) ^ (k + l + N) * Real.exp (φ (p.1, p.2, v)) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hp3 v)) (by positivity)).trans
      (one_add_pow_mul_exp_le hc (norm_nonneg v) d _)
  have hfin {r : ℝ} (h : r ≤ C * (1 + D) * (1 + ‖v‖) ^ (k + l)) :
      r * Real.exp (φ (p.1, p.2, v)) ≤ C * (1 + D) * K * ((1 + ‖v‖) ^ N)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc r * Real.exp (φ (p.1, p.2, v)) * (1 + ‖v‖) ^ N
        ≤ C * (1 + D) * (1 + ‖v‖) ^ (k + l) * Real.exp (φ (p.1, p.2, v)) * (1 + ‖v‖) ^ N := by
          gcongr
      _ = C * (1 + D) * ((1 + ‖v‖) ^ (k + l + N) * Real.exp (φ (p.1, p.2, v))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hkl : (1 + ‖v‖) ^ k ≤ (1 + ‖v‖) ^ (k + l) := pow_le_pow_right₀ hr (by omega)
  have h0 : C * (1 + ‖v‖) ^ k ≤ C * (1 + ‖v‖) ^ (k + l) := mul_le_mul_of_nonneg_left hkl hC0
  have hCD : 0 ≤ C * D * (1 + ‖v‖) ^ (k + l) := by positivity
  constructor
  · rw [abs_mul, Real.abs_exp]
    exact hfin (by linarith [(hp1 v).1])
  · have hda := (ha.contDiff.differentiable one_ne_zero (p.1, p.2, v)).hasFDerivAt
    have hdφ := (hφ.contDiff.differentiable one_ne_zero (p.1, p.2, v)).hasFDerivAt
    have hder : fderiv ℝ (↿fun (t : Time) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) =>
        a (t, x, v) * Real.exp (φ (t, x, v))) (p.1, p.2, v) =
          Real.exp (φ (p.1, p.2, v)) • (fderiv ℝ a (p.1, p.2, v) +
            a (p.1, p.2, v) • fderiv ℝ φ (p.1, p.2, v)) := by
      refine (hda.mul hdφ.exp).fderiv.trans ?_
      rw [smul_add, smul_comm (a _), add_comm]
    rw [hder, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
    refine hfin ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hm : |a (p.1, p.2, v)| * ‖fderiv ℝ φ (p.1, p.2, v)‖ ≤
        C * D * (1 + ‖v‖) ^ (k + l) := by
      calc _ ≤ (C * (1 + ‖v‖) ^ k) * (D * (1 + ‖v‖) ^ l) :=
            mul_le_mul (hp1 v).1 (hp2 v).2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    linarith [(hp1 v).2]

end HasLocalPolynomialGrowth

/-!

## B. Local Gaussian distributions

-/

/-- The exponent of a Gaussian velocity distribution, with the coefficients `β i` and the mean
velocity `u`, is at most `d - c ‖v‖²` with constants `c > 0` and `d` near a point where `β` and `u`
are continuous and the coefficients `β i` are negative. -/
private lemma exists_gaussianExponent_le {Y : Type*} [TopologicalSpace Y] {β : Fin 3 → Y → ℝ}
    {u : Y → EuclideanSpace ℝ (Fin 3)} {q : Y} (hβ : ∀ i, ContinuousAt (β i) q)
    (hβ0 : ∀ i, β i q < 0) (hu : ContinuousAt u q) :
    ∃ c > 0, ∃ d, ∀ᶠ p in 𝓝 q, ∀ v : EuclideanSpace ℝ (Fin 3),
      ∑ i, β i p * ((v i + -u p i) * (v i + -u p i)) ≤ d - c * ‖v‖ ^ 2 := by
  obtain ⟨b, hbi, hb⟩ : ∃ b : ℝ, (∀ i, β i q < -b) ∧ 0 < b := by
    have h1 : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, β i q < -b := eventually_all.mpr fun i =>
      ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually_const_lt (hβ0 i)).filter_mono
        nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨b / 2, by positivity, b * (‖u q‖ + 1) ^ 2, ?_⟩
  have hev : ∀ᶠ p in 𝓝 q, ∀ i, β i p < -b :=
    eventually_all.mpr fun i => (hβ i).eventually_lt_const (hbi i)
  have hue : ∀ᶠ p in 𝓝 q, ‖u p‖ < ‖u q‖ + 1 := hu.norm.eventually_lt_const (lt_add_one _)
  filter_upwards [hev, hue] with p hp hup v
  have hi (i : Fin 3) : β i p * ((v i + -u p i) * (v i + -u p i)) ≤
      -(b / 2) * v i ^ 2 + b * u p i ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hp i).le (mul_self_nonneg (v i + -u p i))
    nlinarith [mul_nonneg hb.le (sq_nonneg (v i - 2 * u p i))]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup.le 2) hb.le
  calc _ ≤ ∑ i, (-(b / 2) * v i ^ 2 + b * u p i ^ 2) := Finset.sum_le_sum fun i _ => hi i
    _ = -(b / 2) * ‖v‖ ^ 2 + b * ‖u p‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
    _ ≤ _ := by linarith

/-- A Gaussian velocity distribution decays faster than every power of the velocity if its density
`n`, its mean velocity `u` and its variances `w i` are continuously differentiable functions of time
and position and the variances are positive. -/
lemma hasDecayingVelocities_gaussianDistribution {n : Time → Space → ℝ}
    {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {w : Time → Space → Fin 3 → ℝ≥0}
    (hn : ContDiff ℝ 1 ↿n) (hu : ContDiff ℝ 1 ↿u)
    (hw : ∀ i, ContDiff ℝ 1 fun p : Time × Space => (w p.1 p.2 i : ℝ))
    (hw0 : ∀ t x i, w t x i ≠ 0) (N : ℕ) :
    HasDecayingVelocities (fun t x => gaussianDistribution (n t x) (u t x) (w t x)) N := by
  have hpos (p : Time × Space) (i : Fin 3) : 0 < (w p.1 p.2 i : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hw0 p.1 p.2 i))
  have hui (i : Fin 3) : ContDiff ℝ 1 fun p : Time × Space => u p.1 p.2 i :=
    contDiff_euclidean.mp hu i
  let A (p : Time × Space) : ℝ := n p.1 p.2 * ∏ i, (√(2 * Real.pi * (w p.1 p.2 i : ℝ)))⁻¹
  let β (i : Fin 3) (p : Time × Space) : ℝ := -(2 * (w p.1 p.2 i : ℝ))⁻¹
  have hA : ContDiff ℝ 1 A := by
    refine hn.mul (contDiff_prod fun i _ => ?_)
    refine ((contDiff_const.mul (hw i)).sqrt fun p => ?_).inv fun p => ?_
    · exact (mul_pos (by positivity) (hpos p i)).ne'
    · exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (hpos p i))).ne'
  have hβ (i : Fin 3) : ContDiff ℝ 1 (β i) :=
    ((contDiff_const.mul (hw i)).inv fun p => (mul_pos two_pos (hpos p i)).ne').neg
  let φ (z : Time × Space × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
    β i (z.1, z.2.1) * ((z.2.2 i + -u z.1 z.2.1 i) * (z.2.2 i + -u z.1 z.2.1 i))
  have hφ (i : Fin 3) : HasLocalPolynomialGrowth (fun z => φ z i) 2 := by
    have h1 := (HasLocalPolynomialGrowth.apply i).add
      ((HasLocalPolynomialGrowth.of_timeSpace (hui i).neg).mono zero_le_one)
    simpa using (HasLocalPolynomialGrowth.of_timeSpace (hβ i)).mul (h1.mul h1)
  have hmain := (HasLocalPolynomialGrowth.of_timeSpace hA).hasDecayingVelocities_mul_exp
    (((hφ 0).add (hφ 1)).add (hφ 2)) (fun q => ?_) N
  · convert hmain using 4 with t x v
    simp only [gaussianDistribution, gaussianPDFReal, Fin.prod_univ_three, A, φ, β,
      Real.exp_add]
    have he (i : Fin 3) : -(v i - u t x i) ^ 2 / (2 * (w t x i : ℝ)) =
        -(2 * (w t x i : ℝ))⁻¹ * ((v i + -u t x i) * (v i + -u t x i)) := by
      rw [div_eq_mul_inv]
      ring
    simp only [he]
    ring
  · have hβ0 (i : Fin 3) : β i q < 0 :=
      neg_neg_of_pos (inv_pos.mpr (mul_pos two_pos (hpos q i)))
    have h := exists_gaussianExponent_le (fun i => (hβ i).continuous.continuousAt) hβ0
      (hu.continuous.continuousAt (x := q))
    simp only [Fin.sum_univ_three] at h
    exact h

/-!

## C. Local Maxwellians

-/

variable {m : ℝ} (kB : BoltzmannConstant) {n : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-- A local bi-Maxwellian decays faster than every power of the velocity if its density, its mean
velocity and its two temperatures are continuously differentiable functions of time and position and
the temperatures are positive. -/
lemma hasDecayingVelocities_biMaxwellian (hm : 0 < m) {Tperp Tpar : Time → Space → Temperature}
    (hn : ContDiff ℝ 1 ↿n) (hu : ContDiff ℝ 1 ↿u)
    (hTperp : ContDiff ℝ 1 fun p : Time × Space => (Tperp p.1 p.2 : ℝ))
    (hTpar : ContDiff ℝ 1 fun p : Time × Space => (Tpar p.1 p.2 : ℝ))
    (hperp : ∀ t x, 0 < (Tperp t x : ℝ)) (hpar : ∀ t x, 0 < (Tpar t x : ℝ)) (N : ℕ) :
    HasDecayingVelocities
      (fun t x => biMaxwellian m kB (Tperp t x) (Tpar t x) (n t x) (u t x)) N := by
  refine hasDecayingVelocities_gaussianDistribution hn hu (fun i => ?_)
    (fun t x => velocityVariance_biMaxwellian_ne_zero hm kB (hperp t x) (hpar t x)) N
  have h1 := (contDiff_const (c := (kB : ℝ))).mul hTperp |>.div_const m
  have h2 := (contDiff_const (c := (kB : ℝ))).mul hTpar |>.div_const m
  fin_cases i
  · simpa [coe_velocityVariance hm] using h1
  · simpa [coe_velocityVariance hm] using h1
  · simpa [coe_velocityVariance hm] using h2

/-- A local Maxwellian decays faster than every power of the velocity if its density, its mean
velocity and its temperature are continuously differentiable functions of time and position and the
temperature is positive. -/
lemma hasDecayingVelocities_maxwellian (hm : 0 < m) {T : Time → Space → Temperature}
    (hn : ContDiff ℝ 1 ↿n) (hu : ContDiff ℝ 1 ↿u)
    (hT : ContDiff ℝ 1 fun p : Time × Space => (T p.1 p.2 : ℝ))
    (hT0 : ∀ t x, 0 < (T t x : ℝ)) (N : ℕ) :
    HasDecayingVelocities (fun t x => maxwellian m kB (T t x) (n t x) (u t x)) N := by
  simpa only [biMaxwellian_self hm] using
    hasDecayingVelocities_biMaxwellian kB hm hn hu hT hT hT0 hT0 N

end KineticTheory
