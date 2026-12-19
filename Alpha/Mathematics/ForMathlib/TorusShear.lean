/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.TorusTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Module.ZLattice.Summable

/-!

# The equation `(∂_ζ + x ∂_θ) f = g` on a family of tori

Solutions on tori whose slope varies through rational numbers.

## i. Overview

On the torus with the parameter `x` the operator `∂_ζ + x ∂_θ` has the slope `x`. For `g` with the
Fourier coefficients `s_k(x)`, `k = (m, n)`, the coefficients of a solution `f` are
`s_k(x) / (i (n + x m))`. The slope is rational on a dense set of tori, and each of them has
resonances `n + x m = 0`. If the coefficients of a smooth function `g` vanish at their resonances,
then the quotients are smooth, with bounds that are independent of the resonance, and there is a
solution that is smooth in all three variables. No Diophantine condition is needed, because the
slope varies at a positive rate with the parameter.

The variation of the slope is essential. For the slope `x²` and `g = x cos θ` there is a smooth
solution on each torus, but no solution that is continuous in the three variables.

The functions `g` here are given by their Fourier series. The coefficients are smooth functions of
`x` and their derivatives decrease faster than each power of `1 + |m| + |n|`.

## ii. Key results

- `IsRapidlyDecaying` : The condition on the coefficients.
- `torusSeries` : The sum of the Fourier series.
- `exists_hadamard_quotient` : The quotient of a smooth function by `x - x₀`, with bounds.
- `IsRapidlyDecaying.contDiff_torusSeries` : The sum of the series is smooth.
- `exists_smooth_transport_of_shear` : A smooth solution on all tori.
- `exists_smooth_transport_of_shear_Icc` : A smooth solution for an interval of parameters.
- `not_exists_continuous_transport_of_no_shear` : The example with the slope `x²`.

## iii. Table of contents

- A. Families of Fourier series and of solutions

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Complex Set
open scoped ContDiff

/-!

## A. Families of Fourier series and of solutions

-/

/-- The iterated derivative of order `j` of a smooth function has the iterated derivative of order
`j + 1` as its derivative. -/
private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) x).hasDerivAt

/-- The mean `∫₀¹ t ^ j f^(j + 1)(x₀ + t (x - x₀)) dt` of a derivative on the interval between `x₀`
and `x`. For `f x₀ = 0` it is the derivative of order `j` of the quotient `f x / (x - x₀)`. -/
private noncomputable def hadamardIntegral (f : ℝ → ℂ) (x₀ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ t in Icc (0 : ℝ) 1, ((t ^ j : ℝ) : ℂ) * iteratedDeriv (j + 1) f (x₀ + t * (x - x₀))

/-- The derivative of the mean of order `j` is the mean of order `j + 1`. -/
private lemma hasDerivAt_hadamardIntegral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x₀ : ℝ) (j : ℕ)
    (x : ℝ) : HasDerivAt (hadamardIntegral f x₀ j) (hadamardIntegral f x₀ (j + 1) x) x := by
  have hF : ContDiff ℝ 1 fun p : ℝ × ℝ =>
      ((p.2 ^ j : ℝ) : ℂ) * iteratedDeriv (j + 1) f (x₀ + p.2 * (p.1 - x₀)) := by
    refine ContDiff.mul (ofRealCLM.contDiff.comp (contDiff_snd.pow j)) ?_
    rw [iteratedDeriv_eq_iterate]
    exact ((hf.iterate_deriv (j + 1)).of_le (by exact_mod_cast le_top)).comp (by fun_prop)
  have h1 := (hasFDerivAt_setIntegral_of_contDiff (μ := volume) hF
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) x).hasDerivAt
  refine h1.congr_deriv ?_
  have hint : Integrable (fun v : ℝ => (fderiv ℝ (fun p : ℝ × ℝ =>
      ((p.2 ^ j : ℝ) : ℂ) * iteratedDeriv (j + 1) f (x₀ + p.2 * (p.1 - x₀))) (x, v)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine (Continuous.continuousOn ?_).integrableOn_compact isCompact_Icc
    exact ((hF.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_comp continuous_const
  rw [ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h2 : HasDerivAt (fun x : ℝ =>
      ((t ^ j : ℝ) : ℂ) * iteratedDeriv (j + 1) f (x₀ + t * (x - x₀)))
      (((t ^ (j + 1) : ℝ) : ℂ) * iteratedDeriv (j + 1 + 1) f (x₀ + t * (x - x₀))) x := by
    have h3 : HasDerivAt (fun x : ℝ => x₀ + t * (x - x₀)) t x := by
      simpa using (((hasDerivAt_id' x).sub_const x₀).const_mul t).const_add x₀
    refine (((hasDerivAt_iteratedDeriv hf (j + 1) _).scomp x h3).const_mul _).congr_deriv ?_
    rw [real_smul]
    push_cast
    ring
  have h4 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t)) x
    (hF.differentiable one_ne_zero (x, t)).hasFDerivAt
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
  exact h4.unique h2

/-- The iterated derivatives of the mean of order zero are the means of higher order. -/
private lemma iteratedDeriv_hadamardIntegral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x₀ : ℝ) (j : ℕ) :
    iteratedDeriv j (hadamardIntegral f x₀ 0) = hadamardIntegral f x₀ j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hasDerivAt_hadamardIntegral hf x₀ j x).deriv

/-- Hadamard's formula. The increment of `f` from `x₀` to `x` is the product of `x - x₀` and the
mean of the derivative. -/
private lemma sub_eq_mul_hadamardIntegral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x₀ x : ℝ) :
    f x - f x₀ = (x - x₀) * hadamardIntegral f x₀ 0 x := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => f (x₀ + t * (x - x₀)))
      ((x - x₀ : ℝ) * iteratedDeriv 1 f (x₀ + t * (x - x₀))) t := by
    have h3 : HasDerivAt (fun t : ℝ => x₀ + t * (x - x₀)) (x - x₀) t := by
      simpa using ((hasDerivAt_id' t).mul_const (x - x₀)).const_add x₀
    have h4 := hasDerivAt_iteratedDeriv hf 0 (x₀ + t * (x - x₀))
    rw [iteratedDeriv_zero] at h4
    refine (h4.scomp t h3).congr_deriv ?_
    rw [real_smul]
  have hc : Continuous fun t : ℝ =>
      ((x - x₀ : ℝ) : ℂ) * iteratedDeriv 1 f (x₀ + t * (x - x₀)) :=
    continuous_const.mul ((hf.continuous_iteratedDeriv 1 (by exact_mod_cast le_top)).comp
      (by fun_prop))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h2
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h2
  rw [← h2, hadamardIntegral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- A smooth function that vanishes at `x₀` is the product of `x - x₀` and a smooth function `h`. A
bound for the derivative of order `j + 1` is a bound for the derivative of `h` of order `j`. -/
lemma exists_hadamard_quotient {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ} (h0 : f x₀ = 0) :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ (∀ x, f x = (x - x₀) * h x) ∧
      ∀ (j : ℕ) (C : ℝ), (∀ x, ‖iteratedDeriv (j + 1) f x‖ ≤ C) →
        ∀ x, ‖iteratedDeriv j h x‖ ≤ C := by
  refine ⟨hadamardIntegral f x₀ 0, ?_, fun x => ?_, fun j C hC x => ?_⟩
  · refine contDiff_of_differentiable_iteratedDeriv fun j _ => ?_
    rw [iteratedDeriv_hadamardIntegral hf]
    exact fun x => (hasDerivAt_hadamardIntegral hf x₀ j x).differentiableAt
  · rw [← sub_eq_mul_hadamardIntegral hf, h0, sub_zero]
  · rw [iteratedDeriv_hadamardIntegral hf, hadamardIntegral]
    refine (norm_setIntegral_le_of_norm_le_const (C := C) measure_Icc_lt_top fun t ht => ?_).trans
      (by simp)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (pow_nonneg ht.1 j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (hC _)

/-- The size `1 + |m| + |n|` of a pair of integers. -/
noncomputable def modeSize (k : ℤ × ℤ) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

/-- The size of a pair of integers is at least one. -/
lemma one_le_modeSize (k : ℤ × ℤ) : 1 ≤ modeSize k := by
  rw [modeSize]
  linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]

/-- The sum of the inverse third powers of the sizes converges. -/
lemma summable_inv_modeSize_pow : Summable fun k : ℤ × ℤ => (modeSize k ^ 3)⁻¹ := by
  have h := TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin 2)
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff] at h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h
  · exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_modeSize k)) 3)
  · refine inv_anti₀ (by positivity) ?_
    rw [Fintype.card_fin]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h1 : ‖(finTwoArrowEquiv ℤ).symm k‖ ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      fin_cases i
      · simp [Int.norm_eq_abs]
      · simp [Int.norm_eq_abs]
    rw [modeSize]
    linarith

/-- Smooth functions `s_k` of a real variable, such that each derivative decreases faster than each
power of the size of `k`, uniformly in the variable. -/
structure IsRapidlyDecaying (s : ℤ × ℤ → ℝ → ℂ) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (s k)
  /-- The decrease of the derivatives. -/
  bound : ∀ j N : ℕ, ∃ C, ∀ k x, modeSize k ^ N * ‖iteratedDeriv j (s k) x‖ ≤ C

/-- The sum of the Fourier series with the coefficients `s_k(x)`. -/
noncomputable def torusSeries (s : ℤ × ℤ → ℝ → ℂ) (x θ ζ : ℝ) : ℂ :=
  ∑' k, s k x * torusCharacter k θ ζ

/-- The absolute value of a character is one. -/
lemma norm_torusCharacter (k : ℤ × ℤ) (θ ζ : ℝ) : ‖torusCharacter k θ ζ‖ = 1 := by
  rw [torusCharacter, norm_exp_ofReal_mul_I]

/-- The series converges absolutely. -/
lemma IsRapidlyDecaying.summable {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s) (x θ ζ : ℝ) :
    Summable fun k => s k x * torusCharacter k θ ζ := by
  obtain ⟨C, hC⟩ := hs.bound 0 3
  refine Summable.of_norm_bounded (summable_inv_modeSize_pow.mul_left C) fun k => ?_
  have h1 := hC k x
  have h2 : 0 < modeSize k ^ 3 := pow_pos (zero_lt_one.trans_le (one_le_modeSize k)) 3
  rw [iteratedDeriv_zero] at h1
  rw [norm_mul, norm_torusCharacter, mul_one, ← div_eq_mul_inv, le_div_iff₀ h2]
  linarith

/-- The composition with a linear function `L` multiplies the bound for the derivative of order `j`
by the `j`-th power of the norm of `L`. -/
private lemma norm_iteratedFDeriv_comp_linear_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) {B C : ℝ} (hL : ‖L‖ ≤ B) (j : ℕ) (hC : ∀ x, ‖iteratedDeriv j f x‖ ≤ C)
    (p : ℝ × ℝ × ℝ) : ‖iteratedFDeriv ℝ j (fun p => f (L p)) p‖ ≤ C * B ^ j := by
  have h1 : (fun p => f (L p)) = f ∘ L := rfl
  rw [h1, L.iteratedFDeriv_comp_right hf p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h2 := hC (L p)
  have h3 : 0 ≤ C := (norm_nonneg _).trans h2
  gcongr

/-- The derivatives of `exp (i t)` have the absolute value one. -/
private lemma norm_iteratedDeriv_exp (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun t : ℝ => exp (t * I)) t‖ ≤ 1 := by
  have h1 : iteratedDeriv j (fun t : ℝ => exp (t * I)) = fun t : ℝ => I ^ j * exp (t * I) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h2 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * I) t := by
        simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp
      rw [(h2.const_mul (I ^ j)).deriv]
      ring
  rw [h1, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_exp_ofReal_mul_I]

/-- The phase `m θ + n ζ` of a character as a linear function of `(x, θ, ζ)`. -/
private noncomputable def modePhase (k : ℤ × ℤ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ((k.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (k.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The value of the phase. -/
private lemma modePhase_apply (k : ℤ × ℤ) (p : ℝ × ℝ × ℝ) :
    modePhase k p = k.1 * p.2.1 + k.2 * p.2.2 := by
  simp [modePhase]

/-- The norm of the phase is at most the size of the mode. -/
private lemma norm_modePhase_le (k : ℤ × ℤ) : ‖modePhase k‖ ≤ modeSize k := by
  refine (modePhase k).opNorm_le_bound (zero_le_one.trans (one_le_modeSize k)) fun p => ?_
  have h1 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have h2 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  rw [modePhase_apply, modeSize]
  calc ‖(k.1 : ℝ) * p.2.1 + k.2 * p.2.2‖ ≤ |(k.1 : ℝ)| * ‖p.2.1‖ + |(k.2 : ℝ)| * ‖p.2.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs (k.1 : ℝ), Real.norm_eq_abs (k.2 : ℝ)]
    _ ≤ |(k.1 : ℝ)| * ‖p‖ + |(k.2 : ℝ)| * ‖p‖ := by gcongr
    _ ≤ (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖p‖ := by linarith [norm_nonneg p]

/-- A character is a smooth function of `(x, θ, ζ)`, and its derivatives of order `j` are at most
the `j`-th power of the size of the mode. -/
private lemma contDiff_character_and_norm_le (k : ℤ × ℤ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => torusCharacter k p.2.1 p.2.2) ∧
      ∀ (j : ℕ) (p : ℝ × ℝ × ℝ),
        ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ × ℝ => torusCharacter k p.2.1 p.2.2) p‖ ≤
          modeSize k ^ j := by
  have hexp : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
    (ofRealCLM.contDiff.mul contDiff_const).cexp
  have h : (fun p : ℝ × ℝ × ℝ => torusCharacter k p.2.1 p.2.2) = fun p =>
      exp ((modePhase k p : ℝ) * I) :=
    funext fun p => by rw [modePhase_apply, torusCharacter]
  rw [h]
  refine ⟨hexp.comp (modePhase k).contDiff, fun j p => ?_⟩
  simpa using norm_iteratedFDeriv_comp_linear_le hexp (modePhase k) (norm_modePhase_le k) j
    (norm_iteratedDeriv_exp j) p

/-- The sum of a Fourier series with rapidly decreasing coefficients is smooth in the parameter and
in the angles. -/
lemma IsRapidlyDecaying.contDiff_torusSeries {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => torusSeries s p.1 p.2.1 p.2.2 := by
  choose C hC using hs.bound
  have hC0 (j N : ℕ) : 0 ≤ C j N := by
    refine le_trans ?_ (hC j N 0 0)
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_modeSize 0)) N) (norm_nonneg _)
  have h1 (k : ℤ × ℤ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => s k p.1 :=
    (hs.contDiff k).comp contDiff_fst
  have h2 (k : ℤ × ℤ) := (contDiff_character_and_norm_le k).1
  refine contDiff_tsum (v := fun (j : ℕ) k =>
    (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i (j + 3)) * (modeSize k ^ 3)⁻¹)
    (fun k => (h1 k).mul (h2 k)) (fun j _ => summable_inv_modeSize_pow.mul_left _) fun j k p _ => ?_
  have hk := one_le_modeSize k
  have hk0 : 0 < modeSize k := zero_lt_one.trans_le hk
  refine (norm_iteratedFDeriv_mul_le (h1 k) (h2 k) p (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h3 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ × ℝ => s k p.1) p‖ ≤
      C i (j + 3) / modeSize k ^ (j + 3) := by
    have h4 := norm_iteratedFDeriv_comp_linear_le (hs.contDiff k)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ)) i (C := C i (j + 3) / modeSize k ^ (j + 3))
      (fun x => by
        rw [le_div_iff₀ (by positivity)]
        linarith [hC i (j + 3) k x]) p
    simpa using h4
  have h4 : ‖iteratedFDeriv ℝ (j - i) (fun p : ℝ × ℝ × ℝ => torusCharacter k p.2.1 p.2.2) p‖ ≤
      modeSize k ^ j :=
    ((contDiff_character_and_norm_le k).2 (j - i) p).trans
      (pow_le_pow_right₀ hk (Nat.sub_le j i))
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ × ℝ => s k p.1) p‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun p : ℝ × ℝ × ℝ => torusCharacter k p.2.1 p.2.2) p‖
      ≤ (j.choose i : ℝ) * (C i (j + 3) / modeSize k ^ (j + 3)) * modeSize k ^ j := by
        have := hC0 i (j + 3)
        gcongr
    _ = (j.choose i : ℝ) * C i (j + 3) * (modeSize k ^ 3)⁻¹ := by
        rw [pow_add]
        field_simp

/-- If a smooth function vanishes at the resonance of a mode then its quotient by `i (n + x m)` is
smooth. A bound for the derivatives of order `j` and `j + 1` is a bound for the derivative of the
quotient of order `j`. -/
private lemma exists_quotient_mode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℤ × ℤ)
    (h0 : ∀ x : ℝ, k.2 + x * k.1 = 0 → f x = 0) :
    ∃ v : ℝ → ℂ, ContDiff ℝ ∞ v ∧ (∀ x : ℝ, ((k.2 + x * k.1 : ℝ) * I) * v x = f x) ∧
      ∀ (j : ℕ) (C : ℝ), (∀ x, ‖iteratedDeriv j f x‖ ≤ C) →
        (∀ x, ‖iteratedDeriv (j + 1) f x‖ ≤ C) → ∀ x, ‖iteratedDeriv j v x‖ ≤ C := by
  -- a constant factor of absolute value at most one
  have hconst (v : ℝ → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (j : ℕ) (C : ℝ)
      (h : ∀ x, ‖iteratedDeriv j v x‖ ≤ C) (x : ℝ) :
      ‖iteratedDeriv j (fun x => a * v x) x‖ ≤ C := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (h x)
  have hint (l : ℤ) (hl : l ≠ 0) : ‖((l : ℂ) * I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_I, mul_one]
    refine inv_le_one_of_one_le₀ ?_
    rw [norm_intCast]
    exact_mod_cast Int.one_le_abs hl
  rcases eq_or_ne k.1 0 with hm | hm
  · rcases eq_or_ne k.2 0 with hn | hn
    · refine ⟨fun _ => 0, contDiff_const, fun x => ?_, fun j C h1 _ x => ?_⟩
      · rw [h0 x (by rw [hm, hn]; simp), mul_zero]
      · have h2 : iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) x = 0 := by
          simp
        rw [h2, norm_zero]
        exact (norm_nonneg _).trans (h1 x)
    · refine ⟨fun x => ((k.2 : ℂ) * I)⁻¹ * f x, contDiff_const.mul hf,
        fun x => ?_, fun j C h1 _ => hconst _ _ (hint _ hn) j C h1⟩
      have h2 : (k.2 : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
      rw [hm]
      push_cast
      rw [mul_zero, add_zero, mul_inv_cancel_left₀ h2]
  · have hm' : (k.1 : ℝ) ≠ 0 := by exact_mod_cast hm
    obtain ⟨h, hh, hq, hb⟩ := exists_hadamard_quotient hf
      (x₀ := -(k.2 / k.1 : ℝ)) (h0 _ (by field_simp; ring))
    refine ⟨fun x => ((k.1 : ℂ) * I)⁻¹ * h x, contDiff_const.mul hh, fun x => ?_,
      fun j C _ h2 => hconst _ _ (hint _ hm) j C (hb j C h2)⟩
    have h2 : (k.1 : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [hq]
    push_cast
    field_simp [I_ne_zero]
    ring

/-- If each coefficient vanishes at its resonance then the quotients by `i (n + x m)` are smooth and
decrease rapidly. -/
lemma IsRapidlyDecaying.exists_quotient {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s)
    (h0 : ∀ (k : ℤ × ℤ) (x : ℝ), k.2 + x * k.1 = 0 → s k x = 0) :
    ∃ u : ℤ × ℤ → ℝ → ℂ, IsRapidlyDecaying u ∧
      ∀ (k : ℤ × ℤ) (x : ℝ), ((k.2 + x * k.1 : ℝ) * I) * u k x = s k x := by
  choose u hu huq hub using fun k => exists_quotient_mode (hs.contDiff k) k (h0 k)
  refine ⟨u, ⟨hu, fun j N => ?_⟩, huq⟩
  obtain ⟨C₁, h1⟩ := hs.bound j N
  obtain ⟨C₂, h2⟩ := hs.bound (j + 1) N
  refine ⟨max C₁ C₂, fun k x => ?_⟩
  have hk : 0 < modeSize k ^ N := pow_pos (zero_lt_one.trans_le (one_le_modeSize k)) N
  have h3 := hub k j (max C₁ C₂ / modeSize k ^ N)
    (fun x => by
      rw [le_div_iff₀ hk, mul_comm]
      exact (h1 k x).trans (le_max_left _ _))
    (fun x => by
      rw [le_div_iff₀ hk, mul_comm]
      exact (h2 k x).trans (le_max_right _ _)) x
  rw [le_div_iff₀ hk] at h3
  linarith

/-- The derivative of a character along a line with the slope `x`. -/
private lemma hasDerivAt_character (k : ℤ × ℤ) (x θ ζ t : ℝ) :
    HasDerivAt (fun t : ℝ => torusCharacter k (θ + x * t) (ζ + t))
      (((k.2 + x * k.1 : ℝ) * I) * torusCharacter k (θ + x * t) (ζ + t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => k.1 * (θ + x * t) + k.2 * (ζ + t)) (k.2 + x * k.1) t := by
    refine ((((hasDerivAt_id' t).const_mul x).const_add θ).const_mul (k.1 : ℝ)).fun_add
      (((hasDerivAt_id' t).const_add ζ).const_mul (k.2 : ℝ)) |>.congr_deriv ?_
    ring
  refine ((h1.ofReal_comp.mul_const I).cexp).congr_deriv ?_
  rw [torusCharacter]
  ring

/-- **Smooth solutions across rational surfaces.** Let `g` be the sum of a Fourier series with
rapidly decreasing coefficients, which vanish at their resonances `n + x m = 0`. Then the equation
`(∂_ζ + x ∂_θ) f = g` has a solution that is smooth in the parameter `x` and in the angles. -/
lemma exists_smooth_transport_of_shear {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s)
    (h0 : ∀ (k : ℤ × ℤ) (x : ℝ), k.2 + x * k.1 = 0 → s k x = 0) :
    ∃ f : ℝ → ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
      (∀ x θ ζ, f x (θ + 2 * Real.pi) ζ = f x θ ζ) ∧
      (∀ x θ ζ, f x θ (ζ + 2 * Real.pi) = f x θ ζ) ∧
      ∀ x θ ζ, HasDerivAt (fun t => f x (θ + x * t) (ζ + t)) (torusSeries s x θ ζ) 0 := by
  obtain ⟨u, hu, huq⟩ := hs.exists_quotient h0
  have hper (l : ℤ) : exp (l * (2 * Real.pi * I)) = 1 := exp_int_mul_two_pi_mul_I l
  refine ⟨torusSeries u, hu.contDiff_torusSeries, fun x θ ζ => ?_, fun x θ ζ => ?_,
    fun x θ ζ => ?_⟩
  · refine tsum_congr fun k => ?_
    rw [torusCharacter, torusCharacter, ← mul_one (exp (((k.1 * θ + k.2 * ζ : ℝ) : ℂ) * I)),
      ← hper k.1, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · refine tsum_congr fun k => ?_
    rw [torusCharacter, torusCharacter, ← mul_one (exp (((k.1 * θ + k.2 * ζ : ℝ) : ℂ) * I)),
      ← hper k.2, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · obtain ⟨C, hC⟩ := hs.bound 0 3
    have h1 := hasDerivAt_tsum (summable_inv_modeSize_pow.mul_left C)
      (g := fun k t => u k x * torusCharacter k (θ + x * t) (ζ + t))
      (g' := fun k t => s k x * torusCharacter k (θ + x * t) (ζ + t))
      (fun k t => ((hasDerivAt_character k x θ ζ t).const_mul (u k x)).congr_deriv (by
        rw [← huq k x]
        ring))
      (fun k t => by
        have h2 := hC k x
        have h3 : 0 < modeSize k ^ 3 := pow_pos (zero_lt_one.trans_le (one_le_modeSize k)) 3
        rw [iteratedDeriv_zero] at h2
        rw [norm_mul, norm_torusCharacter, mul_one, ← div_eq_mul_inv, le_div_iff₀ h3]
        linarith)
      (hu.summable x (θ + x * 0) (ζ + 0)) 0
    simpa [torusSeries] using h1

/-- The product of rapidly decreasing coefficients and a smooth function of the parameter with
compact support decreases rapidly. -/
lemma IsRapidlyDecaying.smooth_mul {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    IsRapidlyDecaying fun k x => χ x * s k x := by
  refine ⟨fun k => hχ.mul (hs.contDiff k), fun j N => ?_⟩
  choose C hC using hs.bound
  have hb (i : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B :=
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hsupp.iteratedFDeriv i)
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * C (j - i) N, fun k x => ?_⟩
  have hk : 0 < modeSize k := zero_lt_one.trans_le (one_le_modeSize k)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hχ (hs.contDiff k) x
    (n := j) (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (n := j - i)]
  have h1 := hC (j - i) N k x
  have h2 := hB i x
  have h3 : 0 ≤ B i := (norm_nonneg _).trans h2
  calc modeSize k ^ N * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
        ‖iteratedDeriv (j - i) (s k) x‖)
      = (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
        (modeSize k ^ N * ‖iteratedDeriv (j - i) (s k) x‖) := by ring
    _ ≤ (j.choose i : ℝ) * B i * C (j - i) N := by gcongr

/-- **Smooth solutions for an interval of surfaces.** If the coefficients vanish at the resonances
with `a < x < b` then there is a smooth function of `x` and the angles that is a solution for each
`x` in the smaller interval `[c, d]`. -/
lemma exists_smooth_transport_of_shear_Icc {s : ℤ × ℤ → ℝ → ℂ} (hs : IsRapidlyDecaying s)
    {a b c d : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (h0 : ∀ (k : ℤ × ℤ) (x : ℝ), x ∈ Ioo a b → k.2 + x * k.1 = 0 → s k x = 0) :
    ∃ f : ℝ → ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
      (∀ x θ ζ, f x (θ + 2 * Real.pi) ζ = f x θ ζ) ∧
      (∀ x θ ζ, f x θ (ζ + 2 * Real.pi) = f x θ ζ) ∧
      ∀ x ∈ Icc c d, ∀ θ ζ,
        HasDerivAt (fun t => f x (θ + x * t) (ζ + t)) (torusSeries s x θ ζ) 0 := by
  set δ := min (c - a) (b - d) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
  let φ : ContDiffBump ((c + d) / 2) := ⟨(d - c) / 2, (d - c) / 2 + δ, by linarith, by linarith⟩
  have hφ : ContDiff ℝ ∞ fun x => ((φ x : ℝ) : ℂ) := ofRealCLM.contDiff.comp φ.contDiff
  have hφs : HasCompactSupport fun x => ((φ x : ℝ) : ℂ) :=
    φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_smooth_transport_of_shear (hs.smooth_mul hφ hφs) (by
    intro k x hk
    by_cases hx : x ∈ Ioo a b
    · rw [h0 k x hx hk, mul_zero]
    · have h5 : φ x = 0 := by
        refine φ.zero_of_le_dist ?_
        by_contra hcon
        have hr : φ.rOut = (d - c) / 2 + δ := rfl
        rw [not_le, Real.dist_eq, abs_lt, hr] at hcon
        refine hx ⟨?_, ?_⟩
        · linarith [hcon.1, min_le_left (c - a) (b - d)]
        · linarith [hcon.2, min_le_right (c - a) (b - d)]
      rw [h5, ofReal_zero, zero_mul])
  refine ⟨f, h1, h2, h3, fun x hx θ ζ => ?_⟩
  have h5 : φ x = 1 := by
    refine φ.one_of_mem_closedBall ?_
    have hr : φ.rIn = (d - c) / 2 := rfl
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hr]
    constructor <;> linarith [hx.1, hx.2]
  refine (h4 x θ ζ).congr_deriv (tsum_congr fun k => ?_)
  simp only [h5, ofReal_one, one_mul]

/-- On each torus the equation `(∂_ζ + x² ∂_θ) f = x cos θ` has a smooth solution. -/
lemma exists_transport_of_no_shear (x : ℝ) : ∃ f : ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (Function.uncurry f) ∧ (∀ θ ζ, f (θ + 2 * Real.pi) ζ = f θ ζ) ∧
      (∀ θ ζ, f θ (ζ + 2 * Real.pi) = f θ ζ) ∧
      ∀ θ ζ, HasDerivAt (fun t => f (θ + x ^ 2 * t) (ζ + t)) (x * Real.cos θ) 0 := by
  refine ⟨fun θ _ => Real.sin θ / x, ?_, fun θ ζ => by simp only [Real.sin_add_two_pi],
    fun _ _ => rfl,
    fun θ ζ => ?_⟩
  · exact (Real.contDiff_sin.comp contDiff_fst).div_const x
  · have h1 : HasDerivAt (fun t : ℝ => θ + x ^ 2 * t) (x ^ 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (x ^ 2)).const_add θ
    refine (h1.sin.div_const x).congr_deriv ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [mul_zero, add_zero]
      field_simp

/-- **The slope must vary.** There is no continuous function of `x` and the angles that is a
solution of `(∂_ζ + x² ∂_θ) f = x cos θ` for each `x`. -/
lemma not_exists_continuous_transport_of_no_shear : ¬ ∃ f : ℝ → ℝ → ℝ → ℝ,
    Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
      (∀ x θ ζ, f x (θ + 2 * Real.pi) ζ = f x θ ζ) ∧
      (∀ x θ ζ, f x θ (ζ + 2 * Real.pi) = f x θ ζ) ∧
      ∀ x θ ζ, HasDerivAt (fun t => f x (θ + x ^ 2 * t) (ζ + t)) (x * Real.cos θ) 0 := by
  rintro ⟨f, hf, hθ, hζ, hd⟩
  have hπ := Real.pi_pos
  -- a bound for `0 ≤ x ≤ 1`
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).exists_bound_of_continuousOn
    hf.continuousOn
  have hbound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (θ ζ : ℝ) : |f x θ ζ| ≤ C := by
    obtain ⟨θ', hθ', h1⟩ := (show Function.Periodic (fun θ => f x θ ζ) (2 * Real.pi) from
      fun θ => hθ x θ ζ).exists_mem_Ico₀ Real.two_pi_pos θ
    obtain ⟨ζ', hζ', h2⟩ := (show Function.Periodic (f x θ') (2 * Real.pi) from
      fun ζ => hζ x θ' ζ).exists_mem_Ico₀ Real.two_pi_pos ζ
    rw [h1, h2]
    exact hC (x, θ', ζ') ⟨hx, Ico_subset_Icc_self hθ', Ico_subset_Icc_self hζ'⟩
  have hline (x : ℝ) (hx : x ≠ 0) (θ ζ t : ℝ) : f x (θ + x ^ 2 * t) (ζ + t) -
      Real.sin (θ + x ^ 2 * t) / x = f x θ ζ - Real.sin θ / x := by
    have h1 (t : ℝ) : HasDerivAt (fun t => f x (θ + x ^ 2 * t) (ζ + t) -
        Real.sin (θ + x ^ 2 * t) / x) 0 t := by
      have h2 := hd x (θ + x ^ 2 * t) (ζ + t)
      have h3 : HasDerivAt (fun s => f x (θ + x ^ 2 * t + x ^ 2 * s) (ζ + t + s))
          (x * Real.cos (θ + x ^ 2 * t)) (t - t) := by rwa [sub_self]
      have h4 := h3.comp_sub_const t t
      have h5 : HasDerivAt (fun t : ℝ => θ + x ^ 2 * t) (x ^ 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul (x ^ 2)).const_add θ
      have h6 := h4.fun_sub (h5.sin.div_const x)
      refine (h6.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
      · simp only
        congr 2 <;> ring
      · field_simp
        ring
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa using h2
  -- the distance from the minimum to the maximum of the sine
  set x := (1 + |C|)⁻¹ with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  have h1 := hline x hx0.ne' (-(Real.pi / 2)) 0 (Real.pi / x ^ 2)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hx0.ne'),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    Real.sin_neg, Real.sin_pi_div_two] at h1
  have h2 := abs_le.mp (hbound x ⟨hx0.le, hx1⟩ (Real.pi / 2) (0 + Real.pi / x ^ 2))
  have h3 := abs_le.mp (hbound x ⟨hx0.le, hx1⟩ (-(Real.pi / 2)) 0)
  have h4 : 1 / x = 1 + |C| := by rw [hxdef, one_div, inv_inv]
  rw [neg_div, h4] at h1
  linarith [le_abs_self C, h2.2, h3.1]
