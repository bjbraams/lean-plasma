/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!

# The equation `(∂_ζ + ι ∂_θ) f = g` on the torus with a Diophantine condition

Smooth data have a smooth solution if the slope is far from rational numbers.

## i. Overview

Let `g` be a function of two angles with mean value zero. The Fourier coefficients of a solution `f`
of `(∂_ζ + ι ∂_θ) f = g` are those of `g`, divided by `i (n + ι m)`. These divisors can be small. If
they satisfy `|n + ι m| ≥ c (1 + |m| + |n|) ^ (-τ)` for `(m, n) ≠ (0, 0)`, then the equation has a
solution with a loss of `τ + 3` derivatives. In particular there is a smooth solution for smooth
`g`. The loss is not optimal.

## ii. Key results

- `exists_transport_of_smallDivisor` : A solution with finite loss of regularity.
- `exists_smooth_transport_iff` : The smooth data for which there is a smooth solution.

## iii. Table of contents

- A. Solutions by Fourier series

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Complex UnitAddTorus TauCeti.UnitAddTorus
open scoped ContDiff Real


/-!

## A. Solutions by Fourier series

-/

/-- A continuous function of two angles is a continuous function on the unit torus. -/
private lemma exists_torusFunction {g : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry g))
    (hθ : ∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) (hζ : ∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) :
    ∃ G : UnitAddTorus (Fin 2) → ℂ, Continuous G ∧
      ∀ x : Fin 2 → ℝ, G (fun i => (x i : UnitAddCircle)) = g (2 * π * x 0) (2 * π * x 1) := by
  refine exists_continuous_comp_coe_eq
    (G := fun x : Fin 2 → ℝ => ((g (2 * π * x 0) (2 * π * x 1) : ℝ) : ℂ)) ?_ fun m x => ?_
  · exact continuous_ofReal.comp
      (hc.comp (by fun_prop : Continuous fun x : Fin 2 → ℝ => (2 * π * x 0, 2 * π * x 1)))
  · have h1 (ζ : ℝ) : Function.Periodic (fun θ => g θ ζ) (2 * π) := fun θ => hθ θ ζ
    have h2 (θ : ℝ) : Function.Periodic (g θ) (2 * π) := fun ζ => hζ θ ζ
    have h3 := (h1 (2 * π * x 1 + m 1 * (2 * π))).int_mul (m 0) (2 * π * x 0)
    have h4 := (h2 (2 * π * x 0)).int_mul (m 1) (2 * π * x 1)
    simp only [Pi.add_apply]
    rw [mul_add, mul_add, mul_comm (2 * π) (m 0 : ℝ), mul_comm (2 * π) (m 1 : ℝ)]
    exact congrArg _ (h3.trans h4)

/-- The coefficient of order zero is the mean value. -/
private lemma mFourierCoeff_zero_eq {g : ℝ → ℝ → ℝ} {G : UnitAddTorus (Fin 2) → ℂ}
    (hG : Continuous G)
    (h : ∀ x : Fin 2 → ℝ, G (fun i => (x i : UnitAddCircle)) = g (2 * π * x 0) (2 * π * x 1)) :
    mFourierCoeff G 0 =
      (((2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ ζ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, g θ ζ) : ℝ) :
        ℂ) := by
  have e1 := ((volume_preserving_finTwoArrow UnitAddCircle).symm _).integral_comp' G
  have hcont : Continuous fun p : UnitAddCircle × UnitAddCircle =>
      G (MeasurableEquiv.finTwoArrow.symm p) := by
    refine hG.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have e2 : ∫ p : UnitAddCircle × UnitAddCircle, G (MeasurableEquiv.finTwoArrow.symm p) =
      ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, G (MeasurableEquiv.finTwoArrow.symm (x, y)) :=
    integral_prod_symm _ (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
  have e3 (a b : ℝ) : G (MeasurableEquiv.finTwoArrow.symm
      ((a : UnitAddCircle), (b : UnitAddCircle)))
      = g (2 * π * a) (2 * π * b) := by
    refine Eq.trans (congrArg G (funext fun i => ?_)) (h ![a, b])
    fin_cases i <;> rfl
  have hπ : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [mFourierCoeff_eq_integral_volume, neg_zero]
  simp only [mFourier_zero, ContinuousMap.one_apply, one_smul]
  rw [← e1, e2, ← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [← UnitAddCircle.intervalIntegral_preimage 0, e3, intervalIntegral.integral_ofReal]
  congr 1
  have e4 (F : ℝ → ℝ) : ∫ x in (0 : ℝ)..0 + 1, F (2 * π * x) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F θ := by
    simp
  rw [← e4 fun ζ => ∫ θ in (0 : ℝ)..2 * π, g θ ζ, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ => e4 fun θ => g θ (2 * π * y)

/-- The continuity class of a function of two angles passes to the function on the torus. -/
private lemma contDiff_torusFunction {g : ℝ → ℝ → ℝ} {G : UnitAddTorus (Fin 2) → ℂ} {N : ℕ∞}
    (hg : ContDiff ℝ N (Function.uncurry g))
    (h : ∀ x : Fin 2 → ℝ, G (fun i => (x i : UnitAddCircle)) = g (2 * π * x 0) (2 * π * x 1)) :
    ContDiff ℝ N fun x : Fin 2 → ℝ => G (fun i => (x i : UnitAddCircle)) := by
  simp only [h]
  exact ofRealCLM.contDiff.comp (hg.comp
    (by fun_prop : ContDiff ℝ N fun x : Fin 2 → ℝ => (2 * π * x 0, 2 * π * x 1)))

/-- The decay of the coefficients of a function with continuous derivatives. -/
private lemma exists_coeff_bound {G : UnitAddTorus (Fin 2) → ℂ} {N : ℕ}
    (hG : ContDiff ℝ N fun x : Fin 2 → ℝ => G (fun i => (x i : UnitAddCircle))) :
    ∃ C, 0 ≤ C ∧ ∀ n, (1 + ‖n‖) ^ N * ‖mFourierCoeff G n‖ ≤ C := by
  choose! M hM using fun (j : ℕ) (hj : j ≤ N) => exists_forall_norm_iteratedFDeriv_le G
    (hG.continuous_iteratedFDeriv (by exact_mod_cast hj))
  have hb : DerivBound N (∑ j ∈ Finset.range (N + 1), |M j|) G := by
    rw [derivBound_iff]
    intro j hj x
    exact ((hM j hj x).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun j => |M j|) (fun i _ => abs_nonneg (M i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  exact ⟨_, mul_nonneg (by positivity) hb.nonneg, one_add_norm_pow_mul_norm_mFourierCoeff_le hG hb⟩

/-- A bound for the coefficients gives the summability with a power as a weight. -/
private lemma summable_of_bound {d : (Fin 2 → ℤ) → ℂ} {K C : ℝ} {N k : ℕ} (hk : k ≤ N)
    (hd : ∀ n, (1 + ‖n‖) ^ (N + 3) * ‖d n‖ ≤ C) (hK : 0 ≤ K) :
    Summable fun n => ‖d n‖ * (K * ‖n‖) ^ k := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left (K ^ k * C))
  have h1 : ‖n‖ ^ k ≤ (1 + ‖n‖) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg n) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg n]) hk)
  rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖d n‖ * (K * ‖n‖) ^ k * (1 + ‖n‖) ^ (2 + 1)
      = K ^ k * (‖n‖ ^ k * (1 + ‖n‖) ^ 3 * ‖d n‖) := by ring
    _ ≤ K ^ k * ((1 + ‖n‖) ^ N * (1 + ‖n‖) ^ 3 * ‖d n‖) := by gcongr
    _ = K ^ k * ((1 + ‖n‖) ^ (N + 3) * ‖d n‖) := by ring
    _ ≤ K ^ k * C := by gcongr; exact hd n

/-- A function of two angles whose coefficients decrease as the power `N + 3` is of class `C^N`. -/
private lemma contDiff_tsum_of_bound {d : (Fin 2 → ℤ) → ℂ} {C : ℝ} {N : ℕ}
    (hd : ∀ n, (1 + ‖n‖) ^ (N + 3) * ‖d n‖ ≤ C) :
    ContDiff ℝ N fun x : Fin 2 → ℝ => ∑' n, d n • mFourier n (fun i => (x i : UnitAddCircle)) := by
  have hm (n : Fin 2 → ℤ) : ContDiff ℝ ∞ fun x : Fin 2 → ℝ =>
      mFourier n (fun i => (x i : UnitAddCircle)) :=
    mem_smoothFunctions.1 (mFourier_mem_smoothFunctions n)
  refine contDiff_tsum (N := N) (fun n => ((hm n).of_le (by exact_mod_cast le_top)).const_smul
    (d n))
    (v := fun k n => ‖d n‖ * (2 * π * Fintype.card (Fin 2) * ‖n‖) ^ k) (fun k hk => ?_)
    fun k n x _ => ?_
  · exact summable_of_bound (by exact_mod_cast hk) hd (by positivity)
  · rw [iteratedFDeriv_const_smul_apply' ((hm n).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mFourier_le n k x) (norm_nonneg _)

/-- The derivative of a Fourier monomial along the lines `θ - ι ζ = const`. -/
private lemma hasDerivAt_mFourier_line (ι θ ζ : ℝ) (n : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => mFourier n
        (fun i => ((![(θ + ι * t) / (2 * π), (ζ + t) / (2 * π)] i : ℝ) : UnitAddCircle)))
      (((n 1 + n 0 * ι : ℝ) * I) * mFourier n
        (fun i => ((![(θ + ι * t) / (2 * π), (ζ + t) / (2 * π)] i : ℝ) : UnitAddCircle))) t := by
  simp only [mFourier_coe_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : HasDerivAt (fun t : ℝ => n 0 * (θ + ι * t) + n 1 * (ζ + t)) (n 1 + n 0 * ι) t := by
    refine ((((hasDerivAt_id' t).const_mul ι).const_add θ).const_mul (n 0 : ℝ)).fun_add
      (((hasDerivAt_id' t).const_add ζ).const_mul (n 1 : ℝ)) |>.congr_deriv ?_
    ring
  have h2 := (h1.ofReal_comp.mul_const I).cexp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e (t : ℝ) : 2 * (π : ℂ) * I * (n 0 * (((θ + ι * t) / (2 * π) : ℝ) : ℂ) +
      n 1 * (((ζ + t) / (2 * π) : ℝ) : ℂ)) = ((n 0 * (θ + ι * t) + n 1 * (ζ + t) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  simp only [e]
  exact h2.congr_deriv (mul_comm _ _)

/-- A Fourier series along the lines `θ - ι ζ = const` can be differentiated term by term if the
coefficients `d` and the coefficients `a` of the derivative are summable. -/
private lemma hasDerivAt_tsum_mFourier_line {a d : (Fin 2 → ℤ) → ℂ} {ι : ℝ}
    (hda : ∀ n, ((n 1 + n 0 * ι : ℝ) * I) * d n = a n) (ha : Summable fun n => ‖a n‖)
    (hd : Summable fun n => ‖d n‖) (θ ζ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' n, d n • mFourier n
        (fun i => ((![(θ + ι * t) / (2 * π), (ζ + t) / (2 * π)] i : ℝ) : UnitAddCircle)))
      (∑' n, a n • mFourier n (fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle)))
      0 := by
  refine (hasDerivAt_tsum (y₀ := (0 : ℝ)) ha (fun n t =>
    (hasDerivAt_mFourier_line ι θ ζ n t).const_smul (d n)) (fun n t => ?_) ?_ 0).congr_deriv ?_
  · rw [smul_eq_mul, ← mul_assoc, mul_comm (d n), hda, norm_mul, norm_mFourier_apply, mul_one]
  · refine Summable.of_norm (hd.congr fun n => ?_)
    rw [Pi.smul_apply, norm_smul, norm_mFourier_apply, mul_one]
  · simp only [mul_zero, add_zero]
    refine tsum_congr fun n => ?_
    rw [smul_eq_mul, ← mul_assoc, mul_comm (d n), hda, smul_eq_mul]

/-- The Fourier series of a function of two angles converges to the function if the coefficients are
summable. -/
private lemma tsum_mFourierCoeff_eq {g : ℝ → ℝ → ℝ} {G : UnitAddTorus (Fin 2) → ℂ}
    (hG : Continuous G)
    (h : ∀ x : Fin 2 → ℝ, G (fun i => (x i : UnitAddCircle)) = g (2 * π * x 0) (2 * π * x 1))
    (hs : Summable fun n => ‖mFourierCoeff G n‖) (θ ζ : ℝ) :
    ∑' n, mFourierCoeff G n •
      mFourier n (fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle)) = g θ ζ := by
  have h3 := hasSum_mFourier_series_apply_of_summable (f := ⟨G, hG⟩) hs.of_norm
    (fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle))
  have h4 := h ![θ / (2 * π), ζ / (2 * π)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h4
  rw [ContinuousMap.coe_mk, h4] at h3
  exact h3.tsum_eq

/-- The Diophantine condition for the divisors in terms of the wavenumber `n`, which is a pair of
integers. -/
private lemma divisor_bound {ι c : ℝ} {τ : ℕ}
    (hι : ∀ m n : ℤ, (m, n) ≠ (0, 0) → c / (1 + |(m : ℝ)| + |(n : ℝ)|) ^ τ ≤ |n + m * ι|)
    {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    c / (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ τ ≤ |(n 1 + n 0 * ι : ℝ)| := by
  refine hι (n 0) (n 1) fun h => hn ?_
  rw [Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- The division of a coefficient `a` by a divisor `n + ι m` that satisfies a Diophantine condition
with the exponent `τ` costs `τ` powers of the wavenumber. -/
private lemma norm_div_divisor_le {ι c : ℝ} {τ : ℕ} (hc : 0 < c) {n : Fin 2 → ℤ}
    (h1 : c / (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ τ ≤ |(n 1 + n 0 * ι : ℝ)|) (a : ℂ) :
    ‖a / ((n 1 + n 0 * ι : ℝ) * I)‖ ≤ 2 ^ τ / c * ((1 + ‖n‖) ^ τ * ‖a‖) := by
  have h2 : (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ τ ≤ 2 ^ τ * (1 + ‖n‖) ^ τ := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ τ
    have h3 := norm_le_pi_norm n 0
    have h4 := norm_le_pi_norm n 1
    rw [Int.norm_eq_abs] at h3 h4
    linarith
  have h3 : 0 < (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ τ := by positivity
  have h4 : 0 < |(n 1 + n 0 * ι : ℝ)| := lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ h3] at h1
  rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, div_le_iff₀ h4]
  have h5 : 1 ≤ 2 ^ τ / c * (1 + ‖n‖) ^ τ * |(n 1 + n 0 * ι : ℝ)| := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 h4.le
  calc ‖a‖ = 1 * ‖a‖ := (one_mul _).symm
    _ ≤ 2 ^ τ / c * (1 + ‖n‖) ^ τ * |(n 1 + n 0 * ι : ℝ)| * ‖a‖ := by gcongr
    _ = _ := by ring

/-- The points of the unit torus for the angles `θ + 2 π` and `θ` are the same. -/
private lemma coe_angle_add_fst (θ ζ : ℝ) :
    (fun i => ((![(θ + 2 * π) / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle)) =
      fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle) := by
  funext i
  fin_cases i
  · simp [add_div, Real.two_pi_pos.ne']
  · rfl

/-- The points of the unit torus for the angles `ζ + 2 π` and `ζ` are the same. -/
private lemma coe_angle_add_snd (θ ζ : ℝ) :
    (fun i => ((![θ / (2 * π), (ζ + 2 * π) / (2 * π)] i : ℝ) : UnitAddCircle)) =
      fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle) := by
  funext i
  fin_cases i
  · rfl
  · simp [add_div, Real.two_pi_pos.ne']

/-- Let the divisors `n + ι m` satisfy a Diophantine condition with the exponent `τ`, and let `g` be
a function of two angles of class `C^(τ + 3)` with mean value zero. Then `(∂_ζ + ι ∂_θ) f = g` has a
solution, which is of class `C^N` whenever `g` is of class `C^(N + τ + 3)`. -/
lemma exists_transport_of_smallDivisor {ι c : ℝ} {τ : ℕ} (hc : 0 < c)
    (hι : ∀ m n : ℤ, (m, n) ≠ (0, 0) → c / (1 + |(m : ℝ)| + |(n : ℝ)|) ^ τ ≤ |n + m * ι|)
    {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ (τ + 3 : ℕ) (Function.uncurry g))
    (hθ : ∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) (hζ : ∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ)
    (hmean : ∫ ζ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, g θ ζ = 0) :
    ∃ f : ℝ → ℝ → ℝ, (∀ θ ζ, f (θ + 2 * π) ζ = f θ ζ) ∧ (∀ θ ζ, f θ (ζ + 2 * π) = f θ ζ) ∧
      (∀ N : ℕ, ContDiff ℝ (N + τ + 3 : ℕ) (Function.uncurry g) →
        ContDiff ℝ N (Function.uncurry f)) ∧
      ∀ θ ζ, HasDerivAt (fun t => f (θ + ι * t) (ζ + t)) (g θ ζ) 0 := by
  obtain ⟨G, hG, hGg⟩ := exists_torusFunction hg.continuous hθ hζ
  set d : (Fin 2 → ℤ) → ℂ := fun n => mFourierCoeff G n / ((n 1 + n 0 * ι : ℝ) * I) with hd
  have hcoeff0 : mFourierCoeff G 0 = 0 := by rw [mFourierCoeff_zero_eq hG hGg, hmean]; simp
  have hdn (n : Fin 2 → ℤ) : ((n 1 + n 0 * ι : ℝ) * I) * d n = mFourierCoeff G n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hd, hcoeff0]
    · refine mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr fun h => ?_) I_ne_zero)
      have h1 := divisor_bound hι hn
      rw [h, abs_zero] at h1
      exact absurd h1 (not_le.mpr (by positivity))
  have hdK (N : ℕ) (hN : ContDiff ℝ (N + τ + 3 : ℕ) (Function.uncurry g)) :
      ∃ C, ∀ n, (1 + ‖n‖) ^ (N + 3) * ‖d n‖ ≤ C := by
    obtain ⟨C, hC0, hC⟩ := exists_coeff_bound (N := N + τ + 3)
      (contDiff_torusFunction (N := (N + τ + 3 : ℕ)) hN hGg)
    refine ⟨2 ^ τ / c * C, fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [hd, hcoeff0, zero_div, norm_zero, mul_zero]
      positivity
    calc (1 + ‖n‖) ^ (N + 3) * ‖d n‖
        ≤ (1 + ‖n‖) ^ (N + 3) * (2 ^ τ / c * ((1 + ‖n‖) ^ τ * ‖mFourierCoeff G n‖)) := by
          gcongr
          exact norm_div_divisor_le hc (divisor_bound hι hn) _
      _ = 2 ^ τ / c * ((1 + ‖n‖) ^ (N + τ + 3) * ‖mFourierCoeff G n‖) := by ring
      _ ≤ 2 ^ τ / c * C := by gcongr; exact hC n
  refine ⟨fun θ ζ => (∑' n, d n • mFourier n
    (fun i => ((![θ / (2 * π), ζ / (2 * π)] i : ℝ) : UnitAddCircle))).re, fun θ ζ => ?_,
    fun θ ζ => ?_, fun N hN => ?_, fun θ ζ => ?_⟩
  · simp only [coe_angle_add_fst]
  · simp only [coe_angle_add_snd]
  · obtain ⟨C, hC⟩ := hdK N hN
    have hin : ContDiff ℝ N fun p : ℝ × ℝ => (![p.1 / (2 * π), p.2 / (2 * π)] : Fin 2 → ℝ) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_fst.div_const _
      · exact contDiff_snd.div_const _
    exact reCLM.contDiff.comp ((contDiff_tsum_of_bound hC).comp hin)
  · obtain ⟨C, hC⟩ := hdK 0 (by simpa using hg)
    obtain ⟨C', -, hC'⟩ := exists_coeff_bound (N := τ + 3)
      (contDiff_torusFunction (N := (τ + 3 : ℕ)) hg hGg)
    have hsG : Summable fun n => ‖mFourierCoeff G n‖ := by
      simpa using summable_of_bound (K := 1) (Nat.zero_le τ) hC' zero_le_one
    have hsd : Summable fun n => ‖d n‖ := by
      simpa using summable_of_bound (K := 1) (Nat.zero_le 0) hC zero_le_one
    have h1 := hasDerivAt_tsum_mFourier_line hdn hsG hsd θ ζ
    rw [tsum_mFourierCoeff_eq hG hGg hsG] at h1
    exact reCLM.hasFDerivAt.comp_hasDerivAt 0 h1

/-- Let the divisors `n + ι m` satisfy a Diophantine condition and let `g` be a smooth function of
two angles. Then `(∂_ζ + ι ∂_θ) f = g` has a smooth solution if and only if the mean value of `g` is
zero. -/
lemma exists_smooth_transport_iff {ι c : ℝ} {τ : ℕ} (hc : 0 < c)
    (hι : ∀ m n : ℤ, (m, n) ≠ (0, 0) → c / (1 + |(m : ℝ)| + |(n : ℝ)|) ^ τ ≤ |n + m * ι|)
    {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hθ : ∀ θ ζ, g (θ + 2 * π) ζ = g θ ζ) (hζ : ∀ θ ζ, g θ (ζ + 2 * π) = g θ ζ) :
    (∃ f : ℝ → ℝ → ℝ, (∀ θ ζ, f (θ + 2 * π) ζ = f θ ζ) ∧ (∀ θ ζ, f θ (ζ + 2 * π) = f θ ζ) ∧
      ContDiff ℝ ∞ (Function.uncurry f) ∧
      ∀ θ ζ, HasDerivAt (fun t => f (θ + ι * t) (ζ + t)) (g θ ζ) 0) ↔
      ∫ ζ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, g θ ζ = 0 := by
  constructor
  · rintro ⟨f, hfθ, hfζ, hf, hfg⟩
    obtain ⟨F, hF, hFf⟩ := exists_torusFunction hf.continuous hfθ hfζ
    obtain ⟨G, hG, hGg⟩ := exists_torusFunction hg.continuous hθ hζ
    have hπ := Real.two_pi_pos.ne'
    have h1 := mFourierCoeff_eq_smul_of_hasDerivAt (w := ![ι / (2 * π), 1 / (2 * π)]) hF hG
      (fun z => ?_) 0
    · rw [mFourierCoeff_zero_eq hG hGg] at h1
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_smul,
        ofReal_eq_zero, mul_eq_zero, inv_eq_zero, hπ, false_or] at h1
      exact h1
    · obtain ⟨x, rfl⟩ := surjective_coe z
      have h2 := (hfg (2 * π * x 0) (2 * π * x 1)).ofReal_comp
      rw [← hGg] at h2
      refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
      have h3 := hFf (x + fun i => t * ![ι / (2 * π), 1 / (2 * π)] i)
      have h4 : (fun i => (((x + fun i => t * ![ι / (2 * π), 1 / (2 * π)] i) i : ℝ) :
          UnitAddCircle)) = (fun i => (x i : UnitAddCircle)) + fun i =>
            ((t * ![ι / (2 * π), 1 / (2 * π)] i : ℝ) : UnitAddCircle) := rfl
      rw [h4] at h3
      refine h3.trans ?_
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2 <;> field_simp
  · intro hmean
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_transport_of_smallDivisor hc hι
      (contDiff_infty.mp hg _) hθ hζ hmean
    exact ⟨f, h1, h2, contDiff_infty.mpr fun N => h3 N (contDiff_infty.mp hg _), h4⟩

end
