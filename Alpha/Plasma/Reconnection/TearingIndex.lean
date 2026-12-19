/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The existence of the tearing stability index

The jump of the logarithmic derivative of the flux at the resonant surface.

## i. Overview

Let `F(x)` be the component of the equilibrium magnetic field along the wave vector of a tearing
mode, with the resonant surface at `x = 0`, so that `F(0) = 0` and `F'(0) ≠ 0`. The perturbed flux
function satisfies `ψ'' = (k² + F'' / F) ψ` on both sides of the surface. The index `Δ'` is the jump
of `ψ' / ψ` at `x = 0`. Its definition needs the one-sided limits of `ψ` and `ψ'`.

If the coefficient of the equation is integrable up to the surface then both limits exist. This is
the case if `F''(0) = 0`, for example in a symmetric current sheet. In general
`F'' / F = c / x + O(1)` with `c = F''(0) / F'(0)`. Then `ψ` still has a limit `ψ(0)`, but `ψ'`
behaves as `c ψ(0) log x`, and the limit of `ψ'` exists only if `c ψ(0) = 0`. The logarithmic terms
on the two sides of the surface are equal if `ψ` is continuous there. The symmetric difference
`ψ'(x) - ψ'(-x)` therefore always has a limit. This limit is taken as `Δ' ψ(0)` in the general case.

## ii. Key results

- `Plasma.exists_tendsto_of_integrable` : The limits exist for an integrable coefficient.
- `Plasma.exists_tendsto_sub_log` : The logarithmic behaviour for a coefficient with a simple pole.
- `Plasma.exists_tendsto_deriv_iff` : The condition for the existence of the one-sided derivative.
- `Plasma.abs_profileRatio_sub_le` : The pole of `F'' / F` at the resonant surface.
- `Plasma.exists_tendsto_symmetric_difference` : The limit of `ψ'(x) - ψ'(-x)`.

## iii. Table of contents

- A. Linear systems with integrable coefficients
- B. A coefficient with a simple pole
- C. The coefficient of the outer equation
- D. The symmetric difference

## iv. References

* H. P. Furth, J. Killeen and M. N. Rosenbluth, Finite-resistivity instabilities of a sheet pinch.
  [ref: furth_killeen_rosenbluth_1963]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
-/

@[expose] public section

namespace Plasma

open Filter MeasureTheory Set Topology

/-!

## A. Linear systems with integrable coefficients

-/

/-- A function with an integrable and continuous derivative on `(0, X]` has a limit at `0`. -/
private lemma exists_tendsto_of_integrableOn_deriv {y g : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (g x) x) (hg : ContinuousOn g (Ioc 0 X))
    (hgi : IntegrableOn g (Ioc 0 X)) : ∃ L, Tendsto y (𝓝[>] 0) (𝓝 L) := by
  have h1 : IntegrableOn g (uIcc 0 X) := by
    rwa [uIcc_of_le hX.le, integrableOn_Icc_iff_integrableOn_Ioc]
  have h2 := (intervalIntegral.continuousOn_primitive_interval_left h1) 0 left_mem_uIcc
  refine ⟨y X - ∫ t in (0 : ℝ)..X, g t, ?_⟩
  have h3 : Tendsto (fun x => y X - ∫ t in x..X, g t) (𝓝[>] 0)
      (𝓝 (y X - ∫ t in (0 : ℝ)..X, g t)) := by
    refine tendsto_const_nhds.sub (h2.tendsto.mono_left ?_)
    rw [uIcc_of_le hX.le]
    refine nhdsWithin_le_iff.mpr ?_
    exact mem_of_superset (Ioc_mem_nhdsGT hX) Ioc_subset_Icc_self
  refine h3.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hX] with x hx
  have hsub : uIcc x X ⊆ Ioc 0 X := by
    rw [uIcc_of_le hx.2]
    exact fun t ht => ⟨hx.1.trans_le ht.1, ht.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hy t (hsub ht))
    (hg.mono hsub).intervalIntegrable, sub_sub_cancel]

/-- The quadratic form `2 y (a y + b z) + 2 z (c y + d z)` is at most
`2 (|a| + |b| + |c| + |d|) (1 + y² + z²)` in absolute value. -/
private lemma abs_quadratic_le (y z a b c d : ℝ) :
    |2 * y * (a * y + b * z) + 2 * z * (c * y + d * z)| ≤
      2 * (|a| + |b| + |c| + |d|) * (1 + y ^ 2 + z ^ 2) := by
  have e1 : |y * y| ≤ 1 + y ^ 2 + z ^ 2 := by
    rw [abs_mul_self]
    nlinarith [sq_nonneg z]
  have e2 : |z * z| ≤ 1 + y ^ 2 + z ^ 2 := by
    rw [abs_mul_self]
    nlinarith [sq_nonneg y]
  have e3 : |y * z| ≤ 1 + y ^ 2 + z ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y + z), sq_nonneg (y - z)]
  have e4 : 2 * y * (a * y + b * z) + 2 * z * (c * y + d * z) =
      2 * (a * (y * y) + b * (y * z) + c * (y * z) + d * (z * z)) := by ring
  have e5 (u v : ℝ) (hv : |v| ≤ 1 + y ^ 2 + z ^ 2) : |u * v| ≤ |u| * (1 + y ^ 2 + z ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg u)
  have e6 := abs_add_le (a * (y * y) + b * (y * z) + c * (y * z)) (d * (z * z))
  have e7 := abs_add_le (a * (y * y) + b * (y * z)) (c * (y * z))
  have e8 := abs_add_le (a * (y * y)) (b * (y * z))
  rw [e4, abs_mul, abs_two]
  linarith [e5 a _ e1, e5 b _ e3, e5 c _ e3, e5 d _ e2]

/-- A positive function `N` on `(0, X]` with `|N'| ≤ K N`, where `K ≥ 0` is integrable up to `0`, is
at most `N(X)` times the exponential of the integral of `K`. -/
private lemma le_mul_exp_integral_of_abs_deriv_le {N N' K : ℝ → ℝ} {X : ℝ}
    (hN0 : ∀ x, 0 < N x) (hNd : ∀ x ∈ Ioc 0 X, HasDerivAt N (N' x) x)
    (hN'c : ContinuousOn N' (Ioc 0 X)) (hK0 : ∀ x, 0 ≤ K x) (hKi : IntegrableOn K (Ioc 0 X))
    (hN'K : ∀ x, |N' x| ≤ K x * N x) {x : ℝ} (hx : x ∈ Ioc 0 X) :
    N x ≤ N X * Real.exp (∫ t in Ioc 0 X, K t) := by
  have hsub : uIcc x X ⊆ Ioc 0 X := by
    rw [uIcc_of_le hx.2]
    exact fun t ht => ⟨hx.1.trans_le ht.1, ht.2⟩
  have hNc : ContinuousOn N (Ioc 0 X) := fun t ht => (hNd t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn (fun t => N' t / N t) (uIcc x X) :=
    (hN'c.mono hsub).div (hNc.mono hsub) fun t _ => (hN0 t).ne'
  -- The logarithm of `N` changes by at most the integral of `K`.
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hNd t (hsub ht)).log (hN0 t).ne') hqc.intervalIntegrable
  have hKx : IntegrableOn K (Ioc x X) := hKi.mono_set (Ioc_subset_Ioc_left hx.1.le)
  have h2 : |∫ t in x..X, N' t / N t| ≤ ∫ t in Ioc 0 X, K t := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.2 (.of_forall fun t _ => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr hKx)).trans ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hN0 t), div_le_iff₀ (hN0 t)]
      exact hN'K t
    · rw [intervalIntegral.integral_of_le hx.2]
      exact setIntegral_mono_set hKi (.of_forall hK0)
        (.of_forall fun t ht => Ioc_subset_Ioc_left hx.1.le ht)
  rw [h1, abs_le] at h2
  have h3 : Real.log (N x) ≤ Real.log (N X) + ∫ t in Ioc 0 X, K t := by linarith [h2.1]
  rw [← Real.exp_log (hN0 x)]
  refine (Real.exp_le_exp.mpr h3).trans ?_
  rw [Real.exp_add, Real.exp_log (hN0 X)]

/-- The solutions of a linear system of two equations on `(0, X]` with continuous coefficients that
are integrable up to `0` have limits at `0`. -/
lemma exists_tendsto_of_integrable_system {y z a b c d : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (a x * y x + b x * z x) x)
    (hz : ∀ x ∈ Ioc 0 X, HasDerivAt z (c x * y x + d x * z x) x)
    (ha : ContinuousOn a (Ioc 0 X)) (hb : ContinuousOn b (Ioc 0 X))
    (hc : ContinuousOn c (Ioc 0 X)) (hd : ContinuousOn d (Ioc 0 X))
    (hai : IntegrableOn a (Ioc 0 X)) (hbi : IntegrableOn b (Ioc 0 X))
    (hci : IntegrableOn c (Ioc 0 X)) (hdi : IntegrableOn d (Ioc 0 X)) :
    (∃ L, Tendsto y (𝓝[>] 0) (𝓝 L)) ∧ ∃ L, Tendsto z (𝓝[>] 0) (𝓝 L) := by
  have hyc : ContinuousOn y (Ioc 0 X) := fun x hx => (hy x hx).continuousAt.continuousWithinAt
  have hzc : ContinuousOn z (Ioc 0 X) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  set K : ℝ → ℝ := fun x => 2 * (|a x| + |b x| + |c x| + |d x|) with hK
  have hKi : IntegrableOn K (Ioc 0 X) :=
    (((hai.abs.add hbi.abs).add hci.abs).add hdi.abs).const_mul 2
  have hK0 (x : ℝ) : 0 ≤ K x := by positivity
  set N : ℝ → ℝ := fun x => 1 + y x ^ 2 + z x ^ 2 with hN
  have hN1 (x : ℝ) : 1 ≤ N x := by
    simp only [hN]
    nlinarith [sq_nonneg (y x), sq_nonneg (z x)]
  have hN0 (x : ℝ) : 0 < N x := one_pos.trans_le (hN1 x)
  set N' : ℝ → ℝ := fun x => 2 * y x * (a x * y x + b x * z x) + 2 * z x * (c x * y x + d x * z x)
  have hNd : ∀ x ∈ Ioc 0 X, HasDerivAt N (N' x) x := fun x hx => by
    refine ((((hy x hx).fun_pow 2).const_add 1).fun_add ((hz x hx).fun_pow 2)).congr_deriv ?_
    simp [N']
  have hyN (x : ℝ) : |y x| ≤ N x := by
    simp only [hN]
    nlinarith [sq_nonneg (|y x| - 1), sq_abs (y x), sq_nonneg (z x), abs_nonneg (y x)]
  have hzN (x : ℝ) : |z x| ≤ N x := by
    simp only [hN]
    nlinarith [sq_nonneg (|z x| - 1), sq_abs (z x), sq_nonneg (y x), abs_nonneg (z x)]
  have hN'c : ContinuousOn N' (Ioc 0 X) := by
    simp only [N']
    fun_prop
  -- The function `N` is bounded by the integral of the coefficients.
  set R := N X * Real.exp (∫ t in Ioc 0 X, K t)
  have hNR : ∀ x ∈ Ioc 0 X, N x ≤ R := fun x hx =>
    le_mul_exp_integral_of_abs_deriv_le hN0 hNd hN'c hK0 hKi
      (fun x => abs_quadratic_le (y x) (z x) (a x) (b x) (c x) (d x)) hx
  have hbound (u v : ℝ → ℝ) (hu : ContinuousOn u (Ioc 0 X)) (hv : ContinuousOn v (Ioc 0 X))
      (hui : IntegrableOn u (Ioc 0 X)) (hvN : ∀ x, |v x| ≤ N x) :
      IntegrableOn (fun x => u x * v x) (Ioc 0 X) := by
    refine (hui.abs.const_mul R).mono' ((hu.mul hv).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm R]
    exact mul_le_mul_of_nonneg_left ((hvN x).trans (hNR x hx)) (abs_nonneg _)
  exact ⟨exists_tendsto_of_integrableOn_deriv hX hy ((ha.mul hyc).add (hb.mul hzc))
      ((hbound a y ha hyc hai hyN).add (hbound b z hb hzc hbi hzN)),
    exists_tendsto_of_integrableOn_deriv hX hz ((hc.mul hyc).add (hd.mul hzc))
      ((hbound c y hc hyc hci hyN).add (hbound d z hd hzc hdi hzN))⟩

/-- If the coefficient `V` is integrable up to the resonant surface then the solutions of
`ψ'' = V ψ` and their derivatives have one-sided limits at the surface. -/
lemma exists_tendsto_of_integrable {ψ ψ' V : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (h₁ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ (ψ' x) x) (h₂ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ' (V x * ψ x) x)
    (hV : ContinuousOn V (Ioc 0 X)) (hVi : IntegrableOn V (Ioc 0 X)) :
    (∃ L, Tendsto ψ (𝓝[>] 0) (𝓝 L)) ∧ ∃ L, Tendsto ψ' (𝓝[>] 0) (𝓝 L) := by
  have hc (c : ℝ) : IntegrableOn (fun _ => c) (Ioc 0 X) := integrableOn_const (by simp)
  exact exists_tendsto_of_integrable_system (a := fun _ => 0) (b := fun _ => 1) (d := fun _ => 0)
    hX (fun x hx => (h₁ x hx).congr_deriv (by ring)) (fun x hx => (h₂ x hx).congr_deriv (by ring))
    continuousOn_const continuousOn_const hV continuousOn_const (hc 0) (hc 1) hVi (hc 0)

/-!

## B. A coefficient with a simple pole

-/

/-- The square of the logarithm is integrable up to `0`. -/
private lemma integrableOn_log_sq (X : ℝ) :
    IntegrableOn (fun x => Real.log x ^ 2) (Ioc 0 X) := by
  rcases le_or_gt X 0 with h | hX
  · simp [Ioc_eq_empty_of_le h]
  have h1 : ContinuousOn (fun x : ℝ => 4 * (√x * Real.log √x) ^ 2 - 2 * (x * Real.log x) + 2 * x)
      (Icc 0 X) := by
    have h2 := Real.continuous_mul_log
    have h3 : Continuous fun x : ℝ => √x * Real.log √x := h2.comp Real.continuous_sqrt
    fun_prop
  refine intervalIntegral.integrableOn_deriv_of_nonneg h1 (fun x hx => ?_) fun x _ => sq_nonneg _
  have hx0 : x ≠ 0 := hx.1.ne'
  have h4 : HasDerivAt (fun x => x * Real.log x ^ 2 - 2 * (x * Real.log x) + 2 * x)
      (Real.log x ^ 2) x := by
    have hl := Real.hasDerivAt_log hx0
    refine ((((hasDerivAt_id' x).fun_mul (hl.fun_pow 2)).fun_sub
      (((hasDerivAt_id' x).fun_mul hl).const_mul 2)).fun_add
        ((hasDerivAt_id' x).const_mul 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx.1] with y hy
  rw [mul_pow, Real.sq_sqrt hy.le, Real.log_sqrt hy.le]
  ring

/-- The product `√x log x` tends to `0` as `x` decreases to `0`. -/
private lemma tendsto_sqrt_mul_log : Tendsto (fun x => √x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun x => 2 * (√x * Real.log √x)) (𝓝[>] 0) (𝓝 0) := by
    have h3 := ((Real.continuous_mul_log.comp Real.continuous_sqrt).tendsto 0).const_mul 2
    simp only [Function.comp_apply, Real.sqrt_zero, zero_mul, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.log_sqrt (le_of_lt hx)]
  ring

/-- Let `V = c / x + W` with `W` integrable up to the resonant surface. A solution of `ψ'' = V ψ`
has a limit `ψ(0)` at the surface, and `ψ' - c ψ(0) log x` has a limit. -/
lemma exists_tendsto_sub_log {ψ ψ' W : ℝ → ℝ} {c X : ℝ} (hX : 0 < X)
    (h₁ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ' ((c / x + W x) * ψ x) x)
    (hW : ContinuousOn W (Ioc 0 X)) (hWi : IntegrableOn W (Ioc 0 X)) :
    ∃ L₀ L₁, Tendsto ψ (𝓝[>] 0) (𝓝 L₀) ∧
      Tendsto (fun x => ψ' x - c * L₀ * Real.log x) (𝓝[>] 0) (𝓝 L₁) := by
  have hlog : ContinuousOn Real.log (Ioc 0 X) :=
    Real.continuousOn_log.mono fun x hx => hx.1.ne'
  have hlogi : IntegrableOn Real.log (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      intervalIntegral.intervalIntegrable_log'
  -- The function `u = ψ' - c ψ log x` and `ψ` satisfy a system with integrable coefficients.
  obtain ⟨⟨L₀, h0⟩, L₁, h1⟩ := exists_tendsto_of_integrable_system (y := ψ)
    (z := fun x => ψ' x - c * Real.log x * ψ x) (a := fun x => c * Real.log x) (b := fun _ => 1)
    (c := fun x => W x - c ^ 2 * Real.log x ^ 2) (d := fun x => -c * Real.log x) hX
    (fun x hx => (h₁ x hx).congr_deriv (by ring))
    (fun x hx => by
      refine ((h₂ x hx).fun_sub (((Real.hasDerivAt_log hx.1.ne').const_mul c).fun_mul
        (h₁ x hx))).congr_deriv ?_
      have := hx.1.ne'
      field_simp
      ring)
    (by fun_prop) continuousOn_const (by fun_prop) (by fun_prop) (hlogi.const_mul c)
    (integrableOn_const (by simp)) (hWi.sub ((integrableOn_log_sq X).const_mul (c ^ 2)))
    (hlogi.const_mul (-c))
  refine ⟨L₀, L₁, h0, ?_⟩
  have hsl := tendsto_sqrt_mul_log
  have hs0 : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at h2
  -- The difference `ψ - ψ(0)` is small in comparison with the square root of `x`.
  have hquot : Tendsto (fun x => (ψ x - L₀) / √x) (𝓝[>] 0) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := ψ') (g' := fun x => 1 / (2 * √x)) ?_ ?_ ?_ ?_ hs0
      ?_
    · filter_upwards [Ioc_mem_nhdsGT hX] with x hx using (h₁ x hx).sub_const L₀
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.hasDerivAt_sqrt (ne_of_gt hx)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : 0 < √x := Real.sqrt_pos.mpr hx
      positivity
    · have h2 := h0.sub_const L₀
      rwa [sub_self] at h2
    · have h2 := ((hs0.mul h1).add ((hsl.mul h0).const_mul c)).const_mul 2
      simp only [zero_mul, mul_zero, add_zero] at h2
      refine h2.congr fun x => ?_
      rw [div_div_eq_mul_div, div_one]
      ring
  have hfin := h1.add ((hsl.mul hquot).const_mul c)
  simp only [mul_zero, add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp
  ring

/-- The one-sided limit of `ψ'` exists if and only if `c = 0` or `ψ(0) = 0`. -/
lemma exists_tendsto_deriv_iff {ψ ψ' W : ℝ → ℝ} {c X L₀ : ℝ} (hX : 0 < X)
    (h₁ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x ∈ Ioc 0 X, HasDerivAt ψ' ((c / x + W x) * ψ x) x)
    (hW : ContinuousOn W (Ioc 0 X)) (hWi : IntegrableOn W (Ioc 0 X))
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 L₀)) :
    (∃ L, Tendsto ψ' (𝓝[>] 0) (𝓝 L)) ↔ c = 0 ∨ L₀ = 0 := by
  obtain ⟨L₀', L₁, h0', h1⟩ := exists_tendsto_sub_log hX h₁ h₂ hW hWi
  obtain rfl := tendsto_nhds_unique h0 h0'
  rw [← mul_eq_zero]
  constructor
  · rintro ⟨L, hL⟩
    by_contra hne
    have h2 : Tendsto (fun x => c * L₀ * Real.log x) (𝓝[>] 0) (𝓝 (L - L₁)) :=
      (hL.sub h1).congr fun x => by ring
    have h3 := h2.const_mul (c * L₀)⁻¹
    have h4 : Tendsto Real.log (𝓝[>] 0) (𝓝 ((c * L₀)⁻¹ * (L - L₁))) :=
      h3.congr fun x => inv_mul_cancel_left₀ hne _
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ h4
  · intro h
    refine ⟨L₁, h1.congr fun x => ?_⟩
    rw [h, zero_mul, sub_zero]

/-!

## C. The coefficient of the outer equation

-/

/-- If `F(0) = 0` and `|F''| ≤ M` on `[0, δ]` then `|F(x) - F'(0) x| ≤ M x²` there. -/
private lemma abs_sub_deriv_mul_le {F F' F'' : ℝ → ℝ} {M δ : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ x, HasDerivAt F (F' x) x) (h₂ : ∀ x, HasDerivAt F' (F'' x) x) (h0 : F 0 = 0)
    (hF'' : ∀ x ∈ Icc 0 δ, |F'' x| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 δ) :
    |F x - F' 0 * x| ≤ M * x ^ 2 := by
  have e2 : ∀ x ∈ Icc 0 δ, |F' x - F' 0| ≤ M * x := fun x hx => by
    have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F')
      (f' := F'') (C := M) (s := Icc 0 x)
      (fun y _ => (h₂ y).hasDerivWithinAt) (fun y hy => hF'' y ⟨hy.1, hy.2.trans hx.2⟩)
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa [abs_of_nonneg hx.1] using h
  have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => F y - F' 0 * y) (f' := fun y => F' y - F' 0) (C := M * x)
    (s := Icc 0 x)
    (fun y _ => (((h₁ y).fun_sub ((hasDerivAt_id' y).const_mul (F' 0))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun y hy => (e2 y ⟨hy.1, hy.2.trans hx.2⟩).trans (mul_le_mul_of_nonneg_left hy.2 hM))
    (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  simp only [h0, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] at h
  linarith

/-- Let `F(0) = 0` and `F'(0) ≠ 0` and let `F''` satisfy a Lipschitz condition at `0`. Then
`F'' / F` differs from `c / x` with `c = F''(0) / F'(0)` by a bounded function near `0`. -/
lemma abs_profileRatio_sub_le {F F' F'' : ℝ → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ x, HasDerivAt F (F' x) x) (h₂ : ∀ x, HasDerivAt F' (F'' x) x) (h0 : F 0 = 0)
    (h0' : F' 0 ≠ 0) (hM : ∀ x ∈ Icc 0 δ, |F'' x - F'' 0| ≤ M * x) :
    ∃ X > 0, X ≤ δ ∧ ∃ C, ∀ x ∈ Ioc 0 X, F x ≠ 0 ∧ |F'' x / F x - F'' 0 / F' 0 / x| ≤ C := by
  have hM0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hM δ ⟨hδ.le, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left h hδ
  set M₁ := |F'' 0| + M * δ with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  have e1 : ∀ x ∈ Icc 0 δ, |F'' x| ≤ M₁ := fun x hx => by
    have h1 := abs_sub_abs_le_abs_sub (F'' x) (F'' 0)
    have h2 := mul_le_mul_of_nonneg_left hx.2 hM0
    linarith [hM x hx]
  have e3 : ∀ x ∈ Icc 0 δ, |F x - F' 0 * x| ≤ M₁ * x ^ 2 := fun x hx =>
    abs_sub_deriv_mul_le hM₁0 h₁ h₂ h0 e1 hx
  have hF0 : 0 < |F' 0| := abs_pos.mpr h0'
  set X := min δ (|F' 0| / (2 * (M₁ + 1))) with hXdef
  have hX : 0 < X := lt_min hδ (by positivity)
  refine ⟨X, hX, min_le_left _ _, 2 * (M + |F'' 0 / F' 0| * M₁) / |F' 0|, fun x hx => ?_⟩
  have hxδ : x ∈ Icc 0 δ := ⟨hx.1.le, hx.2.trans (min_le_left _ _)⟩
  have hx1 : M₁ * x ≤ |F' 0| / 2 := by
    have h1 := hx.2.trans (min_le_right δ (|F' 0| / (2 * (M₁ + 1))))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hx.1]
  have hlow : |F' 0| / 2 * x ≤ |F x| := by
    have h1 := abs_sub_abs_le_abs_sub (F' 0 * x) (F x)
    rw [abs_sub_comm (F' 0 * x), abs_mul, abs_of_pos hx.1] at h1
    have h2 := e3 x hxδ
    have h3 := mul_le_mul_of_nonneg_right hx1 hx.1.le
    nlinarith
  have hFx : 0 < |F x| := lt_of_lt_of_le (mul_pos (by positivity) hx.1) hlow
  have hFne : F x ≠ 0 := abs_pos.mp hFx
  refine ⟨hFne, ?_⟩
  set c := F'' 0 / F' 0 with hc
  have hcF : c * F' 0 = F'' 0 := div_mul_cancel₀ _ h0'
  have hnum : F'' x / F x - c / x = (x * (F'' x - F'' 0) - c * (F x - F' 0 * x)) / (x * F x) := by
    have := hx.1.ne'
    rw [← hcF]
    field_simp
    ring
  have hnb : |x * (F'' x - F'' 0) - c * (F x - F' 0 * x)| ≤ (M + |c| * M₁) * x ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hx.1]
    have h1 := mul_le_mul_of_nonneg_left (hM x hxδ) hx.1.le
    have h2 := mul_le_mul_of_nonneg_left (e3 x hxδ) (abs_nonneg c)
    linarith
  rw [hnum, abs_div, abs_mul, abs_of_pos hx.1, div_le_div_iff₀ (mul_pos hx.1 hFx) hF0]
  have h4 : 0 ≤ M + |c| * M₁ := by positivity
  calc |x * (F'' x - F'' 0) - c * (F x - F' 0 * x)| * |F' 0|
      ≤ (M + |c| * M₁) * x ^ 2 * |F' 0| := mul_le_mul_of_nonneg_right hnb hF0.le
    _ = 2 * (M + |c| * M₁) * (x * (|F' 0| / 2 * x)) := by ring
    _ ≤ 2 * (M + |c| * M₁) * (x * |F x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hx.1.le) (by positivity)

/-- The behaviour of the solutions of the outer equation `ψ'' = (k² + F'' / F) ψ` on one side of a
simple resonant surface. The function `ψ` has a limit `ψ(0)`, and `ψ' - c ψ(0) log x` with
`c = F''(0) / F'(0)` has a limit. The limit of `ψ'` exists if and only if `F''(0) = 0` or
`ψ(0) = 0`. -/
lemma outerEquation_limits {F F' F'' ψ ψ' : ℝ → ℝ} {k M δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ x, HasDerivAt F (F' x) x) (h₂ : ∀ x, HasDerivAt F' (F'' x) x) (hF : Continuous F'')
    (h0 : F 0 = 0) (h0' : F' 0 ≠ 0) (hM : ∀ x ∈ Icc 0 δ, |F'' x - F'' 0| ≤ M * x)
    (g₁ : ∀ x ∈ Ioc 0 δ, HasDerivAt ψ (ψ' x) x)
    (g₂ : ∀ x ∈ Ioc 0 δ, HasDerivAt ψ' ((k ^ 2 + F'' x / F x) * ψ x) x) :
    ∃ L₀ L₁, Tendsto ψ (𝓝[>] 0) (𝓝 L₀) ∧
      Tendsto (fun x => ψ' x - F'' 0 / F' 0 * L₀ * Real.log x) (𝓝[>] 0) (𝓝 L₁) ∧
        ((∃ L, Tendsto ψ' (𝓝[>] 0) (𝓝 L)) ↔ F'' 0 = 0 ∨ L₀ = 0) := by
  obtain ⟨X, hX, hXδ, C, hC⟩ := abs_profileRatio_sub_le hδ h₁ h₂ h0 h0' hM
  set W : ℝ → ℝ := fun x => k ^ 2 + (F'' x / F x - F'' 0 / F' 0 / x) with hWdef
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have hWc : ContinuousOn W (Ioc 0 X) := by
    have e1 : ∀ x ∈ Ioc 0 X, F x ≠ 0 := fun x hx => (hC x hx).1
    have e2 : ∀ x ∈ Ioc 0 X, x ≠ 0 := fun x hx => hx.1.ne'
    simp only [hWdef]
    fun_prop (disch := assumption)
  have hWi : IntegrableOn W (Ioc 0 X) := by
    refine (integrableOn_const (C := k ^ 2 + C) (by simp)).mono'
      (hWc.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg k)]
    linarith [(hC x hx).2]
  have g₁' : ∀ x ∈ Ioc 0 X, HasDerivAt ψ (ψ' x) x := fun x hx => g₁ x ⟨hx.1, hx.2.trans hXδ⟩
  have g₂' : ∀ x ∈ Ioc 0 X, HasDerivAt ψ' ((F'' 0 / F' 0 / x + W x) * ψ x) x := fun x hx => by
    refine (g₂ x ⟨hx.1, hx.2.trans hXδ⟩).congr_deriv ?_
    simp only [hWdef]
    ring
  obtain ⟨L₀, L₁, h3, h4⟩ := exists_tendsto_sub_log hX g₁' g₂' hWc hWi
  refine ⟨L₀, L₁, h3, h4, ?_⟩
  rw [exists_tendsto_deriv_iff hX g₁' g₂' hWc hWi h3, div_eq_zero_iff, or_iff_left h0']

/-!

## D. The symmetric difference

-/

/-- Let `ψ` satisfy the outer equation on both sides of a simple resonant surface and let its
one-sided limits be equal. Then the difference `ψ'(x) - ψ'(-x)` has a limit, whether or not the
one-sided limits of `ψ'` exist. -/
lemma exists_tendsto_symmetric_difference {F F' F'' ψ ψ' : ℝ → ℝ} {k M δ L₀ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ x, HasDerivAt F (F' x) x) (h₂ : ∀ x, HasDerivAt F' (F'' x) x) (hF : Continuous F'')
    (h0 : F 0 = 0) (h0' : F' 0 ≠ 0) (hM : ∀ x ∈ Icc (-δ) δ, |F'' x - F'' 0| ≤ M * |x|)
    (g₁ : ∀ x ∈ Icc (-δ) δ, x ≠ 0 → HasDerivAt ψ (ψ' x) x)
    (g₂ : ∀ x ∈ Icc (-δ) δ, x ≠ 0 → HasDerivAt ψ' ((k ^ 2 + F'' x / F x) * ψ x) x)
    (hr : Tendsto ψ (𝓝[>] 0) (𝓝 L₀)) (hl : Tendsto (fun x => ψ (-x)) (𝓝[>] 0) (𝓝 L₀)) :
    ∃ D, Tendsto (fun x => ψ' x - ψ' (-x)) (𝓝[>] 0) (𝓝 D) := by
  obtain ⟨A₀, A₁, a0, a1, -⟩ := outerEquation_limits (k := k) hδ h₁ h₂ hF h0 h0'
    (fun x hx => by simpa [abs_of_nonneg hx.1] using hM x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => g₁ x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')
    (fun x hx => g₂ x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')
  have hneg {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' (-x)) :
      HasDerivAt (fun x => f (-x)) (-f') x := by
    exact (h.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  obtain ⟨B₀, B₁, b0, b1, -⟩ := outerEquation_limits (F := fun x => F (-x))
    (F' := fun x => -F' (-x)) (F'' := fun x => F'' (-x)) (ψ := fun x => ψ (-x))
    (ψ' := fun x => -ψ' (-x)) (k := k) (M := M) hδ (fun x => hneg (h₁ (-x)))
    (fun x => (hneg (h₂ (-x))).fun_neg.congr_deriv (neg_neg _)) (hF.comp continuous_neg)
    (by simpa using h0) (by simpa using h0')
    (fun x hx => by
      have h := hM (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [abs_neg, abs_of_nonneg hx.1] at h
      simpa using h)
    (fun x hx => hneg (g₁ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_ne_zero.mpr hx.1.ne')))
    (fun x hx => (hneg (g₂ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_ne_zero.mpr hx.1.ne'))).fun_neg.congr_deriv (neg_neg _))
  obtain rfl := tendsto_nhds_unique hr a0
  obtain rfl := tendsto_nhds_unique hl b0
  refine ⟨A₁ + B₁, (a1.add b1).congr fun x => ?_⟩
  simp only [neg_zero, div_neg]
  ring

end Plasma
