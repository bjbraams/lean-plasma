/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.SkewResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!

# Fast linear relaxation to a slowly varying response

The distance of a solution with a small parameter from the static response.

## i. Overview

Let `W` be symmetric and nonnegative, let `A` satisfy `⟪y, A y⟫ ≥ λ ⟪y, W y⟫` with `λ > 0`, and let
`M` be skew. A solution of `ε W a' = b(t) - (A + M) a` is compared with the static response
`x(t)`, which satisfies `(A + M) x = b(t)`. The quadratic form `⟪y, W y⟫` of the
difference `y = a - x` decays at the rate `λ / ε` up to a remainder of order `ε²` that is due to the
variation of `x`. Its square root is therefore at most the sum of a term that decays at the rate
`λ / (2 ε)` and a remainder of order `ε`. If `W` is singular, then there is no estimate for the
components of `y` in its kernel.

## ii. Key results

- `inner_sub_response_le` : The estimate of the difference.
- `exists_pos_mul_inner_le` : The constant `λ` exists in finite dimension.

## iii. Table of contents

- A. Relaxation to the response

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace

/-!

## A. Relaxation to the response

-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A M W : E →ₗ[ℝ] E}

/-- A function with `F' ≤ c (d - F)` approaches the interval below `d ≥ 0` at the exponential
rate `c`. -/
private lemma le_mul_exp_add_of_hasDerivAt_le {F F' : ℝ → ℝ} {c d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F' t) t) (hF' : ∀ t, 0 ≤ t → F' t ≤ -c * F t + c * d)
    {t : ℝ} (ht : 0 ≤ t) : F t ≤ F 0 * Real.exp (-(c * t)) + d := by
  have hG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => (F t - d) * Real.exp (c * t))
      (F' t * Real.exp (c * t) + (F t - d) * (Real.exp (c * t) * c)) t := by
    have h1 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    exact ((hF t ht).sub_const d).mul h1
  have hanti : AntitoneOn (fun t => (F t - d) * Real.exp (c * t)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hG t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt ht
      rw [(hG t ht').deriv]
      have h1 := hF' t ht'
      have h2 := Real.exp_pos (c * t)
      nlinarith
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have h1 : F t - d ≤ (F 0 - d) * Real.exp (-(c * t)) := by
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c * t))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have h3 : 0 ≤ d * Real.exp (-(c * t)) := by positivity
  linarith

/-- The rate of change of the quadratic form of `W` for the difference `y` between the solution and
the static response. Here `v` is the derivative of the solution, which satisfies the equation
`ε W v = -(A + M) y` with a skew operator `M`, and `v'` is the derivative of the response. -/
private lemma two_mul_inner_sub_le {ε l K : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hWs : W.IsSymmetric) (hW : ∀ y, 0 ≤ ⟪y, W y⟫_ℝ) {y v v' : E}
    (hA : l * ⟪y, W y⟫_ℝ ≤ ⟪y, A y⟫_ℝ) (hv : ε * ⟪y, W v⟫_ℝ = -⟪y, A y⟫_ℝ)
    (hK : ⟪v', W v'⟫_ℝ ≤ K ^ 2) :
    2 * ⟪y, W (v - v')⟫_ℝ ≤ -(l / ε) * ⟪y, W y⟫_ℝ + l / ε * (ε * K / l) ^ 2 := by
  set c := l / ε with hc
  have hc0 : 0 < c := div_pos hl hε
  have h3 := hW (c • y + v')
  have h4 : ⟪v', W y⟫_ℝ = ⟪y, W v'⟫_ℝ := by rw [← hWs, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h4] at h3
  have h6 : ⟪y, W v⟫_ℝ ≤ -c * ⟪y, W y⟫_ℝ := by
    have h1 : ⟪y, W v⟫_ℝ = -⟪y, A y⟫_ℝ / ε := by rw [← hv, mul_div_cancel_left₀ _ hε.ne']
    have h2 : -(l / ε) * ⟪y, W y⟫_ℝ * ε = -(l * ⟪y, W y⟫_ℝ) := by field_simp
    rw [h1, hc, div_le_iff₀ hε, h2]
    linarith
  have h7 : c * (c * (ε * K / l) ^ 2) = K ^ 2 := by
    rw [hc]
    field_simp
  rw [map_sub, inner_sub_right]
  refine le_of_mul_le_mul_left ?_ hc0
  nlinarith [mul_le_mul_of_nonneg_left h6 hc0.le]

/-- For the difference between a solution of `ε W a' = b - (A + M) a` and the static response, the
quadratic form of `W` decays at the rate `l / ε`, up to a remainder of second order in `ε`. -/
lemma inner_sub_response_le [FiniteDimensional ℝ E] {ε l K : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hWs : W.IsSymmetric) (hW : ∀ y, 0 ≤ ⟪y, W y⟫_ℝ)
    (hA : ∀ y, l * ⟪y, W y⟫_ℝ ≤ ⟪y, A y⟫_ℝ) (hM : ∀ x y, ⟪M x, y⟫_ℝ = -⟪x, M y⟫_ℝ)
    {a a' x x' b : ℝ → E} (ha : ∀ t, 0 ≤ t → HasDerivAt a (a' t) t)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t)
    (hode : ∀ t, 0 ≤ t → ε • W (a' t) = b t - (A + M) (a t))
    (hstat : ∀ t, 0 ≤ t → (A + M) (x t) = b t) (hK : ∀ t, 0 ≤ t → ⟪x' t, W (x' t)⟫_ℝ ≤ K ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪a t - x t, W (a t - x t)⟫_ℝ ≤
      ⟪a 0 - x 0, W (a 0 - x 0)⟫_ℝ * Real.exp (-(l / ε * t)) + (ε * K / l) ^ 2 := by
  set y : ℝ → E := fun t => a t - x t with hy
  have hyd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (a' t - x' t) t := (ha t ht).fun_sub (hx t ht)
  have hFd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => ⟪y t, W (y t)⟫_ℝ)
      (2 * ⟪y t, W (a' t - x' t)⟫_ℝ) t := by
    have h1 : HasDerivAt (fun t => W (y t)) (W (a' t - x' t)) t :=
      (LinearMap.toContinuousLinearMap W).hasFDerivAt.comp_hasDerivAt t (hyd t ht)
    refine ((hyd t ht).inner ℝ h1).congr_deriv ?_
    have h2 : ⟪a' t - x' t, W (y t)⟫_ℝ = ⟪y t, W (a' t - x' t)⟫_ℝ := by
      rw [← hWs, real_inner_comm]
    rw [h2, two_mul]
  refine le_mul_exp_add_of_hasDerivAt_le (sq_nonneg _) hFd (fun t ht =>
    two_mul_inner_sub_le hε hl hWs hW (hA (y t)) ?_ (hK t ht)) ht
  rw [← real_inner_smul_right, hode t ht, ← hstat t ht, ← map_sub, ← neg_sub, map_neg,
    inner_neg_right, LinearMap.add_apply, inner_add_right, inner_self_eq_zero_of_skew hM,
    add_zero]

/-- In finite dimension a positive definite form bounds a positive multiple of any other form. -/
lemma exists_pos_mul_inner_le [FiniteDimensional ℝ E] (hA : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (W : E →ₗ[ℝ] E) : ∃ l, 0 < l ∧ ∀ y, l * ⟪y, W y⟫_ℝ ≤ ⟪y, A y⟫_ℝ := by
  have hAc : Continuous fun y => ⟪y, A y⟫_ℝ :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional A)
  obtain ⟨m, hm, hmA⟩ : ∃ m, 0 < m ∧ ∀ y, m * ‖y‖ ^ 2 ≤ ⟪y, A y⟫_ℝ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact ⟨1, one_pos, fun y => by simp [Subsingleton.elim y 0]⟩
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hAc.continuousOn
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    refine ⟨_, hA z hz0, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy' := norm_ne_zero_iff.mpr hy
    have h1 := isMinOn_iff.mp hmin (‖y‖⁻¹ • y) (by simp [norm_smul, hy'])
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)
    refine h2.trans_eq ?_
    field_simp
  set C := ‖LinearMap.toContinuousLinearMap W‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  refine ⟨m / (C + 1), by positivity, fun y => le_trans ?_ (hmA y)⟩
  have h1 : ⟪y, W y⟫_ℝ ≤ C * ‖y‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have := (LinearMap.toContinuousLinearMap W).le_opNorm y
    rw [LinearMap.coe_toContinuousLinearMap'] at this
    nlinarith [norm_nonneg y]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖y‖]
