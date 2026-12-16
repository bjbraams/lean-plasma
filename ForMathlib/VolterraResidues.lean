/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import ForMathlib.HalfLineFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ForMathlib.VolterraDecay
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convolution
/-!

# The long-time behaviour of solutions of a Volterra equation

## i. Overview

Let `y t = S t + ∫_0^t K (t - s) y s ds` for `t ≥ 0`, where `K` and `S` decay exponentially. With
the Fourier integral `F ω = ∫_0^∞ exp (i ω t) f t dt` on the half-line, written `K̂` and `Ŝ` for the
functions `K` and `S`, the solution satisfies `(1 - K̂) ŷ = Ŝ`. The behaviour of `y t` for large `t`
follows from the zeros of `1 - K̂` with the largest imaginary part. If there is no zero with `Im ω ≥
-γ`, then `y t` is bounded by a constant times `exp (-γ t)`. If there are finitely many zeros `z`,
all of them simple, then `y t` is the sum of the terms `i Ŝ z / K̂' z exp (-i z t)` with a remainder
that is bounded by a constant times `exp (-γ t)`.

The proof applies the inversion formula to `y - S`, which has the transform `K̂ Ŝ / (1 - K̂)`. It is
assumed that `K̂ ω` is bounded by a constant times `(Re ω)⁻²` in the half-plane `Im ω ≥ -γ`. This is
the case for a smooth kernel with `K 0 = 0`.

## ii. Key results

- `exists_norm_le_of_volterra_of_ne_one` : Exponential decay in the absence of zeros.
- `exists_norm_sub_sum_le_of_volterra` : The expansion with the residues at the zeros.

## iii. Table of contents

- A. Preliminaries
- B. The Fourier integral of a solution
- C. Decay in the absence of zeros
- D. The residues at the zeros

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter Topology Set

/-!

## A. Preliminaries

-/

variable {K : ℝ → ℂ} {B c γ ρ C : ℝ}

/-!

## B. The Fourier integral of a solution

-/

/-- The Fourier integral on the half-line of a convolution. -/
private lemma halfLineFourier_conv {y : ℝ → ℂ} {M Λ : ℝ} {ω : ℂ} (hy : ContinuousOn y (Ici 0))
    (hyb : ∀ t, 0 ≤ t → ‖y t‖ ≤ M * Real.exp (Λ * t)) (hKc : ContinuousOn K (Ici 0))
    (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B * Real.exp (-(c * t))) (hω : Λ < ω.im) (hω' : -c < ω.im) :
    halfLineFourier (fun t => ∫ s in (0 : ℝ)..t, K (t - s) * y s) ω =
      halfLineFourier K ω * halfLineFourier y ω := by
  have h1 := integrableOn_halfLineFourier (c := -Λ) (ω := ω) hy (by simpa using hyb) (by simpa)
  have h2 := integrableOn_halfLineFourier (ω := ω) hKc hK hω'
  have h3 := integral_posConvolution h1 h2 (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at h3
  rw [mul_comm (halfLineFourier K ω), halfLineFourier, halfLineFourier, halfLineFourier, ← h3]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h4 : exp (I * ω * t) = exp (I * ω * s) * exp (I * ω * (t - s : ℝ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h4]
  ring

/-- The difference of a solution and the inhomogeneous term, with a bound for its growth and its
Fourier integral. -/
private lemma solution_sub {y S : ℝ → ℂ} {A γ₀ : ℝ} (hc : 0 < c) (hγ₀ : 0 < γ₀)
    (hKc : ContinuousOn K (Ici 0)) (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B * Real.exp (-(c * t)))
    (hy : ContinuousOn y (Ici 0)) (hSc : ContinuousOn S (Ici 0))
    (hS : ∀ t, 0 ≤ t → ‖S t‖ ≤ A * Real.exp (-(γ₀ * t)))
    (h : ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s) :
    (∀ t, 0 ≤ t → ‖y t - S t‖ ≤ 3 * A * Real.exp ((2 * B + 1) * t)) ∧
      ∀ ω : ℂ, 2 * B + 1 < ω.im → halfLineFourier K ω ≠ 1 ∧
        halfLineFourier (fun t => y t - S t) ω =
          halfLineFourier K ω * halfLineFourier S ω / (1 - halfLineFourier K ω) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hK 0 le_rfl)
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hS 0 le_rfl)
  have hle {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : Real.exp (-(a * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hyb (t : ℝ) (ht : 0 ≤ t) : ‖y t‖ ≤ 2 * A * Real.exp ((2 * B + 1) * t) :=
    norm_le_exp_of_volterra hy hKc
      (fun t ht => (hS t ht).trans (mul_le_of_le_one_right hA (hle hγ₀ ht)))
      (fun t ht => (hK t ht).trans (mul_le_of_le_one_right hB (hle hc ht))) h ht
  refine ⟨fun t ht => ?_, fun ω hω => ?_⟩
  · have h1 : ‖S t‖ ≤ A * Real.exp ((2 * B + 1) * t) := (hS t ht).trans (by
      gcongr
      nlinarith [mul_nonneg hB ht, mul_pos hγ₀ (show (0 : ℝ) < 1 by norm_num),
        mul_nonneg hγ₀.le ht])
    calc _ ≤ ‖y t‖ + ‖S t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hyb t ht) h1
      _ = _ := by ring
  · have hne : halfLineFourier K ω ≠ 1 := fun h1 => by
      have h2 := norm_halfLineFourier_le hK (ω := ω) (by linarith)
      rw [h1, norm_one, le_div_iff₀ (by linarith)] at h2
      linarith
    refine ⟨hne, ?_⟩
    have hyi := integrableOn_halfLineFourier (c := -(2 * B + 1)) (ω := ω) hy
      (fun t ht => by simpa only [neg_mul, neg_neg] using hyb t ht)
      (by simpa only [neg_neg] using hω)
    have hSi := integrableOn_halfLineFourier (ω := ω) hSc hS (by linarith)
    have h1 : halfLineFourier (fun t => y t - S t) ω =
        halfLineFourier y ω - halfLineFourier S ω := by
      rw [halfLineFourier, halfLineFourier, halfLineFourier, ← integral_sub hyi hSi]
      simp only [mul_sub]
    have h2 : halfLineFourier (fun t => y t - S t) ω =
        halfLineFourier K ω * halfLineFourier y ω := by
      rw [← halfLineFourier_conv hy hyb hKc hK hω (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only
      rw [h t (le_of_lt ht)]
      ring
    have hne' : 1 - halfLineFourier K ω ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [eq_div_iff hne']
    linear_combination h2 - halfLineFourier K ω * h1

/-- The bound of the quotient `K̂ / (1 - K̂)` far from the imaginary axis. -/
private lemma norm_div_one_sub_le {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r ≤ 1 / 2) :
    ‖w / (1 - w)‖ ≤ 2 * r := by
  have h1 : 1 / 2 ≤ ‖1 - w‖ := by
    have h2 := norm_sub_norm_le 1 w
    rw [norm_one] at h2
    linarith
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg w]

/-- For large `x` the bound `C / x²` is at most one half. -/
private lemma div_sq_le_half {x : ℝ} (C : ℝ) (h : |C| * 2 + 1 ≤ |x|) : C / x ^ 2 ≤ 1 / 2 := by
  have h0 := abs_nonneg C
  have h1 : 0 < x ^ 2 := by rw [← sq_abs]; exact pow_pos (by linarith) 2
  rw [div_le_iff₀ h1, ← sq_abs]
  nlinarith [le_abs_self C]

/-!

## C. Decay in the absence of zeros

-/

/-- Let the kernel `K` be bounded by a multiple of `exp (-c t)`, and let `0 ≤ γ < c`. Let the
Fourier integral of `K` be different from one for `Im ω ≥ -γ`, and let it be bounded there by `C /
(Re ω)²` for large `|Re ω|`. If the inhomogeneous term is bounded by `A exp (-γ₀ t)` with `γ₀ > γ`,
then every continuous solution of the Volterra equation is bounded by a constant times `A exp (-γ
t)`. The constant depends only on `K`, `γ` and `γ₀`. -/
lemma exists_norm_le_of_volterra_of_ne_one (hKc : ContinuousOn K (Ici 0))
    (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B * Real.exp (-(c * t))) (hγ : 0 ≤ γ) (hγc : γ < c)
    (hK2 : ∀ ω : ℂ, -γ ≤ ω.im → ρ ≤ |ω.re| → ‖halfLineFourier K ω‖ ≤ C / ω.re ^ 2)
    (hne : ∀ ω : ℂ, -γ ≤ ω.im → halfLineFourier K ω ≠ 1) {γ₀ : ℝ} (hγ₀ : γ < γ₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (y S : ℝ → ℂ) (A : ℝ), ContinuousOn y (Ici 0) → ContinuousOn S (Ici 0) →
      (∀ t, 0 ≤ t → ‖S t‖ ≤ A * Real.exp (-(γ₀ * t))) →
      (∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s) →
      ∀ t, 0 ≤ t → ‖y t‖ ≤ C' * A * Real.exp (-(γ * t)) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hK 0 le_rfl)
  have hKd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ (halfLineFourier K) ω :=
    (hasDerivAt_halfLineFourier hKc hK (by linarith)).differentiableAt
  set η : ℝ := 2 * B + 2 with hη
  set H : ℂ → ℂ := fun ω => halfLineFourier K ω / (1 - halfLineFourier K ω) with hH
  have hHd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ H ω :=
    (hKd ω hω).div ((hKd ω hω).const_sub 1) (sub_ne_zero.mpr (hne ω hω).symm)
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_div_one_add_sq (G := H) (a := -γ) (b := η)
    (ρ := max ρ (|C| * 2 + 1)) (C := 2 * C)
    (fun ω hω => (hHd ω hω.1).continuousAt.continuousWithinAt) fun ω h1 _ h3 => by
      have h4 := norm_div_one_sub_le (hK2 ω h1 ((le_max_left _ _).trans h3))
        (div_sq_le_half C ((le_max_right _ _).trans h3))
      rwa [← mul_div_assoc] at h4
  refine ⟨1 + M / (γ₀ - γ) / 2, by have := sub_pos.mpr hγ₀; positivity,
    fun y S A hy hSc hS h t ht => ?_⟩
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hS 0 le_rfl)
  obtain ⟨h1, h2⟩ := solution_sub (by linarith) (by linarith) hKc hK hy hSc hS h
  have hSd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ (halfLineFourier S) ω :=
    (hasDerivAt_halfLineFourier hSc hS (by linarith)).differentiableAt
  have hGd (ω : ℂ) (hω : -γ ≤ ω.im) :
      DifferentiableAt ℂ (fun ω => H ω * halfLineFourier S ω) ω := (hHd ω hω).mul (hSd ω hω)
  have key := norm_le_of_continuation (f := fun t => y t - S t) (γ := γ) (η := η)
    (B := M * (A / (γ₀ - γ))) (G := fun ω => H ω * halfLineFourier S ω) (hy.sub hSc)
    (by simp [h 0 le_rfl]) (by linarith) (by linarith) h1
    (fun ω hω => (hGd ω hω.1).continuousAt.continuousWithinAt)
    (fun ω hω => (hGd ω (le_of_lt hω.1)).differentiableWithinAt) (fun ω h3 h4 => by
      rw [norm_mul, mul_div_right_comm]
      refine mul_le_mul (hM ω h3 h4) ((norm_halfLineFourier_le hS (by linarith)).trans ?_)
        (norm_nonneg _) (by positivity)
      have := sub_pos.mpr hγ₀
      gcongr
      linarith) (fun x => by
      rw [(h2 _ (by simp [hη])).2, hH]
      ring) ht
  have h5 : ‖S t‖ ≤ A * Real.exp (-(γ * t)) := (hS t ht).trans (by gcongr)
  calc ‖y t‖ = ‖S t + (y t - S t)‖ := by rw [add_sub_cancel]
    _ ≤ ‖S t‖ + ‖y t - S t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h5 key
    _ = _ := by ring

/-!

## D. The residues at the zeros

-/

/-- The quotient `N / (1 - w)` minus its principal part at a simple zero `z` of `1 - w` has a
removable singularity at `z`. -/
private lemma tendsto_mul_principal {w N : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℂ w z)
    (hw1 : w z = 1) (hw' : deriv w z ≠ 0) (hN : ContinuousAt N z) :
    Tendsto (fun ω => (ω - z) * (N ω / (1 - w ω))) (𝓝[≠] z) (𝓝 (-(N z / deriv w z))) := by
  have h1 : Tendsto (slope w z) (𝓝[≠] z) (𝓝 (deriv w z)) := hw.hasDerivAt.tendsto_slope
  have h2 := ((hN.tendsto.mono_left nhdsWithin_le_nhds).div h1 hw').neg
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_ne hw'] with ω hω hs
  have h3 : ω - z ≠ 0 := sub_ne_zero.mpr hω
  simp only [Pi.div_apply]
  rw [slope_def_field, hw1] at hs ⊢
  have h4 : w ω - 1 ≠ 0 := fun h => hs (by rw [h, zero_div])
  have h5 : 1 - w ω ≠ 0 := fun h => h4 (by linear_combination -h)
  field_simp
  ring

/-- The expansion of the solution of a Volterra equation for large `t`. Let the kernel `K` be
bounded by a multiple of `exp (-c t)`, and let `0 ≤ γ < c`. Let the Fourier integral `K̂` of `K` be
bounded for `Im ω ≥ -γ` by `C / (Re ω)²` for large `|Re ω|`. Let `Z` be the finite set of the
solutions of `K̂ z = 1` with `Im z ≥ -γ`. Let none of them have `Im z = -γ`, and let `K̂' z ≠ 0` for
all of them. If the inhomogeneous term `S` is bounded by `A exp (-γ₀ t)` with `γ₀ > γ`, then the
difference of `y t` and the sum of the terms `i Ŝ z / K̂' z exp (-i z t)` is bounded by a constant
times `exp (-γ t)`. -/
lemma exists_norm_sub_sum_le_of_volterra (hKc : ContinuousOn K (Ici 0))
    (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ B * Real.exp (-(c * t))) (hγ : 0 ≤ γ) (hγc : γ < c)
    (hK2 : ∀ ω : ℂ, -γ ≤ ω.im → ρ ≤ |ω.re| → ‖halfLineFourier K ω‖ ≤ C / ω.re ^ 2) (Z : Finset ℂ)
    (hZ : ∀ ω : ℂ, -γ ≤ ω.im → (halfLineFourier K ω = 1 ↔ ω ∈ Z)) (hZγ : ∀ z ∈ Z, -γ < z.im)
    (hZ' : ∀ z ∈ Z, deriv (halfLineFourier K) z ≠ 0) {y S : ℝ → ℂ} {A γ₀ : ℝ} (hγ₀ : γ < γ₀)
    (hy : ContinuousOn y (Ici 0)) (hSc : ContinuousOn S (Ici 0))
    (hS : ∀ t, 0 ≤ t → ‖S t‖ ≤ A * Real.exp (-(γ₀ * t)))
    (h : ∀ t, 0 ≤ t → y t = S t + ∫ s in (0 : ℝ)..t, K (t - s) * y s) :
    ∃ C' : ℝ, ∀ t, 0 ≤ t →
      ‖y t - ∑ z ∈ Z, I * halfLineFourier S z / deriv (halfLineFourier K) z *
        exp (-(I * z * t))‖ ≤ C' * Real.exp (-(γ * t)) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hK 0 le_rfl)
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hS 0 le_rfl)
  have hKd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ (halfLineFourier K) ω :=
    (hasDerivAt_halfLineFourier hKc hK (by linarith)).differentiableAt
  have hSd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ (halfLineFourier S) ω :=
    (hasDerivAt_halfLineFourier hSc hS (by linarith)).differentiableAt
  obtain ⟨h1, h2⟩ := solution_sub (by linarith) (by linarith) hKc hK hy hSc hS h
  have hZim (z : ℂ) (hz : z ∈ Z) : z.im ≤ 2 * B + 1 := by
    by_contra hlt
    exact (h2 z (not_le.mp hlt)).1 ((hZ z (hZγ z hz).le).mpr hz)
  obtain ⟨a, ha⟩ : ∃ a : ℂ → ℂ, a = fun z => I * halfLineFourier S z /
    deriv (halfLineFourier K) z := ⟨_, rfl⟩
  -- The exponential function that is subtracted to make the difference vanish at time zero.
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = ((-(γ + 1) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hpi : p.im = -(γ + 1) := by simp [hp]
  have hpr : p.re = 0 := by simp [hp]
  have hnorm (z : ℂ) (t : ℝ) : ‖exp (-(I * z * t))‖ = Real.exp (z.im * t) := by
    rw [norm_exp, neg_re, re_mul_ofReal, I_mul_re, neg_mul, neg_neg]
  set η : ℝ := 2 * B + 2 with hη
  set g : ℝ → ℂ := fun t => (y t - S t) -
    ∑ z ∈ Z, a z * (exp (-(I * z * t)) - exp (-(I * p * t))) with hg
  set Q : ℂ → ℂ := fun ω => halfLineFourier K ω * halfLineFourier S ω /
    (1 - halfLineFourier K ω) - ∑ z ∈ Z, a z * (I / (ω - z) - I / (ω - p)) with hQ
  have hgc : ContinuousOn g (Ici 0) :=
    (hy.sub hSc).sub (Continuous.continuousOn (by fun_prop))
  have hgb (t : ℝ) (ht : 0 ≤ t) :
      ‖g t‖ ≤ (3 * A + ∑ z ∈ Z, ‖a z‖ * 2) * Real.exp ((2 * B + 1) * t) := by
    rw [add_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h1 t ht) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z hz => ?_)))
    rw [norm_mul, mul_assoc ‖a z‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [hnorm, hnorm, two_mul]
    gcongr
    · exact hZim z hz
    · rw [hpi]; linarith
  have hgF (ω : ℂ) (hω : 2 * B + 1 < ω.im) : halfLineFourier g ω = Q ω := by
    have hfi := integrableOn_halfLineFourier (f := fun t => y t - S t) (c := -(2 * B + 1))
      (A := 3 * A) (ω := ω) (hy.sub hSc)
      (fun t ht => by simpa only [neg_mul, neg_neg] using h1 t ht)
      (by simpa only [neg_neg] using hω)
    have hei (z : ℂ) (hz : z.im ≤ 2 * B + 1) :
        IntegrableOn (fun t : ℝ => exp (I * ω * t) * exp (-(I * z * t))) (Ioi 0) :=
      integrableOn_halfLineFourier (f := fun t : ℝ => exp (-(I * z * t))) (c := -z.im) (A := 1)
        (Continuous.continuousOn (by fun_prop)) (fun t _ => (hnorm z t).trans_le (by simp))
        (by linarith)
    have hp1 : p.im ≤ 2 * B + 1 := by rw [hpi]; linarith
    have hti (z : ℂ) (hz : z ∈ Z) : IntegrableOn (fun t : ℝ => a z *
        (exp (I * ω * t) * exp (-(I * z * t)) - exp (I * ω * t) * exp (-(I * p * t)))) (Ioi 0) :=
      ((hei z (hZim z hz)).sub (hei p hp1)).const_mul (a z)
    have h3 (t : ℝ) : exp (I * ω * t) * g t = exp (I * ω * t) * (y t - S t) -
        ∑ z ∈ Z, a z *
          (exp (I * ω * t) * exp (-(I * z * t)) - exp (I * ω * t) * exp (-(I * p * t))) := by
      simp only [hg]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [halfLineFourier]
    simp only [h3]
    rw [integral_sub hfi (integrable_finsetSum _ hti), integral_finsetSum _ hti, hQ]
    simp only
    rw [← (h2 ω hω).2, halfLineFourier]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have h4 := hZim z hz
    rw [integral_const_mul, integral_sub (hei z h4) (hei p hp1)]
    have h5 := halfLineFourier_exp (z := z) (ω := ω) (by linarith)
    have h6 := halfLineFourier_exp (z := p) (ω := ω) (by linarith)
    rw [halfLineFourier] at h5 h6
    rw [h5, h6]
  -- The continuation of the Fourier integral, with the removable singularities removed.
  classical
  set G : ℂ → ℂ := fun ω => if ω ∈ Z then limUnder (𝓝[≠] ω) Q else Q ω with hG
  have hne_p (ω : ℂ) (hω : -γ ≤ ω.im) : ω - p ≠ 0 := fun h3 => by
    have h4 := congrArg im h3
    rw [sub_im, hpi, zero_im] at h4
    linarith
  have hQd (ω : ℂ) (hω : -γ ≤ ω.im) (hωZ : ω ∉ Z) : DifferentiableAt ℂ Q ω := by
    have h3 : 1 - halfLineFourier K ω ≠ 0 :=
      sub_ne_zero.mpr fun h4 => hωZ ((hZ ω hω).mp h4.symm)
    refine (((hKd ω hω).mul (hSd ω hω)).div ((hKd ω hω).const_sub 1) h3).sub
      (DifferentiableAt.fun_sum fun z hz => ?_)
    have h4 : ω - z ≠ 0 := sub_ne_zero.mpr fun h5 => hωZ (h5 ▸ hz)
    exact (((differentiableAt_const I).div (differentiableAt_id.sub_const z) h4).sub
      ((differentiableAt_const I).div (differentiableAt_id.sub_const p) (hne_p ω hω))).const_mul _
  have hGd (ω : ℂ) (hω : -γ ≤ ω.im) : DifferentiableAt ℂ G ω := by
    by_cases hωZ : ω ∈ Z
    · -- Near a zero `ω` the function is the extension of `Q`.
      have hZo : {w : ℂ | -γ < w.im} ∩ ((Z.erase ω : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 ω :=
        inter_mem ((isOpen_lt continuous_const continuous_im).mem_nhds (hZγ ω hωZ))
          ((Z.erase ω).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
      have hnot (w : ℂ) (hw : w ∈ {w : ℂ | -γ < w.im} ∩ ((Z.erase ω : Finset ℂ) : Set ℂ)ᶜ)
          (hwω : w ≠ ω) : w ∉ Z := fun h3 =>
        hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwω, h3⟩))
      have hlim : Tendsto (fun w => (w - ω) * Q w) (𝓝[≠] ω) (𝓝 0) := by
        have h3 := tendsto_mul_principal (w := halfLineFourier K)
          (N := fun w => halfLineFourier K w * halfLineFourier S w) (hKd ω hω)
          ((hZ ω hω).mpr hωZ) (hZ' ω hωZ) ((hKd ω hω).mul (hSd ω hω)).continuousAt
        have hid : Tendsto (fun w : ℂ => w - ω) (𝓝[≠] ω) (𝓝 0) := by
          have h4 : Tendsto (fun w : ℂ => w - ω) (𝓝 ω) (𝓝 (ω - ω)) :=
            (continuous_id.sub continuous_const).tendsto ω
          rw [sub_self] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        have h4 (z : ℂ) (hz : z ∈ Z) : Tendsto
            (fun w => (w - ω) * (a z * (I / (w - z) - I / (w - p)))) (𝓝[≠] ω)
            (𝓝 (if z = ω then a ω * I else 0)) := by
          have h5 : Tendsto (fun w : ℂ => I / (w - p)) (𝓝[≠] ω) (𝓝 (I / (ω - p))) :=
            ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
              (hne_p ω hω)).tendsto).mono_left nhdsWithin_le_nhds
          split_ifs with hzω
          · subst hzω
            have h6 := ((hid.mul h5).const_sub I).const_mul (a z)
            rw [zero_mul, sub_zero] at h6
            refine h6.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            have h7 : w - z ≠ 0 := sub_ne_zero.mpr hw
            have h8 : (w - z) * (I / (w - z)) = I := mul_div_cancel₀ I h7
            linear_combination -(a z) * h8
          · have h6 : Tendsto (fun w : ℂ => I / (w - z)) (𝓝[≠] ω) (𝓝 (I / (ω - z))) :=
              ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
                (sub_ne_zero.mpr (Ne.symm hzω))).tendsto).mono_left nhdsWithin_le_nhds
            have h7 := hid.mul ((h6.sub h5).const_mul (a z))
            rwa [zero_mul] at h7
        have h5 := h3.sub (tendsto_finsetSum Z h4)
        rw [Finset.sum_ite_eq' Z ω, ite_eq_left hωZ, (hZ ω hω).mpr hωZ] at h5
        have h6 : -(1 * halfLineFourier S ω / deriv (halfLineFourier K) ω) - a ω * I = 0 := by
          rw [ha]
          have h7 := hZ' ω hωZ
          field_simp
          linear_combination -(halfLineFourier S ω) * I_sq
        rw [h6] at h5
        refine h5.congr fun w => ?_
        rw [hQ, ← Finset.mul_sum]
        simp only
        ring
      have hext := differentiableOn_update_limUnder_of_isLittleO (f := Q) (c := ω) hZo
        (fun w hw => (hQd w (le_of_lt hw.1.1) (hnot w hw.1 hw.2)).differentiableWithinAt) (by
          have h3 : Tendsto (fun w => (w - ω) * (Q w - Q ω)) (𝓝[≠] ω) (𝓝 0) := by
            have hid : Tendsto (fun w : ℂ => (w - ω) * Q ω) (𝓝[≠] ω) (𝓝 0) := by
              have h4 : Tendsto (fun w : ℂ => (w - ω) * Q ω) (𝓝 ω) (𝓝 ((ω - ω) * Q ω)) :=
                ((continuous_id.sub continuous_const).mul continuous_const).tendsto ω
              rw [sub_self, zero_mul] at h4
              exact h4.mono_left nhdsWithin_le_nhds
            have h5 := hlim.sub hid
            rw [sub_zero] at h5
            exact h5.congr fun w => by ring
          refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (h3.congr fun w => ?_)
          · filter_upwards [self_mem_nhdsWithin] with w hw h4
            exact absurd (inv_eq_zero.mp h4) (sub_ne_zero.mpr hw)
          · rw [div_inv_eq_mul, mul_comm])
      refine (hext.differentiableAt hZo).congr_of_eventuallyEq ?_
      filter_upwards [hZo] with w hw
      by_cases hwω : w = ω
      · subst hwω
        simp [hG, hωZ]
      · simp [hG, hnot w hw hwω, hwω]
    · refine (hQd ω hω hωZ).congr_of_eventuallyEq ?_
      filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (show ω ∈ ((Z : Set ℂ))ᶜ from hωZ)] with w hw
      have hw' : w ∉ Z := hw
      simp [hG, hw']
  -- The bound for large real parts.
  have hMS (ω : ℂ) (hω : -γ ≤ ω.im) : ‖halfLineFourier S ω‖ ≤ A / (γ₀ - γ) := by
    refine (norm_halfLineFourier_le hS (by linarith)).trans ?_
    have := sub_pos.mpr hγ₀
    gcongr
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∑ z ∈ Z, |z.re| := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Finset.sum_nonneg fun z _ => abs_nonneg _
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_div_one_add_sq (G := G) (a := -γ) (b := η)
    (ρ := max ρ (|C| * 2 + 1) + 2 * r)
    (C := 2 * C * (A / (γ₀ - γ)) + ∑ z ∈ Z, ‖a z‖ * (2 * ‖z - p‖))
    (fun ω hω => (hGd ω hω.1).continuousAt.continuousWithinAt) fun ω h3 _ h4 => by
      have h5 : ρ ≤ |ω.re| := by linarith [le_max_left ρ (|C| * 2 + 1)]
      have h6 : |C| * 2 + 1 ≤ |ω.re| := by linarith [le_max_right ρ (|C| * 2 + 1)]
      have hx : 0 < |ω.re| := by linarith [abs_nonneg C]
      have hdist (z : ℂ) (hz : z ∈ Z) : |ω.re| / 2 ≤ ‖ω - z‖ := by
        have h7 : |z.re| ≤ r := hr ▸ Finset.single_le_sum (f := fun z : ℂ => |z.re|)
          (fun z _ => abs_nonneg _) hz
        have h8 := (abs_re_le_norm (ω - z))
        rw [sub_re] at h8
        have h9 := abs_sub_abs_le_abs_sub ω.re z.re
        have h10 : 1 ≤ max ρ (|C| * 2 + 1) :=
          le_trans (by linarith [abs_nonneg C]) (le_max_right _ _)
        linarith
      have hωZ : ω ∉ Z := fun hz => by
        have h7 := hdist ω hz
        rw [sub_self, norm_zero] at h7
        linarith
      have h7 : G ω = Q ω := by simp [hG, hωZ]
      rw [h7, add_div, Finset.sum_div]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun z hz => ?_)))
      · have h8 := norm_div_one_sub_le (hK2 ω h3 h5) (div_sq_le_half C h6)
        have h9 : 0 ≤ 2 * (C / ω.re ^ 2) := (norm_nonneg _).trans h8
        rw [mul_div_right_comm, norm_mul]
        calc _ ≤ 2 * (C / ω.re ^ 2) * (A / (γ₀ - γ)) :=
              mul_le_mul h8 (hMS ω h3) (norm_nonneg _) h9
          _ = _ := by ring
      · have h8 := hdist z hz
        have h9 : |ω.re| ≤ ‖ω - p‖ := by
          have h10 := abs_re_le_norm (ω - p)
          rwa [sub_re, hpr, sub_zero] at h10
        have h10 : ω - z ≠ 0 := norm_pos_iff.mp (by linarith)
        have h11 : I / (ω - z) - I / (ω - p) = I * (z - p) / ((ω - z) * (ω - p)) := by
          have := hne_p ω h3
          field_simp
          ring
        rw [norm_mul, h11, norm_div, norm_mul, norm_mul, norm_I, one_mul, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h12 : |ω.re| / 2 * |ω.re| ≤ ‖ω - z‖ * ‖ω - p‖ := by gcongr
        have h13 : 0 < |ω.re| / 2 * |ω.re| := by positivity
        have h14 : 0 < ω.re ^ 2 := by rw [← sq_abs]; positivity
        rw [div_le_div_iff₀ (h13.trans_le h12) h14, ← sq_abs]
        nlinarith [mul_le_mul_of_nonneg_left h12 (norm_nonneg (z - p))]
  have key (t : ℝ) (ht : 0 ≤ t) := norm_le_of_continuation (f := g) (γ := γ) (η := η) (G := G)
    hgc (by simp [hg, h 0 le_rfl]) (by linarith) (by linarith) hgb
    (fun ω hω => (hGd ω hω.1).continuousAt.continuousWithinAt)
    (fun ω hω => (hGd ω (le_of_lt hω.1)).differentiableWithinAt) hM (fun x => by
      have h3 : 2 * B + 1 < ((x : ℂ) + η * I).im := by simp [hη]
      have h4 : (x : ℂ) + η * I ∉ Z := fun h5 => not_le.mpr h3 (hZim _ h5)
      rw [hgF _ h3]
      simp only [hG, h4, ite_false]) ht
  refine ⟨A + M / 2 + ∑ z ∈ Z, ‖a z‖, fun t ht => ?_⟩
  have h3 : y t - ∑ z ∈ Z, I * halfLineFourier S z / deriv (halfLineFourier K) z *
      exp (-(I * z * t)) = S t + g t - ∑ z ∈ Z, a z * exp (-(I * p * t)) := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib]
    rw [ha]
    ring
  have h4 : ‖S t‖ ≤ A * Real.exp (-(γ * t)) := (hS t ht).trans (by gcongr)
  have h5 : ‖∑ z ∈ Z, a z * exp (-(I * p * t))‖ ≤ (∑ z ∈ Z, ‖a z‖) * Real.exp (-(γ * t)) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul, hnorm, hpi]
    gcongr
    nlinarith
  rw [h3, add_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h4 (key t ht))) h5)
