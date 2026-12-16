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

The solution is a sum of exponentials up to a term that decays faster.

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
- `exists_norm_sub_sum_le_of_continuation` : The expansion of a function for large times from the
  poles of its Fourier integral.
- `exists_norm_sub_sum_le_of_volterra` : The expansion with the residues at the zeros.

## iii. Table of contents

- A. Preliminaries
- B. The Fourier integral of a solution
- C. Decay in the absence of zeros
- D. Continuations with poles
- E. The residues at the zeros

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

## D. Continuations with poles

-/

/-- A function that is holomorphic in a punctured neighbourhood of `z`, and whose product with
`w - z` tends to zero, has a removable singularity at `z`. -/
lemma differentiableAt_update_limUnder_of_tendsto_mul {Q : ℂ → ℂ} {z : ℂ}
    (hd : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ Q w)
    (hlim : Tendsto (fun w => (w - z) * Q w) (𝓝[≠] z) (𝓝 0)) :
    DifferentiableAt ℂ (Function.update Q z (limUnder (𝓝[≠] z) Q)) z := by
  have hs : {w | w ≠ z → DifferentiableAt ℂ Q w} ∈ 𝓝 z := eventually_nhdsWithin_iff.mp hd
  refine (differentiableOn_update_limUnder_of_isLittleO hs
    (fun w hw => (hw.1 hw.2).differentiableWithinAt) ?_).differentiableAt hs
  have h1 : Tendsto (fun w : ℂ => (w - z) * Q z) (𝓝[≠] z) (𝓝 0) := by
    have h2 : Continuous fun w : ℂ => (w - z) * Q z := by fun_prop
    simpa using (h2.tendsto z).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun w => (w - z) * (Q w - Q z)) (𝓝[≠] z) (𝓝 0) := by
    simpa only [mul_sub, sub_zero] using hlim.sub h1
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (h3.congr fun w => ?_)
  · filter_upwards [self_mem_nhdsWithin] with w hw h4
    exact absurd (inv_eq_zero.mp h4) (sub_ne_zero.mpr hw)
  · rw [div_inv_eq_mul, mul_comm]

/-- A function that is holomorphic on a set except at finitely many interior points, where its
singularities are removable, agrees outside these points with a function that is holomorphic on the
set. -/
lemma exists_differentiableAt_of_tendsto_mul {Q : ℂ → ℂ} {s : Set ℂ} (Z : Finset ℂ)
    (hs : ∀ z ∈ Z, s ∈ 𝓝 z) (hd : ∀ ω ∈ s, ω ∉ Z → DifferentiableAt ℂ Q ω)
    (hlim : ∀ z ∈ Z, Tendsto (fun w => (w - z) * Q w) (𝓝[≠] z) (𝓝 0)) :
    ∃ G : ℂ → ℂ, (∀ ω, ω ∉ Z → G ω = Q ω) ∧ ∀ ω ∈ s, DifferentiableAt ℂ G ω := by
  classical
  refine ⟨fun ω => if ω ∈ Z then limUnder (𝓝[≠] ω) Q else Q ω, fun ω hω => by simp [hω],
    fun ω hω => ?_⟩
  have hiso : ∀ᶠ w in 𝓝 ω, w ≠ ω → w ∉ Z := by
    have h1 : ∀ᶠ w in 𝓝 ω, w ∉ Z.erase ω :=
      (Z.erase ω).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h1] with w h2 h3 h4
    exact h2 (Finset.mem_erase.mpr ⟨h3, h4⟩)
  by_cases hωZ : ω ∈ Z
  · have hd' : ∀ᶠ w in 𝓝[≠] ω, DifferentiableAt ℂ Q w := by
      filter_upwards [eventually_nhdsWithin_iff.mpr hiso,
        mem_nhdsWithin_of_mem_nhds (hs ω hωZ)] with w h1 h2 using hd w h2 h1
    refine (differentiableAt_update_limUnder_of_tendsto_mul hd'
      (hlim ω hωZ)).congr_of_eventuallyEq ?_
    filter_upwards [hiso] with w hw
    by_cases hwω : w = ω
    · subst hwω
      simp [hωZ]
    · simp [hw hwω, hwω]
  · refine (hd ω hω hωZ).congr_of_eventuallyEq ?_
    filter_upwards [hiso] with w hw
    by_cases hwω : w = ω
    · subst hwω
      simp [hωZ]
    · simp [hw hwω]

/-- The sum over `z` in `Z` of the exponential functions `exp (-i z t)` with the coefficients
`a z`, where `exp (-i p t)` is subtracted from each of them so that the sum vanishes at time
zero. -/
private noncomputable def expSum (Z : Finset ℂ) (a : ℂ → ℂ) (p : ℂ) (t : ℝ) : ℂ :=
  ∑ z ∈ Z, a z * (exp (-(I * z * t)) - exp (-(I * p * t)))

/-- The function with simple poles at the points `z` of `Z`, and at `p`, that is the Fourier
integral of `expSum`. -/
private noncomputable def poleSum (Z : Finset ℂ) (a : ℂ → ℂ) (p ω : ℂ) : ℂ :=
  ∑ z ∈ Z, a z * (I / (ω - z) - I / (ω - p))

/-- The absolute value of `exp (-i z t)` is `exp (Im z t)`. -/
private lemma norm_exp_neg_I_mul (z : ℂ) (t : ℝ) :
    ‖exp (-(I * z * t))‖ = Real.exp (z.im * t) := by
  rw [norm_exp, neg_re, re_mul_ofReal, I_mul_re, neg_mul, neg_neg]

variable {Z : Finset ℂ} {a : ℂ → ℂ} {p ω : ℂ} {Λ : ℝ}

/-- The sum of exponential functions grows at most like `exp (Λ t)` if `Λ` is an upper bound of the
imaginary parts of the frequencies. -/
private lemma norm_expSum_le (hZ : ∀ z ∈ Z, z.im ≤ Λ) (hp : p.im ≤ Λ) {t : ℝ} (ht : 0 ≤ t) :
    ‖expSum Z a p t‖ ≤ (∑ z ∈ Z, ‖a z‖ * 2) * Real.exp (Λ * t) := by
  rw [expSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [norm_mul, mul_assoc ‖a z‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_neg_I_mul, norm_exp_neg_I_mul, two_mul]
  gcongr
  exact hZ z hz

/-- The Fourier integral on the half-line of the difference of a function and a sum of exponential
functions. -/
private lemma halfLineFourier_sub_expSum {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ => exp (I * ω * t) * f t) (Ioi 0)) (hZ : ∀ z ∈ Z, z.im < ω.im)
    (hp : p.im < ω.im) :
    halfLineFourier (fun t => f t - expSum Z a p t) ω =
      halfLineFourier f ω - poleSum Z a p ω := by
  have hei {z : ℂ} (hz : z.im < ω.im) :
      IntegrableOn (fun t : ℝ => exp (I * ω * t) * exp (-(I * z * t))) (Ioi 0) :=
    integrableOn_halfLineFourier (f := fun t : ℝ => exp (-(I * z * t))) (c := -z.im) (A := 1)
      (Continuous.continuousOn (by fun_prop))
      (fun t _ => (norm_exp_neg_I_mul z t).trans_le (by simp)) (by linarith)
  have hti (z : ℂ) (hz : z ∈ Z) : IntegrableOn (fun t : ℝ => a z *
      (exp (I * ω * t) * exp (-(I * z * t)) - exp (I * ω * t) * exp (-(I * p * t)))) (Ioi 0) :=
    ((hei (hZ z hz)).sub (hei hp)).const_mul (a z)
  have h1 (t : ℝ) : exp (I * ω * t) * (f t - expSum Z a p t) = exp (I * ω * t) * f t -
      ∑ z ∈ Z, a z *
        (exp (I * ω * t) * exp (-(I * z * t)) - exp (I * ω * t) * exp (-(I * p * t))) := by
    rw [expSum, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [halfLineFourier]
  simp only [h1]
  rw [integral_sub hf (integrable_finsetSum _ hti), integral_finsetSum _ hti, poleSum,
    halfLineFourier]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [integral_const_mul, integral_sub (hei (hZ z hz)) (hei hp), ← halfLineFourier_exp (hZ z hz),
    ← halfLineFourier_exp hp, halfLineFourier, halfLineFourier]

/-- The sum of simple poles is holomorphic away from the poles. -/
private lemma differentiableAt_poleSum (hω : ω ∉ Z) (hp : ω ≠ p) :
    DifferentiableAt ℂ (poleSum Z a p) ω := by
  refine DifferentiableAt.fun_sum fun z hz => ?_
  have h1 : ω - z ≠ 0 := sub_ne_zero.mpr fun h => hω (h ▸ hz)
  exact (((differentiableAt_const I).div (differentiableAt_id.sub_const z) h1).sub
    ((differentiableAt_const I).div (differentiableAt_id.sub_const p)
      (sub_ne_zero.mpr hp))).const_mul _

/-- The residue at `z` of the sum of simple poles is `i a z`. -/
private lemma tendsto_mul_poleSum {z : ℂ} (hz : z ∈ Z) (hp : z ≠ p) :
    Tendsto (fun w => (w - z) * poleSum Z a p w) (𝓝[≠] z) (𝓝 (a z * I)) := by
  classical
  have hcont {q : ℂ} (hq : z ≠ q) : Tendsto (fun w : ℂ => I / (w - q)) (𝓝[≠] z)
      (𝓝 (I / (z - q))) :=
    ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hq)).tendsto).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun w : ℂ => w - z) (𝓝[≠] z) (𝓝 0) := by
    have h : Continuous fun w : ℂ => w - z := by fun_prop
    simpa using (h.tendsto z).mono_left nhdsWithin_le_nhds
  have hterm (q : ℂ) : Tendsto (fun w => (w - z) * (a q * (I / (w - q) - I / (w - p)))) (𝓝[≠] z)
      (𝓝 (if q = z then a z * I else 0)) := by
    split_ifs with hq
    · subst hq
      have h1 := ((hid.mul (hcont hp)).const_sub I).const_mul (a q)
      rw [zero_mul, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h2 : (w - q) * (I / (w - q)) = I := mul_div_cancel₀ I (sub_ne_zero.mpr hw)
      linear_combination -(a q) * h2
    · have h1 := hid.mul (((hcont (Ne.symm hq)).sub (hcont hp)).const_mul (a q))
      rwa [zero_mul] at h1
  have h := tendsto_finsetSum Z fun q _ => hterm q
  rw [Finset.sum_ite_eq' Z z, ite_eq_left hz] at h
  simpa only [poleSum, Finset.mul_sum] using h

/-- The sum of simple poles decreases like `(Re ω)⁻²` for large `|Re ω|`, because the poles at `z`
and at `p` have opposite residues. -/
private lemma norm_poleSum_le (hω : 0 < |ω.re|) (hp : p.re = 0)
    (hZ : ∀ z ∈ Z, |ω.re| / 2 ≤ ‖ω - z‖) :
    ‖poleSum Z a p ω‖ ≤ (∑ z ∈ Z, ‖a z‖ * (2 * ‖z - p‖)) / ω.re ^ 2 := by
  rw [poleSum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have h1 := hZ z hz
  have h2 : |ω.re| ≤ ‖ω - p‖ := by simpa [hp] using abs_re_le_norm (ω - p)
  have h3 : ω - z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h4 : ω - p ≠ 0 := norm_pos_iff.mp (by linarith)
  have h5 : I / (ω - z) - I / (ω - p) = I * (z - p) / ((ω - z) * (ω - p)) := by
    field_simp
    ring
  rw [norm_mul, h5, norm_div, norm_mul, norm_mul, norm_I, one_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h6 : |ω.re| / 2 * |ω.re| ≤ ‖ω - z‖ * ‖ω - p‖ := by gcongr
  have h7 : 0 < |ω.re| / 2 * |ω.re| := by positivity
  have h8 : 0 < ω.re ^ 2 := by rw [← sq_abs]; positivity
  rw [div_le_div_iff₀ (h7.trans_le h6) h8, ← sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h6 (norm_nonneg (z - p))]

/-- Let `H` be holomorphic for `Im ω ≥ -γ` except for simple poles in a finite set `Z`, and bounded
by `C / (Re ω)²` for large `|Re ω|`. The difference of `H` and the sum of simple poles with the same
residues has a holomorphic extension to the points of `Z`, which is bounded in horizontal strips by
a multiple of `1 / (1 + (Re ω)²)`. -/
private lemma exists_extension_sub_poleSum {H : ℂ → ℂ} (hZ : ∀ z ∈ Z, -γ < z.im) (hp : p.re = 0)
    (hpγ : p.im < -γ) (hHd : ∀ ω : ℂ, -γ ≤ ω.im → ω ∉ Z → DifferentiableAt ℂ H ω)
    (hres : ∀ z ∈ Z, Tendsto (fun ω => (ω - z) * H ω) (𝓝[≠] z) (𝓝 (a z * I)))
    (hHb : ∀ ω : ℂ, -γ ≤ ω.im → ρ ≤ |ω.re| → ‖H ω‖ ≤ C / ω.re ^ 2) (η : ℝ) :
    ∃ G : ℂ → ℂ, (∀ ω, ω ∉ Z → G ω = H ω - poleSum Z a p ω) ∧
      (∀ ω : ℂ, -γ ≤ ω.im → DifferentiableAt ℂ G ω) ∧
      ∃ M : ℝ, ∀ ω : ℂ, -γ ≤ ω.im → ω.im ≤ η → ‖G ω‖ ≤ M / (1 + ω.re ^ 2) := by
  have hne (ω : ℂ) (hω : -γ ≤ ω.im) : ω ≠ p := fun h => by
    rw [h] at hω
    linarith
  -- The singularities at the points of `Z` are removable.
  obtain ⟨G, hG, hGd⟩ := exists_differentiableAt_of_tendsto_mul (s := {ω : ℂ | -γ ≤ ω.im})
    (Q := fun ω => H ω - poleSum Z a p ω) Z
    (fun z hz => mem_of_superset
      ((isOpen_lt continuous_const continuous_im).mem_nhds (hZ z hz)) fun ω hω => le_of_lt hω)
    (fun ω hω hωZ => (hHd ω hω hωZ).sub (differentiableAt_poleSum hωZ (hne ω hω)))
    (fun z hz => by
      simpa only [mul_sub, sub_self] using
        (hres z hz).sub (tendsto_mul_poleSum (a := a) hz (hne z (hZ z hz).le)))
  refine ⟨G, hG, hGd, ?_⟩
  -- The bound for large real parts.
  obtain ⟨M, _, hM⟩ := exists_norm_le_div_one_add_sq (G := G) (a := -γ) (b := η)
    (ρ := max ρ 1 + 2 * ∑ z ∈ Z, |z.re|) (C := C + ∑ z ∈ Z, ‖a z‖ * (2 * ‖z - p‖))
    (fun ω hω => (hGd ω hω.1).continuousAt.continuousWithinAt) fun ω h1 _ h2 => by
      have hr : 0 ≤ ∑ z ∈ Z, |z.re| := Finset.sum_nonneg fun z _ => abs_nonneg _
      have h3 := le_max_left ρ 1
      have h4 := le_max_right ρ 1
      have hdist (z : ℂ) (hz : z ∈ Z) : |ω.re| / 2 ≤ ‖ω - z‖ := by
        have h5 : |z.re| ≤ ∑ z ∈ Z, |z.re| :=
          Finset.single_le_sum (f := fun z : ℂ => |z.re|) (fun z _ => abs_nonneg _) hz
        have h6 := abs_re_le_norm (ω - z)
        rw [sub_re] at h6
        linarith [abs_sub_abs_le_abs_sub ω.re z.re]
      have hωZ : ω ∉ Z := fun hz => by
        have h5 := hdist ω hz
        rw [sub_self, norm_zero] at h5
        linarith
      rw [hG ω hωZ, add_div]
      exact (norm_sub_le _ _).trans (add_le_add (hHb ω h1 (by linarith))
        (norm_poleSum_le (by linarith) hp hdist))
  exact ⟨M, hM⟩

/-- The expansion of a function for large times from the poles of its Fourier integral. Let `f` be
continuous on the half-line with `f 0 = 0` and bounded by a multiple of `exp (Λ t)`. Let its Fourier
integral have the continuation `H` to the half-plane `Im ω ≥ -γ`, holomorphic except for simple
poles in the finite set `Z` with the residues `i a z`, and bounded by `C / (Re ω)²` for large
`|Re ω|`. Then the difference of `f t` and the sum of the terms `a z exp (-i z t)` is bounded by a
constant times `exp (-γ t)`. -/
lemma exists_norm_sub_sum_le_of_continuation {f : ℝ → ℂ} {A : ℝ} {H : ℂ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0) (hΛ : -γ ≤ Λ)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ A * Real.exp (Λ * t))
    (hH : ∀ ω : ℂ, Λ < ω.im → halfLineFourier f ω = H ω) (hZ : ∀ z ∈ Z, -γ < z.im ∧ z.im ≤ Λ)
    (hHd : ∀ ω : ℂ, -γ ≤ ω.im → ω ∉ Z → DifferentiableAt ℂ H ω)
    (hres : ∀ z ∈ Z, Tendsto (fun ω => (ω - z) * H ω) (𝓝[≠] z) (𝓝 (a z * I)))
    (hHb : ∀ ω : ℂ, -γ ≤ ω.im → ρ ≤ |ω.re| → ‖H ω‖ ≤ C / ω.re ^ 2) :
    ∃ C' : ℝ, ∀ t, 0 ≤ t →
      ‖f t - ∑ z ∈ Z, a z * exp (-(I * z * t))‖ ≤ C' * Real.exp (-(γ * t)) := by
  -- The exponential function that is subtracted to make the difference vanish at time zero.
  obtain ⟨p, hpr, hpi⟩ : ∃ p : ℂ, p.re = 0 ∧ p.im = -(γ + 1) := ⟨⟨0, -(γ + 1)⟩, rfl, rfl⟩
  have hpΛ : p.im ≤ Λ := by linarith
  obtain ⟨G, hG, hGd, M, hM⟩ := exists_extension_sub_poleSum (fun z hz => (hZ z hz).1) hpr
    (by linarith) hHd hres hHb (Λ + 1)
  have hgb (t : ℝ) (ht : 0 ≤ t) :
      ‖f t - expSum Z a p t‖ ≤ (A + ∑ z ∈ Z, ‖a z‖ * 2) * Real.exp (Λ * t) := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hb t ht) (norm_expSum_le (fun z hz => (hZ z hz).2) hpΛ ht))
  have hgF (x : ℝ) : halfLineFourier (fun t => f t - expSum Z a p t) (x + (Λ + 1 : ℝ) * I) =
      G (x + (Λ + 1 : ℝ) * I) := by
    have h1 : ((x : ℂ) + (Λ + 1 : ℝ) * I).im = Λ + 1 := by simp
    have h2 : (x : ℂ) + (Λ + 1 : ℝ) * I ∉ Z := fun h => by linarith [(hZ _ h).2]
    rw [hG _ h2, ← hH _ (by linarith)]
    exact halfLineFourier_sub_expSum (integrableOn_halfLineFourier (c := -Λ) hf
      (by simpa using hb) (by linarith)) (fun z hz => by linarith [(hZ z hz).2]) (by linarith)
  have key (t : ℝ) (ht : 0 ≤ t) := norm_le_of_continuation
    (hf.sub (by unfold expSum; fun_prop)) (by simp [hf0, expSum]) (by linarith) (by linarith) hgb
    (fun ω hω => (hGd ω hω.1).continuousAt.continuousWithinAt)
    (fun ω hω => (hGd ω (le_of_lt hω.1)).differentiableWithinAt) hM hgF ht
  refine ⟨M / 2 + ∑ z ∈ Z, ‖a z‖, fun t ht => ?_⟩
  have h1 : f t - ∑ z ∈ Z, a z * exp (-(I * z * t)) =
      f t - expSum Z a p t - ∑ z ∈ Z, a z * exp (-(I * p * t)) := by
    simp only [expSum, mul_sub, Finset.sum_sub_distrib]
    ring
  have h2 : ‖∑ z ∈ Z, a z * exp (-(I * p * t))‖ ≤ (∑ z ∈ Z, ‖a z‖) * Real.exp (-(γ * t)) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul, norm_exp_neg_I_mul, hpi]
    gcongr
    linarith
  rw [h1, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (key t ht) h2)

/-!

## E. The residues at the zeros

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
  have hMS (ω : ℂ) (hω : -γ ≤ ω.im) : ‖halfLineFourier S ω‖ ≤ A / (γ₀ - γ) := by
    refine (norm_halfLineFourier_le hS (by linarith)).trans ?_
    have := sub_pos.mpr hγ₀
    gcongr
    linarith
  obtain ⟨h1, h2⟩ := solution_sub (by linarith) (by linarith) hKc hK hy hSc hS h
  have hZim (z : ℂ) (hz : z ∈ Z) : z.im ≤ 2 * B + 1 := by
    by_contra hlt
    exact (h2 z (not_le.mp hlt)).1 ((hZ z (hZγ z hz).le).mpr hz)
  -- The difference of the solution and `S` has a Fourier integral with poles at the zeros.
  obtain ⟨C', hC'⟩ := exists_norm_sub_sum_le_of_continuation (Z := Z)
    (a := fun z => I * halfLineFourier S z / deriv (halfLineFourier K) z) (γ := γ)
    (ρ := max ρ (|C| * 2 + 1)) (C := 2 * C * (A / (γ₀ - γ))) (hy.sub hSc) (by simp [h 0 le_rfl])
    (by linarith) h1 (fun ω hω => (h2 ω hω).2) (fun z hz => ⟨hZγ z hz, hZim z hz⟩)
    (fun ω hω hωZ => ((hKd ω hω).mul (hSd ω hω)).div ((hKd ω hω).const_sub 1)
      (sub_ne_zero.mpr fun h3 => hωZ ((hZ ω hω).mp h3.symm)))
    (fun z hz => by
      have hz1 := (hZγ z hz).le
      have h3 := tendsto_mul_principal (hKd z hz1) ((hZ z hz1).mpr hz) (hZ' z hz)
        ((hKd z hz1).mul (hSd z hz1)).continuousAt
      convert h3 using 2
      rw [Pi.mul_apply, (hZ z hz1).mpr hz]
      linear_combination halfLineFourier S z / deriv (halfLineFourier K) z * I_sq)
    (fun ω hω h3 => by
      have h4 := norm_div_one_sub_le (hK2 ω hω ((le_max_left _ _).trans h3))
        (div_sq_le_half C ((le_max_right _ _).trans h3))
      rw [mul_div_right_comm, norm_mul]
      calc _ ≤ 2 * (C / ω.re ^ 2) * (A / (γ₀ - γ)) :=
            mul_le_mul h4 (hMS ω hω) (norm_nonneg _) ((norm_nonneg _).trans h4)
        _ = _ := by ring)
  refine ⟨A + C', fun t ht => ?_⟩
  have h3 : ‖S t‖ ≤ A * Real.exp (-(γ * t)) := (hS t ht).trans (by gcongr)
  rw [add_mul, ← add_sub_cancel (S t) (y t), add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h3 (hC' t ht))
