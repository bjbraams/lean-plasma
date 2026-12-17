/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# Potentials of Schwartz functions

The Newton potential of a Schwartz function solves Poisson's equation.

## i. Overview

For a kernel `K` and a Schwartz function `f` let `P` be the function `x ↦ ∫ K(w) f(x - w) dw`. If
`K` is integrable with a weight that is a negative power of `1 + ‖w‖`, then `P` is smooth, and its
derivatives are the integrals of `K` with the derivatives of `f`.

In three dimensions the kernels `‖w‖⁻¹` and `‖w‖` give the Newton potential `N` and the biharmonic
potential `B`. We prove that `Δ N = -4π f` and that `Δ B = 2 N`. We also prove that the second
derivative of `B` is the integral of `f` with the second derivative of the norm. The proofs replace
the norm by `√(‖w‖² + ε²)` and integrate by parts.

## ii. Key results

- `SchwartzMap.kernelIntegral` : The function `x ↦ ∫ K(w) f(x - w) dw`.
- `SchwartzMap.hasFDerivAt_kernelIntegral` : The derivative of this function.
- `SchwartzMap.contDiff_kernelIntegral` : It is smooth.
- `SchwartzMap.laplacian_kernelIntegral_inv_norm` : The Poisson equation.
- `SchwartzMap.fderiv_fderiv_kernelIntegral_norm` : The second derivative for the kernel `‖w‖`.
- `SchwartzMap.laplacian_kernelIntegral_norm` : The Laplacian for the kernel `‖w‖`.

## iii. Table of contents

- A. Potentials as convolutions
- B. The regularized norm
- C. The kernel `‖w‖`
- D. The kernel `‖w‖⁻¹`

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Filter Topology InnerProductSpace Laplacian LineDeriv
open scoped SchwartzMap

namespace SchwartzMap

universe u

section General

/-!

## A. Potentials as convolutions

-/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E}

/-- The function `x ↦ ∫ K(w) f(x - w) dw`. -/
noncomputable def kernelIntegral (μ : Measure E) (K : E → ℝ) (f : 𝓢(E, F)) (x : E) : F :=
  ∫ w, K w • f (x - w) ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The decay of a translated Schwartz function, with a bound that is locally uniform in the
translation. -/
lemma exists_norm_comp_sub_le (f : 𝓢(E, F)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x w : E, ‖f (x - w)‖ ≤ C * (1 + ‖x‖) ^ k * ((1 + ‖w‖) ^ k)⁻¹ := by
  set C := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f with hC
  have hb (y : E) : (1 + ‖y‖) ^ k * ‖f y‖ ≤ C := by
    simpa using one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f y
  refine ⟨C, by simpa using (by positivity : (0 : ℝ) ≤ _).trans (hb 0), fun x w => ?_⟩
  have h1 : 1 + ‖w‖ ≤ (1 + ‖x‖) * (1 + ‖x - w‖) := by
    have h2 : ‖w‖ ≤ ‖x‖ + ‖x - w‖ := by
      simpa using norm_sub_le x (x - w)
    nlinarith [norm_nonneg x, norm_nonneg (x - w)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖f (x - w)‖ * (1 + ‖w‖) ^ k
      ≤ ‖f (x - w)‖ * ((1 + ‖x‖) * (1 + ‖x - w‖)) ^ k := by gcongr
    _ = (1 + ‖x - w‖) ^ k * ‖f (x - w)‖ * (1 + ‖x‖) ^ k := by rw [mul_pow]; ring
    _ ≤ C * (1 + ‖x‖) ^ k := by gcongr; exact hb _

variable {K : E → ℝ} {k : ℕ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A kernel that is integrable with a weight is measurable. -/
private lemma aestronglyMeasurable_kernel (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ) :
    AEStronglyMeasurable K μ := by
  have h := (by fun_prop : Measurable fun w : E => (1 + ‖w‖) ^ k).aestronglyMeasurable (μ := μ)
    |>.mul hK.aestronglyMeasurable
  refine h.congr (Eventually.of_forall fun w => ?_)
  have h0 : (1 + ‖w‖) ^ k ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  rw [mul_inv_cancel_left₀ h0]

/-- The integrand of `kernelIntegral` is integrable. -/
lemma integrable_kernel_smul (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ)
    (f : 𝓢(E, F)) (x : E) : Integrable (fun w => K w • f (x - w)) μ := by
  obtain ⟨C, hC, hb⟩ := f.exists_norm_comp_sub_le k
  refine (hK.norm.const_mul (C * (1 + ‖x‖) ^ k)).mono' ((aestronglyMeasurable_kernel hK).smul
    (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖w‖) ^ k)⁻¹)]
  calc ‖K w‖ * ‖f (x - w)‖ ≤ ‖K w‖ * (C * (1 + ‖x‖) ^ k * ((1 + ‖w‖) ^ k)⁻¹) := by
        gcongr; exact hb x w
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Directional derivatives of a Schwartz function commute. -/
lemma lineDerivOp_comm (f : 𝓢(E, F)) (a b : E) : ∂_{a} (∂_{b} f) = ∂_{b} (∂_{a} f) := by
  have h (a b x : E) : (∂_{a} (∂_{b} f)) x = fderiv ℝ (fderiv ℝ f) x a b := by
    have h1 : ((∂_{b} f : 𝓢(E, F)) : E → F) = fun y => fderiv ℝ f y b := funext fun y =>
      lineDerivOp_apply_eq_fderiv b f y
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((fderivCLM ℝ E F f).hasFDerivAt x).differentiableAt
    rw [lineDerivOp_apply_eq_fderiv, h1, (h2.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv]
    simp
  ext x
  rw [h, h]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

/-- The derivative of `kernelIntegral` falls on the Schwartz function. -/
lemma hasFDerivAt_kernelIntegral (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ)
    (f : 𝓢(E, F)) (x : E) :
    HasFDerivAt (kernelIntegral μ K f) (kernelIntegral μ K (fderivCLM ℝ E F f) x) x := by
  obtain ⟨C, hC, hb⟩ := (fderivCLM ℝ E F f).exists_norm_comp_sub_le k
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F' := fun y w => K w • fderivCLM ℝ E F f (y - w))
    (bound := fun w => C * (2 + ‖x‖) ^ k * ‖((1 + ‖w‖) ^ k)⁻¹ * K w‖)
      (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (integrable_kernel_smul hK f y).aestronglyMeasurable)
    (integrable_kernel_smul hK f x)
    (integrable_kernel_smul hK (fderivCLM ℝ E F f) x).aestronglyMeasurable
    (Eventually.of_forall fun w y hy => ?_) (hK.norm.const_mul _)
    (Eventually.of_forall fun w y _ => ?_)
  · have hy1 : 1 + ‖y‖ ≤ 2 + ‖x‖ := by
      have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      have h2 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy
      linarith
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖w‖) ^ k)⁻¹)]
    calc ‖K w‖ * ‖fderivCLM ℝ E F f (y - w)‖
        ≤ ‖K w‖ * (C * (1 + ‖y‖) ^ k * ((1 + ‖w‖) ^ k)⁻¹) := by gcongr; exact hb y w
      _ ≤ ‖K w‖ * (C * (2 + ‖x‖) ^ k * ((1 + ‖w‖) ^ k)⁻¹) := by gcongr
      _ = _ := by ring
  · have h1 : HasFDerivAt (fun y => f (y - w)) (fderiv ℝ f (y - w)) y := by
      have h := HasFDerivAt.comp (g := f) y (f.hasFDerivAt (y - w)) ((hasFDerivAt_id y).sub_const w)
      exact h.congr_fderiv (by ext; simp)
    exact h1.const_smul (K w)

/-- The directional derivative of `kernelIntegral`. -/
lemma fderiv_kernelIntegral (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ)
    (f : 𝓢(E, F)) (x m : E) :
    fderiv ℝ (kernelIntegral μ K f) x m = kernelIntegral μ K (∂_{m} f) x := by
  rw [(hasFDerivAt_kernelIntegral hK f x).fderiv, kernelIntegral,
    ContinuousLinearMap.integral_apply (integrable_kernel_smul hK _ x)]
  rfl

/-- The second derivative of `kernelIntegral`. -/
lemma fderiv_fderiv_kernelIntegral (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ)
    (f : 𝓢(E, F)) (x a b : E) :
    fderiv ℝ (fderiv ℝ (kernelIntegral μ K f)) x a b =
      kernelIntegral μ K (∂_{a} (∂_{b} f)) x := by
  have h1 : fderiv ℝ (kernelIntegral μ K f) = kernelIntegral μ K (fderivCLM ℝ E F f) :=
    funext fun y => (hasFDerivAt_kernelIntegral hK f y).fderiv
  have h2 : fderiv ℝ (fun y => fderiv ℝ (kernelIntegral μ K f) y b) x a =
      fderiv ℝ (fderiv ℝ (kernelIntegral μ K f)) x a b := by
    have h3 : DifferentiableAt ℝ (fderiv ℝ (kernelIntegral μ K f)) x := by
      rw [h1]
      exact (hasFDerivAt_kernelIntegral hK _ x).differentiableAt
    rw [(h3.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv]
    simp
  rw [← h2, funext fun y => fderiv_kernelIntegral hK f y b, fderiv_kernelIntegral hK]

/-- Integration by parts moves a derivative from the Schwartz function to the kernel. -/
lemma kernelIntegral_lineDerivOp [μ.IsAddHaarMeasure]
    (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ) (hd : Differentiable ℝ K) {m : E}
    (hK' : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * fderiv ℝ K w m) μ) (f : 𝓢(E, ℝ)) (x : E) :
    kernelIntegral μ K (∂_{m} f) x = kernelIntegral μ (fun w => fderiv ℝ K w m) f x := by
  have h1 (w : E) : HasFDerivAt (fun w => f (x - w)) (-fderiv ℝ f (x - w)) w := by
    have h := (f.hasFDerivAt (x - w)).comp w ((hasFDerivAt_id w).const_sub x)
    refine h.congr_fderiv ?_
    ext
    simp
  have h2 (w : E) : fderiv ℝ (fun w => f (x - w)) w m = -(∂_{m} f) (x - w) := by
    rw [(h1 w).fderiv, lineDerivOp_apply_eq_fderiv]
    simp
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := K)
    (g := fun w => f (x - w)) (v := m) (integrable_kernel_smul hK' f x)
    ((integrable_kernel_smul hK (∂_{m} f) x).neg.congr (Eventually.of_forall fun w => by simp [h2]))
    (integrable_kernel_smul hK f x) (fun w _ => hd w) (fun w _ => (h1 w).differentiableAt)
  simp only [h2, mul_neg, integral_neg, neg_inj] at h3
  exact h3

/-- Two integrations by parts move a second derivative from the Schwartz function to the kernel. -/
lemma kernelIntegral_lineDerivOp_lineDerivOp [μ.IsAddHaarMeasure]
    (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ) (hd : Differentiable ℝ K) {a b : E}
    (hK' : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * fderiv ℝ K w a) μ)
    (hd' : Differentiable ℝ fun w => fderiv ℝ K w a)
    (hK'' : Integrable
      (fun w => ((1 + ‖w‖) ^ k)⁻¹ * fderiv ℝ (fun w => fderiv ℝ K w a) w b) μ)
    (f : 𝓢(E, ℝ)) (x : E) :
    kernelIntegral μ K (∂_{a} (∂_{b} f)) x =
      kernelIntegral μ (fun w => fderiv ℝ (fun w => fderiv ℝ K w a) w b) f x := by
  rw [kernelIntegral_lineDerivOp hK hd hK', kernelIntegral_lineDerivOp hK' hd' hK'']

/-- If kernels converge almost everywhere and are dominated by a kernel that is integrable with a
weight, then their integrals with a Schwartz function converge. -/
lemma tendsto_kernelIntegral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K₀ : E → ℝ} {L : ι → E → ℝ} (hK₀ : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K₀ w) μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (L i) μ) (hle : ∀ᶠ i in l, ∀ᵐ w ∂μ, ‖L i w‖ ≤ ‖K₀ w‖)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun i => L i w) l (𝓝 (K w))) (f : 𝓢(E, F)) (x : E) :
    Tendsto (fun i => kernelIntegral μ (L i) f x) l (𝓝 (kernelIntegral μ K f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_kernel_smul hK₀ f x).norm (hlim.mono fun w hw => hw.smul_const _)
  · filter_upwards [hm] with i hi
    exact hi.smul (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [hle] with i hi
    filter_upwards [hi] with w hw
    rw [norm_smul, norm_smul]
    gcongr

end General

/-- The function `kernelIntegral` is smooth. -/
lemma contDiff_kernelIntegral {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} {K : E → ℝ} {k : ℕ}
    (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ) (f : 𝓢(E, F)) (n : ℕ) :
    ContDiff ℝ n (kernelIntegral μ K f) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_kernelIntegral hK f x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih _, hasFDerivAt_kernelIntegral hK f⟩

/-- The Laplacian of `kernelIntegral` is the sum of the integrals with the second derivatives. -/
lemma laplacian_kernelIntegral {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : E → ℝ} {k : ℕ} (hK : Integrable (fun w => ((1 + ‖w‖) ^ k)⁻¹ * K w) μ)
    (b : OrthonormalBasis ι ℝ E) (f : 𝓢(E, ℝ)) (x : E) :
    Δ (kernelIntegral μ K f) x = ∑ i, kernelIntegral μ K (∂_{b i} (∂_{b i} f)) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, ← fderiv_fderiv_kernelIntegral hK]
  rfl

section ThreeDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The kernel `‖w‖⁻¹` is integrable with a weight. -/
private lemma integrable_weight_inv_norm (hE : Module.finrank ℝ E = 3) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * ‖w‖⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integrable_fun_norm_addHaar volume (f := fun r => ((1 + r) ^ 5)⁻¹ * r⁻¹), hE]
  have h1 : Integrable fun r : ℝ => (1 + ‖r‖) ^ (-(2 : ℝ)) :=
    integrable_one_add_norm (by simp)
  refine h1.integrableOn.mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_))
  have hr0 : (0 : ℝ) < r := hr
  have h2 : (1 + r) ^ (-(2 : ℝ)) = ((1 + r) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  rw [Real.norm_of_nonneg hr0.le, h2, Real.norm_of_nonneg (by simp; positivity)]
  simp only [Nat.add_one_sub_one, smul_eq_mul]
  rw [show r ^ 2 * (((1 + r) ^ 5)⁻¹ * r⁻¹) = r / (1 + r) ^ 5 by field_simp, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : r ≤ (1 + r) ^ 3 := by nlinarith [pow_pos hr0 2, pow_pos hr0 3]
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (1 + r) ^ 2)]

/-- A continuous kernel of at most linear growth is integrable with a weight. -/
private lemma integrable_weight_of_le (hE : Module.finrank ℝ E = 3) {K : E → ℝ}
    (hK : AEStronglyMeasurable K) {C : ℝ} (h : ∀ w, |K w| ≤ C * (1 + ‖w‖)) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * K w := by
  have h1 : Integrable fun w : E => (1 + ‖w‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by rw [hE]; norm_num)
  refine (h1.const_mul C).mono' ((by fun_prop : Measurable fun w : E =>
    ((1 + ‖w‖) ^ 5)⁻¹).aestronglyMeasurable.mul hK) (Eventually.of_forall fun w => ?_)
  have h2 : (1 + ‖w‖) ^ (-(4 : ℝ)) = ((1 + ‖w‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  rw [h2, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖w‖) ^ 5)⁻¹), Real.norm_eq_abs]
  calc ((1 + ‖w‖) ^ 5)⁻¹ * |K w| ≤ ((1 + ‖w‖) ^ 5)⁻¹ * (C * (1 + ‖w‖)) := by gcongr; exact h w
    _ = C * ((1 + ‖w‖) ^ 4)⁻¹ := by
      have : 1 + ‖w‖ ≠ 0 := by positivity
      field_simp

/-- The kernel `‖w‖` is integrable with a weight. -/
private lemma integrable_weight_norm (hE : Module.finrank ℝ E = 3) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * ‖w‖ :=
  integrable_weight_of_le hE continuous_norm.aestronglyMeasurable (C := 1)
    fun w => by rw [abs_norm]; linarith

/-!

## B. The regularized norm

-/

/-- The regularized norm `√(‖w‖² + ε²)`. -/
private noncomputable def regNorm (ε : ℝ) (w : E) : ℝ := √(‖w‖ ^ 2 + ε ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The square of the regularized norm is `‖w‖² + ε²`. -/
private lemma regNorm_sq (ε : ℝ) (w : E) : regNorm ε w ^ 2 = ‖w‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm is positive for `ε > 0`. -/
private lemma regNorm_pos {ε : ℝ} (hε : 0 < ε) (w : E) : 0 < regNorm ε w :=
  Real.sqrt_pos.mpr (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm is at least the norm. -/
private lemma norm_le_regNorm (ε : ℝ) (w : E) : ‖w‖ ≤ regNorm ε w :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm is at least `ε`. -/
private lemma le_regNorm (ε : ℝ) (w : E) : ε ≤ regNorm ε w :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm is at most `‖w‖ + ε`. -/
private lemma regNorm_le {ε : ℝ} (hε : 0 < ε) (w : E) : regNorm ε w ≤ ‖w‖ + ε :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg w) hε.le]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm is continuous. -/
private lemma continuous_regNorm (ε : ℝ) : Continuous (regNorm ε : E → ℝ) := by
  unfold regNorm
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the regularized norm is the vector `w` divided by the regularized norm. -/
private lemma hasFDerivAt_regNorm {ε : ℝ} (hε : 0 < ε) (w : E) :
    HasFDerivAt (regNorm ε) ((regNorm ε w)⁻¹ • innerSL ℝ w) w := by
  have h := ((HasFDerivAt.norm_sq (hasFDerivAt_id w)).add_const (ε ^ 2)).sqrt
    (by positivity : ‖w‖ ^ 2 + ε ^ 2 ≠ 0)
  refine h.congr_fderiv ?_
  ext m
  simp [regNorm]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized norm tends to the norm for `ε → 0`. -/
private lemma tendsto_regNorm (w : E) : Tendsto (fun ε => regNorm ε w) (𝓝[>] 0) (𝓝 ‖w‖) := by
  have h : Continuous fun ε : ℝ => regNorm ε w := by
    unfold regNorm
    fun_prop
  have h1 := h.tendsto 0
  simp only [regNorm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg w)] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-!

## C. The kernel `‖w‖`

-/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the regularized norm in the direction `a` is `⟪w, a⟫` divided by the
regularized norm. -/
private lemma fderiv_regNorm {ε : ℝ} (hε : 0 < ε) (w a : E) :
    fderiv ℝ (regNorm ε) w a = ⟪w, a⟫_ℝ * (regNorm ε w)⁻¹ := by
  rw [(hasFDerivAt_regNorm hε w).fderiv]
  simp [mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `⟪w, a⟫ / N`, where `N` is the regularized norm. This is the second derivative
of the regularized norm. -/
private lemma hasFDerivAt_fderiv_regNorm {ε : ℝ} (hε : 0 < ε) (a w : E) :
    HasFDerivAt (fun w => ⟪w, a⟫_ℝ * (regNorm ε w)⁻¹) ((regNorm ε w)⁻¹ • innerSL ℝ a -
      (⟪w, a⟫_ℝ * ((regNorm ε w) ^ 3)⁻¹) • innerSL ℝ w) w := by
  have hp := (regNorm_pos hε w).ne'
  have h1 : HasFDerivAt (fun w : E => ⟪w, a⟫_ℝ) (innerSL ℝ a) w := by
    refine (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [real_inner_comm]
  have h2 := (hasDerivAt_inv hp).comp_hasFDerivAt w (hasFDerivAt_regNorm hε w)
  refine (h1.mul h2).congr_fderiv ?_
  ext m
  simp only [neg_smul, smul_neg, Function.comp_apply, add_apply, neg_apply, smul_apply,
    coe_innerSL_apply, smul_eq_mul, sub_apply]
  field_simp
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The negative powers of the regularized norm are continuous. -/
private lemma continuous_inv_regNorm_pow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Continuous fun w : E => ((regNorm ε w) ^ n)⁻¹ :=
  ((continuous_regNorm ε).pow n).inv₀ fun w => (pow_pos (regNorm_pos hε w) n).ne'

/-- The second derivative of the regularized norm in the directions `a` and `b`. -/
private noncomputable def regNormHessian (ε : ℝ) (a b w : E) : ℝ :=
  (regNorm ε w)⁻¹ * ⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ((regNorm ε w) ^ 3)⁻¹ * ⟪w, b⟫_ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of the regularized norm is continuous. -/
private lemma continuous_regNormHessian {ε : ℝ} (hε : 0 < ε) (a b : E) :
    Continuous (regNormHessian ε a b) := by
  have h1 : Continuous fun w : E => (regNorm ε w)⁻¹ := by
    simpa using continuous_inv_regNorm_pow (E := E) hε 1
  have h2 := continuous_inv_regNorm_pow (E := E) hε 3
  unfold regNormHessian
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative in the direction `b` of the first derivative of the regularized norm. -/
private lemma fderiv_fderiv_regNorm {ε : ℝ} (hε : 0 < ε) (a b w : E) :
    fderiv ℝ (fun w => ⟪w, a⟫_ℝ * (regNorm ε w)⁻¹) w b = regNormHessian ε a b w := by
  rw [(hasFDerivAt_fderiv_regNorm hε a w).fderiv]
  simp [regNormHessian]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of the regularized norm is at most `2 ‖a‖ ‖b‖` divided by the regularized
norm. -/
private lemma abs_regNormHessian_le {ε : ℝ} (hε : 0 < ε) (a b w : E) :
    |regNormHessian ε a b w| ≤ 2 * (‖a‖ * ‖b‖) * (regNorm ε w)⁻¹ := by
  have hp := regNorm_pos hε w
  have hab : |⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ * ‖w‖ ^ 2 := by
    rw [abs_mul]
    calc |⟪w, a⟫_ℝ| * |⟪w, b⟫_ℝ| ≤ (‖w‖ * ‖a‖) * (‖w‖ * ‖b‖) := by
          gcongr <;> exact abs_real_inner_le_norm _ _
      _ = _ := by ring
  have h1 : |(regNorm ε w)⁻¹ * ⟪a, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ * (regNorm ε w)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), mul_comm]
    gcongr
    exact abs_real_inner_le_norm _ _
  have h2 : |⟪w, a⟫_ℝ * ((regNorm ε w) ^ 3)⁻¹ * ⟪w, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ * (regNorm ε w)⁻¹ := by
    rw [mul_right_comm, abs_mul, abs_of_pos (by positivity : 0 < ((regNorm ε w) ^ 3)⁻¹)]
    calc |⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ| * ((regNorm ε w) ^ 3)⁻¹
        ≤ ‖a‖ * ‖b‖ * (regNorm ε w) ^ 2 * ((regNorm ε w) ^ 3)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (hab.trans ?_) (by positivity)
          gcongr
          exact norm_le_regNorm ε w
      _ = _ := by field_simp
  calc |regNormHessian ε a b w| ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

/-- The regularized norm is integrable with a weight. -/
private lemma integrable_weight_regNorm (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * regNorm ε w :=
  integrable_weight_of_le hE (continuous_regNorm ε).aestronglyMeasurable (C := 1 + ε) fun w => by
    rw [abs_of_pos (regNorm_pos hε w)]
    nlinarith [regNorm_le hε w, norm_nonneg w, mul_nonneg (norm_nonneg w) hε.le]

/-- The first derivative of the regularized norm is integrable with a weight. -/
private lemma integrable_weight_fderiv_regNorm (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε)
    (a : E) : Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * (⟪w, a⟫_ℝ * (regNorm ε w)⁻¹) := by
  have hcont : Continuous fun w : E => ⟪w, a⟫_ℝ * (regNorm ε w)⁻¹ :=
    (by fun_prop : Continuous fun w : E => ⟪w, a⟫_ℝ).mul
      ((continuous_regNorm ε).inv₀ fun w => (regNorm_pos hε w).ne')
  refine integrable_weight_of_le hE hcont.aestronglyMeasurable (C := ‖a‖) fun w => ?_
  have hp := regNorm_pos hε w
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp]
  calc |⟪w, a⟫_ℝ| ≤ ‖w‖ * ‖a‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a‖ * regNorm ε w := by
      rw [mul_comm]
      gcongr
      exact norm_le_regNorm ε w
    _ ≤ _ := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg w])

/-- The second derivative of the regularized norm is integrable with a weight. -/
private lemma integrable_weight_regNormHessian (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε)
    (a b : E) : Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * regNormHessian ε a b w :=
  integrable_weight_of_le hE (continuous_regNormHessian hε a b).aestronglyMeasurable
    (C := 2 * (‖a‖ * ‖b‖) * ε⁻¹) fun w => by
      refine (abs_regNormHessian_le hε a b w).trans ?_
      calc 2 * (‖a‖ * ‖b‖) * (regNorm ε w)⁻¹ ≤ 2 * (‖a‖ * ‖b‖) * ε⁻¹ := by
            gcongr
            exact le_regNorm ε w
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg w])

/-- For the regularized norm as kernel, two derivatives move from the Schwartz function to the
kernel. -/
private lemma kernelIntegral_regNorm_lineDerivOp (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε)
    (f : 𝓢(E, ℝ)) (x a b : E) :
    kernelIntegral volume (regNorm ε) (∂_{a} (∂_{b} f)) x =
      kernelIntegral volume (regNormHessian ε a b) f x := by
  have h := kernelIntegral_lineDerivOp_lineDerivOp (a := a) (b := b)
    (integrable_weight_regNorm hE hε) (fun w => (hasFDerivAt_regNorm hε w).differentiableAt)
    (by simpa only [fderiv_regNorm hε] using integrable_weight_fderiv_regNorm hE hε a)
    (fun w => by
      simpa only [fderiv_regNorm hε] using (hasFDerivAt_fderiv_regNorm hε a w).differentiableAt)
    (by simpa only [fderiv_regNorm hε, fderiv_fderiv_regNorm hε] using
      integrable_weight_regNormHessian hE hε a b) f x
  simpa only [fderiv_regNorm hε, fderiv_fderiv_regNorm hε] using h

/-- The integral with the regularized norm tends to the integral with the norm. -/
private lemma tendsto_kernelIntegral_regNorm (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ)) (x : E) :
    Tendsto (fun ε => kernelIntegral volume (regNorm ε) f x) (𝓝[>] 0)
      (𝓝 (kernelIntegral volume (fun w => ‖w‖) f x)) := by
  have hbd : Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * (‖w‖ + 1) :=
    integrable_weight_of_le hE (by fun_prop : Continuous fun w : E =>
      ‖w‖ + 1).aestronglyMeasurable (C := 1) fun w => by
        rw [abs_of_pos (by positivity)]
        linarith
  refine tendsto_kernelIntegral hbd
    (Eventually.of_forall fun ε => (continuous_regNorm ε).aestronglyMeasurable) ?_
    (Eventually.of_forall tendsto_regNorm) f x
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_of_nonneg (regNorm_pos hε.1 w).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖ + 1)]
  linarith [regNorm_le hε.1 w, hε.2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of the regularized norm tends to that of the norm away from zero. -/
private lemma tendsto_regNormHessian (a b : E) {w : E} (hw : w ≠ 0) :
    Tendsto (fun ε => regNormHessian ε a b w) (𝓝[>] 0)
      (𝓝 (‖w‖⁻¹ * (⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ / ‖w‖ ^ 2))) := by
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 := tendsto_regNorm w
  have h2 := ((h1.inv₀ hw0).mul_const ⟪a, b⟫_ℝ).sub
    ((((h1.pow 3).inv₀ (pow_ne_zero 3 hw0)).const_mul ⟪w, a⟫_ℝ).mul_const ⟪w, b⟫_ℝ)
  have h3 : ‖w‖⁻¹ * ⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * (‖w‖ ^ 3)⁻¹ * ⟪w, b⟫_ℝ =
      ‖w‖⁻¹ * (⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ / ‖w‖ ^ 2) := by field_simp
  rwa [h3] at h2

/-- The integral with the second derivative of the regularized norm tends to the integral with the
second derivative of the norm. -/
private lemma tendsto_kernelIntegral_regNormHessian (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ))
    (x a b : E) :
    Tendsto (fun ε => kernelIntegral volume (regNormHessian ε a b) f x) (𝓝[>] 0)
      (𝓝 (kernelIntegral volume
        (fun w => ‖w‖⁻¹ * (⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ / ‖w‖ ^ 2)) f x)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hbd : Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * (2 * (‖a‖ * ‖b‖) * ‖w‖⁻¹) := by
    simpa only [mul_left_comm] using
      (integrable_weight_inv_norm hE).const_mul (2 * (‖a‖ * ‖b‖))
  have h0 : ∀ᵐ w : E, w ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  refine tendsto_kernelIntegral hbd ?_ ?_ (h0.mono fun w hw => tendsto_regNormHessian a b hw) f x
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (continuous_regNormHessian hε a b).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [h0] with w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (‖a‖ * ‖b‖) * ‖w‖⁻¹)]
    refine (abs_regNormHessian_le hε a b w).trans ?_
    gcongr
    exact norm_le_regNorm ε w

/-- The second derivative for the kernel `‖w‖` is the integral with the second derivative of the
norm. -/
lemma fderiv_fderiv_kernelIntegral_norm (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ))
    (x a b : E) :
    fderiv ℝ (fderiv ℝ (kernelIntegral volume (fun w => ‖w‖) f)) x a b =
      kernelIntegral volume
        (fun w => ‖w‖⁻¹ * (⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ / ‖w‖ ^ 2)) f x := by
  rw [fderiv_fderiv_kernelIntegral (integrable_weight_norm hE)]
  refine tendsto_nhds_unique (tendsto_kernelIntegral_regNorm hE (∂_{a} (∂_{b} f)) x)
    ((tendsto_kernelIntegral_regNormHessian hE f x a b).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (kernelIntegral_regNorm_lineDerivOp hE hε f x a b).symm

/-- The Laplacian of the integral with the kernel `‖w‖` is twice the Newton potential. -/
lemma laplacian_kernelIntegral_norm (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ)) (x : E) :
    Δ (kernelIntegral volume (fun w => ‖w‖) f) x =
      2 * kernelIntegral volume (fun w => ‖w‖⁻¹) f x := by
  set b := stdOrthonormalBasis ℝ E with hb
  rw [laplacian_kernelIntegral (integrable_weight_norm hE) b]
  simp only [← fderiv_fderiv_kernelIntegral (integrable_weight_norm hE),
    fderiv_fderiv_kernelIntegral_norm hE]
  have hle (i : Fin (Module.finrank ℝ E)) (w : E) :
      |‖w‖⁻¹ * (⟪b i, b i⟫_ℝ - ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ / ‖w‖ ^ 2)| ≤ |‖w‖⁻¹| := by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have h1 : ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ ≤ ‖w‖ ^ 2 := by
      have h2 := abs_real_inner_le_norm w (b i)
      rw [b.norm_eq_one, mul_one] at h2
      nlinarith [abs_mul_abs_self ⟪w, b i⟫_ℝ, abs_nonneg ⟪w, b i⟫_ℝ, norm_nonneg w]
    have h2 : 0 ≤ ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ / ‖w‖ ^ 2 := by
      have := mul_self_nonneg ⟪w, b i⟫_ℝ
      positivity
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, abs_le]
    exact ⟨by linarith [div_le_one_of_le₀ h1 (by positivity)], by linarith⟩
  have hint (i : Fin (Module.finrank ℝ E)) : Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ *
      (‖w‖⁻¹ * (⟪b i, b i⟫_ℝ - ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ / ‖w‖ ^ 2)) := by
    refine (integrable_weight_inv_norm hE).mono
      (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [norm_mul, norm_mul _ ‖w‖⁻¹]
    exact mul_le_mul_of_nonneg_left (hle i w) (norm_nonneg _)
  simp only [kernelIntegral]
  rw [← integral_finsetSum _ fun i _ => integrable_kernel_smul (hint i) f x, ← integral_const_mul]
  refine integral_congr_ae ?_
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with w hw
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 : ∑ i, ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w, ← b.sum_inner_mul_inner w w]
    simp only [real_inner_comm w]
  have h2 : ∑ i, (⟪b i, b i⟫_ℝ - ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ / ‖w‖ ^ 2) = 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, h1, div_self (pow_ne_zero 2 hw0)]
    simp [hE]
    norm_num
  simp only [smul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h2]
  ring

/-!

## D. The kernel `‖w‖⁻¹`

-/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the inverse of the regularized norm `N` is `-w / N³`. -/
private lemma hasFDerivAt_inv_regNorm {ε : ℝ} (hε : 0 < ε) (w : E) :
    HasFDerivAt (fun w => (regNorm ε w)⁻¹) (-((regNorm ε w) ^ 3)⁻¹ • innerSL ℝ w) w := by
  have hp := (regNorm_pos hε w).ne'
  refine ((hasDerivAt_inv hp).comp_hasFDerivAt w (hasFDerivAt_regNorm hε w)).congr_fderiv ?_
  ext m
  simp only [neg_smul, neg_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, neg_inj]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `-⟪w, a⟫ / N³`, where `N` is the regularized norm. This is the second
derivative of `1 / N`. -/
private lemma hasFDerivAt_fderiv_inv_regNorm {ε : ℝ} (hε : 0 < ε) (a w : E) :
    HasFDerivAt (fun w => -((regNorm ε w) ^ 3)⁻¹ * ⟪w, a⟫_ℝ)
      ((3 * ((regNorm ε w) ^ 5)⁻¹ * ⟪w, a⟫_ℝ) • innerSL ℝ w -
        ((regNorm ε w) ^ 3)⁻¹ • innerSL ℝ a) w := by
  have hp := (regNorm_pos hε w).ne'
  have h1 : HasFDerivAt (fun w : E => ⟪w, a⟫_ℝ) (innerSL ℝ a) w := by
    refine (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [real_inner_comm]
  have h2 := ((hasDerivAt_inv (pow_ne_zero 3 hp)).neg.comp_hasFDerivAt w
    ((hasFDerivAt_regNorm hε w).pow 3))
  refine (h2.mul h1).congr_fderiv ?_
  ext m
  simp only [Function.comp_apply, Pi.neg_apply, neg_smul, neg_neg, Nat.add_one_sub_one,
    nsmul_eq_mul, Nat.cast_ofNat, add_apply, neg_apply, smul_apply, coe_innerSL_apply, smul_eq_mul,
    sub_apply]
  field_simp
  ring

/-- The integral of `(1 + ‖z‖²)^(-5/2)` in three dimensions. -/
private lemma integral_regNorm_one (hE : Module.finrank ℝ E = 3) :
    ∫ z : E, ((regNorm 1 z) ^ 5)⁻¹ = 4 * Real.pi / 3 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hV : volume.real (Metric.ball (0 : E) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [hE]),
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), hE]
    norm_num [Nat.doubleFactorial]
    ring
  have hrad : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ((√(r ^ 2 + 1 ^ 2)) ^ 5)⁻¹ = 1 / 3 := by
    have hpos (r : ℝ) : 0 < √(r ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq (r : ℝ) : √(r ^ 2 + 1 ^ 2) ^ 2 = r ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), one_pow]
    have hd (r : ℝ) : HasDerivAt (fun r => (r * (√(r ^ 2 + 1 ^ 2))⁻¹) ^ 3 / 3)
        (r ^ 2 * ((√(r ^ 2 + 1 ^ 2)) ^ 5)⁻¹) r := by
      have h1 : HasDerivAt (fun r : ℝ => √(r ^ 2 + 1 ^ 2)) (r / √(r ^ 2 + 1 ^ 2)) r := by
        convert (((hasDerivAt_pow 2 r).add_const (1 ^ 2)).sqrt (by positivity)) using 1
        simp only [one_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring
      refine ((((hasDerivAt_id r).mul (h1.fun_inv (hpos r).ne')).pow 3).div_const 3).congr_deriv ?_
      have hp := (hpos r).ne'
      have h2 := hsq r
      simp only [id, Pi.mul_apply]
      set t := √(r ^ 2 + 1 ^ 2) with ht
      have h3 : 1 * t⁻¹ + r * (-(r / t) / t ^ 2) = (t ^ 3)⁻¹ := by
        field_simp
        linear_combination h2
      rw [h3]
      field_simp
      norm_num
      rw [div_pow]
      field_simp
    have hlim : Tendsto (fun r : ℝ => (r * (√(r ^ 2 + 1 ^ 2))⁻¹) ^ 3 / 3) atTop (𝓝 (1 / 3)) := by
      have h1 : Tendsto (fun r : ℝ => (√(1 + (r ^ 2)⁻¹))⁻¹) atTop (𝓝 1) := by
        have h2 := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_add 1
        simpa using (h2.sqrt).inv₀ (by simp)
      have h3 : Tendsto (fun r : ℝ => r * (√(r ^ 2 + 1 ^ 2))⁻¹) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        have h4 : r ^ 2 + 1 ^ 2 = r ^ 2 * (1 + (r ^ 2)⁻¹) := by field_simp
        rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le, mul_inv,
          mul_inv_cancel_left₀ hr.ne']
      simpa using (h3.pow 3).div_const 3
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) (fun r _ => by positivity) hlim]
    simp
  have h := integral_fun_norm_addHaar (volume : Measure E)
    fun r => ((√(r ^ 2 + 1 ^ 2)) ^ 5)⁻¹
  simp only [hE, Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, hV, hrad] at h
  simp only [regNorm]
  rw [h]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The first derivative of the inverse of the regularized norm. -/
private lemma fderiv_inv_regNorm {ε : ℝ} (hε : 0 < ε) (w a : E) :
    fderiv ℝ (fun w => (regNorm ε w)⁻¹) w a = -((regNorm ε w) ^ 3)⁻¹ * ⟪w, a⟫_ℝ := by
  rw [(hasFDerivAt_inv_regNorm hε w).fderiv]
  simp

/-- The second derivative of the inverse of the regularized norm, twice in the direction `a`. -/
private noncomputable def invRegNormHessian (ε : ℝ) (a w : E) : ℝ :=
  3 * ((regNorm ε w) ^ 5)⁻¹ * ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ - ((regNorm ε w) ^ 3)⁻¹ * ⟪a, a⟫_ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative in the direction `a` of the first derivative of the inverse of the regularized
norm. -/
private lemma fderiv_fderiv_inv_regNorm {ε : ℝ} (hε : 0 < ε) (a w : E) :
    fderiv ℝ (fun w => -((regNorm ε w) ^ 3)⁻¹ * ⟪w, a⟫_ℝ) w a = invRegNormHessian ε a w := by
  rw [(hasFDerivAt_fderiv_inv_regNorm hε a w).fderiv]
  simp [invRegNormHessian]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of the inverse of the regularized norm is bounded for a fixed
regularization. -/
private lemma abs_invRegNormHessian_le {ε : ℝ} (hε : 0 < ε) (a w : E) :
    |invRegNormHessian ε a w| ≤ 4 * (ε ^ 3)⁻¹ * ‖a‖ ^ 2 := by
  have hp := regNorm_pos hε w
  have h1 : ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ ≤ (regNorm ε w) ^ 2 * ‖a‖ ^ 2 := by
    calc ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ = |⟪w, a⟫_ℝ| * |⟪w, a⟫_ℝ| := (abs_mul_abs_self _).symm
      _ ≤ (‖w‖ * ‖a‖) * (‖w‖ * ‖a‖) := by gcongr <;> exact abs_real_inner_le_norm _ _
      _ = ‖w‖ ^ 2 * ‖a‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact norm_le_regNorm ε w
  have h2 : 3 * ((regNorm ε w) ^ 5)⁻¹ * ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ ≤
      3 * (((regNorm ε w) ^ 3)⁻¹ * ‖a‖ ^ 2) := by
    calc 3 * ((regNorm ε w) ^ 5)⁻¹ * ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ
        = 3 * ((regNorm ε w) ^ 5)⁻¹ * (⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ) := by ring
      _ ≤ 3 * ((regNorm ε w) ^ 5)⁻¹ * ((regNorm ε w) ^ 2 * ‖a‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  have h3 : 0 ≤ 3 * ((regNorm ε w) ^ 5)⁻¹ * ⟪w, a⟫_ℝ * ⟪w, a⟫_ℝ := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h4 : ((regNorm ε w) ^ 3)⁻¹ * ‖a‖ ^ 2 ≤ (ε ^ 3)⁻¹ * ‖a‖ ^ 2 := by
    gcongr
    exact le_regNorm ε w
  have h5 : 0 ≤ ((regNorm ε w) ^ 3)⁻¹ * ‖a‖ ^ 2 := by positivity
  rw [invRegNormHessian, real_inner_self_eq_norm_sq, abs_le]
  constructor <;> linarith

/-- The inverse of the regularized norm is integrable with a weight. -/
private lemma integrable_weight_inv_regNorm (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * (regNorm ε w)⁻¹ := by
  refine integrable_weight_of_le hE
    (by simpa using (continuous_inv_regNorm_pow hε 1).aestronglyMeasurable) (C := ε⁻¹) fun w => ?_
  rw [abs_of_pos (inv_pos.mpr (regNorm_pos hε w))]
  calc (regNorm ε w)⁻¹ ≤ ε⁻¹ := by gcongr; exact le_regNorm ε w
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg w])

/-- The first derivative of the inverse of the regularized norm is integrable with a weight. -/
private lemma integrable_weight_fderiv_inv_regNorm (hE : Module.finrank ℝ E = 3) {ε : ℝ}
    (hε : 0 < ε) (a : E) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * (-((regNorm ε w) ^ 3)⁻¹ * ⟪w, a⟫_ℝ) := by
  refine integrable_weight_of_le hE ((continuous_inv_regNorm_pow hε 3).neg.mul
    (by fun_prop : Continuous fun w : E => ⟪w, a⟫_ℝ)).aestronglyMeasurable
      (C := (ε ^ 3)⁻¹ * ‖a‖) fun w => ?_
  have hp := regNorm_pos hε w
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ((regNorm ε w) ^ 3)⁻¹)]
  calc ((regNorm ε w) ^ 3)⁻¹ * |⟪w, a⟫_ℝ| ≤ (ε ^ 3)⁻¹ * (‖w‖ * ‖a‖) := by
        gcongr
        · exact le_regNorm ε w
        · exact abs_real_inner_le_norm _ _
    _ ≤ (ε ^ 3)⁻¹ * ((1 + ‖w‖) * ‖a‖) := by gcongr; linarith
    _ = _ := by ring

/-- The second derivative of the inverse of the regularized norm is integrable with a weight. -/
private lemma integrable_weight_invRegNormHessian (hE : Module.finrank ℝ E = 3) {ε : ℝ}
    (hε : 0 < ε) (a : E) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * invRegNormHessian ε a w := by
  have hcont : Continuous (invRegNormHessian ε a) := by
    have h3 := continuous_inv_regNorm_pow (E := E) hε 3
    have h5 := continuous_inv_regNorm_pow (E := E) hε 5
    unfold invRegNormHessian
    fun_prop
  exact integrable_weight_of_le hE hcont.aestronglyMeasurable (C := 4 * (ε ^ 3)⁻¹ * ‖a‖ ^ 2)
    fun w => (abs_invRegNormHessian_le hε a w).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg w]))

/-- For the inverse of the regularized norm as kernel, two derivatives move from the Schwartz
function to the kernel. -/
private lemma kernelIntegral_inv_regNorm_lineDerivOp (hE : Module.finrank ℝ E = 3) {ε : ℝ}
    (hε : 0 < ε) (f : 𝓢(E, ℝ)) (x a : E) :
    kernelIntegral volume (fun w => (regNorm ε w)⁻¹) (∂_{a} (∂_{a} f)) x =
      kernelIntegral volume (invRegNormHessian ε a) f x := by
  have h := kernelIntegral_lineDerivOp_lineDerivOp (a := a) (b := a)
    (integrable_weight_inv_regNorm hE hε)
    (fun w => (hasFDerivAt_inv_regNorm hε w).differentiableAt)
    (by simpa only [fderiv_inv_regNorm hε] using integrable_weight_fderiv_inv_regNorm hE hε a)
    (fun w => by
      simpa only [fderiv_inv_regNorm hε] using
        (hasFDerivAt_fderiv_inv_regNorm hε a w).differentiableAt)
    (by simpa only [fderiv_inv_regNorm hε, fderiv_fderiv_inv_regNorm hε] using
      integrable_weight_invRegNormHessian hE hε a) f x
  simpa only [fderiv_inv_regNorm hε, fderiv_fderiv_inv_regNorm hε] using h

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of `(‖w‖² + ε²)^(-1/2)` in three dimensions is `-3 ε² (‖w‖² + ε²)^(-5/2)`. -/
private lemma sum_invRegNormHessian (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε) (w : E) :
    ∑ i, invRegNormHessian ε (stdOrthonormalBasis ℝ E i) w =
      -3 * (ε ^ 2 * ((regNorm ε w) ^ 5)⁻¹) := by
  set b := stdOrthonormalBasis ℝ E
  have h1 : ∑ i, ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w, ← b.sum_inner_mul_inner w w]
    simp only [real_inner_comm w]
  have h2 : ∑ i, invRegNormHessian ε (b i) w =
      3 * ((regNorm ε w) ^ 5)⁻¹ * ‖w‖ ^ 2 - 3 * ((regNorm ε w) ^ 3)⁻¹ := by
    simp only [invRegNormHessian]
    rw [Finset.sum_sub_distrib, ← h1, Finset.mul_sum]
    simp [hE, mul_assoc]
  have hp := (regNorm_pos hε w).ne'
  have h3 : ‖w‖ ^ 2 = (regNorm ε w) ^ 2 - ε ^ 2 := by rw [regNorm_sq]; ring
  rw [h2, h3]
  field_simp
  ring

/-- The substitution `w = ε z` in the integral of a function with the approximate identity
`ε² (‖w‖² + ε²)^(-5/2)`. -/
private lemma integral_regNorm_scaling (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε)
    (f : E → ℝ) (x : E) :
    ∫ w, ε ^ 2 * ((regNorm ε w) ^ 5)⁻¹ * f (x - w) =
      ∫ z, ((regNorm 1 z) ^ 5)⁻¹ * f (x - ε • z) := by
  have hsc := Measure.integral_comp_smul (volume : Measure E)
    (fun w => ε ^ 2 * ((regNorm ε w) ^ 5)⁻¹ * f (x - w)) ε
  rw [hE, abs_of_pos (by positivity), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at hsc
  rw [← hsc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hr : regNorm ε (ε • z) = ε * regNorm 1 z := by
    rw [regNorm, regNorm, norm_smul, Real.norm_of_nonneg hε.le,
      show (ε * ‖z‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖z‖ ^ 2 + 1 ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have hp := (regNorm_pos one_pos z).ne'
  simp only [hr]
  field_simp

/-- The Laplacian of the potential with the regularized kernel `(‖w‖² + ε²)^(-1/2)` is an average of
the Schwartz function over distances of order `ε`. -/
private lemma sum_kernelIntegral_inv_regNorm (hE : Module.finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε)
    (f : 𝓢(E, ℝ)) (x : E) :
    ∑ i, kernelIntegral volume (fun w => (regNorm ε w)⁻¹)
        (∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E i} f)) x =
      -3 * ∫ z, ((regNorm 1 z) ^ 5)⁻¹ * f (x - ε • z) := by
  simp only [kernelIntegral_inv_regNorm_lineDerivOp hE hε]
  simp only [kernelIntegral]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_kernel_smul (integrable_weight_invRegNormHessian hE hε _) f x]
  simp only [← Finset.sum_smul, sum_invRegNormHessian hE hε]
  simp only [smul_eq_mul, mul_assoc (-3 : ℝ)]
  rw [integral_const_mul, integral_regNorm_scaling hE hε]

/-- The integral with the inverse of the regularized norm tends to the Newton potential. -/
private lemma tendsto_kernelIntegral_inv_regNorm (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ))
    (x : E) :
    Tendsto (fun ε => kernelIntegral volume (fun w => (regNorm ε w)⁻¹) f x) (𝓝[>] 0)
      (𝓝 (kernelIntegral volume (fun w => ‖w‖⁻¹) f x)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 : ∀ᵐ w : E, w ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  refine tendsto_kernelIntegral (integrable_weight_inv_norm hE) ?_ ?_
    (h0.mono fun w hw => (tendsto_regNorm w).inv₀ (norm_ne_zero_iff.mpr hw)) f x
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using (continuous_inv_regNorm_pow hε 1).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [h0] with w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [Real.norm_of_nonneg (inv_pos.mpr (regNorm_pos hε w)).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹)]
    gcongr
    exact norm_le_regNorm ε w

/-- The averages of a Schwartz function with the weight `(1 + ‖z‖²)^(-5/2)` over distances of order
`ε` tend to the value of the function times the integral of the weight. -/
private lemma tendsto_integral_regNorm_one_mul (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ))
    (x : E) :
    Tendsto (fun ε : ℝ => ∫ z, ((regNorm 1 z) ^ 5)⁻¹ * f (x - ε • z)) (𝓝[>] 0)
      (𝓝 (4 * Real.pi / 3 * f x)) := by
  obtain ⟨C, hC, hb⟩ := f.exists_norm_comp_sub_le 0
  have hfC (y : E) : ‖f y‖ ≤ C := by simpa using hb y 0
  have hi : Integrable fun z : E => ((regNorm 1 z) ^ 5)⁻¹ :=
    Integrable.of_integral_ne_zero (by rw [integral_regNorm_one hE]; positivity)
  rw [← integral_regNorm_one hE, ← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ((regNorm 1 z) ^ 5)⁻¹ * C) ?_ ?_ (hi.mul_const C) ?_
  · exact Eventually.of_forall fun ε => ((continuous_inv_regNorm_pow one_pos 5).mul
      (f.continuous.comp (by fun_prop : Continuous fun z : E => x - ε • z))).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_
    have hp := regNorm_pos one_pos z
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((regNorm 1 z) ^ 5)⁻¹)]
    gcongr
    exact hfC _
  · refine Eventually.of_forall fun z => Tendsto.const_mul _ ?_
    have h1 : Continuous fun ε : ℝ => f (x - ε • z) := f.continuous.comp (by fun_prop)
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The Newton potential satisfies the Poisson equation. -/
lemma laplacian_kernelIntegral_inv_norm (hE : Module.finrank ℝ E = 3) (f : 𝓢(E, ℝ)) (x : E) :
    Δ (kernelIntegral volume (fun w => ‖w‖⁻¹) f) x = -(4 * Real.pi) * f x := by
  rw [laplacian_kernelIntegral (integrable_weight_inv_norm hE) (stdOrthonormalBasis ℝ E)]
  have h := tendsto_nhds_unique
    (tendsto_finsetSum _ fun i _ => tendsto_kernelIntegral_inv_regNorm hE
      (∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E i} f)) x)
    (((tendsto_integral_regNorm_one_mul hE f x).const_mul (-3)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (sum_kernelIntegral_inv_regNorm hE hε f x).symm))
  rw [h]
  ring

/-- The kernel `‖w‖⁻¹` satisfies the condition for the results on `kernelIntegral`. -/
lemma integrable_weight_mul_inv_norm (hE : Module.finrank ℝ E = 3) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * ‖w‖⁻¹ :=
  integrable_weight_inv_norm hE

/-- The kernel `‖w‖` satisfies the condition for the results on `kernelIntegral`. -/
lemma integrable_weight_mul_norm (hE : Module.finrank ℝ E = 3) :
    Integrable fun w : E => ((1 + ‖w‖) ^ 5)⁻¹ * ‖w‖ :=
  integrable_weight_norm hE

end ThreeDimensional

end SchwartzMap
