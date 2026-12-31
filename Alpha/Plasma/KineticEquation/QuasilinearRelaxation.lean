/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.KineticEquation.QuasilinearDiffusion
public import Mathlib.Analysis.SpecialFunctions.Exp
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The quasilinear plateau and the energy of the waves

Diffusion by waves flattens the distribution of the resonant particles.

## i. Overview

Quasilinear diffusion reduces the integral of a convex function `G(f)` of the distribution. If `G`
is strictly convex, then the rate of change is zero exactly if `∂f/∂v` is zero wherever the
diffusion coefficient `𝒟` is positive. The distribution is then constant on each interval with
`𝒟 > 0`, and this is the plateau.

If `𝒟 ≥ d > 0` on the complete interval from `a` to `b` with zero flux at the ends, then the
distribution tends to its mean value `f̄`,

`∫ (f - f̄)² dv ≤ exp (-2 d t / (b - a)²) ∫ (f(0) - f̄)² dv`.

The coefficient is proportional to the spectrum of the waves. Let `P(t, v)` be the momentum density
of the waves with the phase velocity `ω / k = v`. These waves exchange momentum only with the
particles of velocity `v`. Emission and diffusion have the same weight `β(v)`,

`∂f/∂t = ∂/∂v (β P ∂f/∂v)`, `∂P/∂t = m β P ∂f/∂v`.

The wave energy density is `v P`, since the ratio of energy to momentum of a wave is `ω / k`. The
sums of the momentum and of the energy of particles and waves are then constant. Here `P` includes
the momentum of the oscillation of the nonresonant particles. In addition `f - (∂P/∂v) / m` is
constant at each velocity.

## ii. Key results

- `Plasma.IsQuasilinearDiffusion.dissipation_eq_zero_iff` : The case of zero dissipation.
- `Plasma.IsQuasilinearDiffusion.eq_of_dissipation_eq_zero` : The plateau.
- `Plasma.IsQuasilinearDiffusion.integral_sq_sub_mean_le` : The decay to the mean value.
- `Plasma.IsQuasilinearSystem` : The equations for particles and waves.
- `Plasma.IsQuasilinearSystem.momentum_eq`, `Plasma.IsQuasilinearSystem.energy_eq` : The
  conservation of momentum and energy.
- `Plasma.IsQuasilinearSystem.sub_deriv_eq` : The pointwise invariant.

## iii. Table of contents

- A. Zero dissipation
- B. The decay to the mean value
- C. Particles and waves

## iv. References

* A. A. Vedenov, E. P. Velikhov and R. Z. Sagdeev, Quasilinear theory of plasma oscillations.
  [ref: vedenov_etal_1962]
* W. E. Drummond and D. Pines, Nonlinear stability of plasma oscillations.
  [ref: drummond_pines_1962]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-- A function with derivative zero at all times `t ≥ 0` has the same value at these times. -/
private lemma eq_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → HasDerivAt g 0 t) {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') : g t = g t' := by
  have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs => (hg s hs).hasDerivWithinAt) (fun s _ => by simp) (mem_Ici.mpr ht')
      (mem_Ici.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  exact h1

namespace IsQuasilinearDiffusion

variable {𝒟 f : ℝ → ℝ → ℝ} {a b : ℝ} {G : ℝ → ℝ}

/-!

## A. Zero dissipation

-/

/-- The distribution at a given time has two continuous derivatives. -/
private lemma contDiff_line (h : IsQuasilinearDiffusion 𝒟 f a b) (t : ℝ) : ContDiff ℝ 2 (f t) :=
  h.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun v : ℝ => (t, v))

/-- The coefficient at a given time is continuous. -/
private lemma continuous_coefficient_line (h : IsQuasilinearDiffusion 𝒟 f a b) (t : ℝ) :
    Continuous (𝒟 t) :=
  h.contDiff_coefficient.continuous.comp (by fun_prop : Continuous fun v : ℝ => (t, v))

/-- For a function `G` with positive second derivative the dissipation `∫ G''(f) 𝒟 (∂f/∂v)² dv` is
zero if and only if the distribution has zero slope wherever the diffusion coefficient is not
zero. -/
lemma dissipation_eq_zero_iff (h : IsQuasilinearDiffusion 𝒟 f a b) (hab : a < b)
    (hG : ContDiff ℝ 2 G) (hG' : ∀ y, 0 < deriv (deriv G) y) {t : ℝ}
    (h𝒟 : ∀ v, 0 ≤ 𝒟 t v) :
    ∫ v in a..b, deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2) = 0 ↔
      ∀ v ∈ Icc a b, 𝒟 t v ≠ 0 → deriv (f t) v = 0 := by
  have hcont : Continuous fun v => deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2) := by
    have h1 : Continuous (deriv (deriv G)) :=
      (ContDiff.deriv' (n := 1) (by rw [one_add_one_eq_two]; exact hG)).continuous_deriv le_rfl
    exact (h1.comp (h.contDiff_line t).continuous).mul ((h.continuous_coefficient_line t).mul
      (((h.contDiff_line t).continuous_deriv one_le_two).pow 2))
  have hnonneg (v : ℝ) : 0 ≤ deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2) :=
    mul_nonneg (hG' _).le (mul_nonneg (h𝒟 v) (sq_nonneg _))
  constructor
  · intro h0 v hv hD
    by_contra hne
    have hpos : 0 < deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2) :=
      mul_pos (hG' _) (mul_pos (lt_of_le_of_ne (h𝒟 v) hD.symm) (by positivity))
    exact (intervalIntegral.integral_pos hab hcont.continuousOn (fun v _ => hnonneg v)
      ⟨v, hv, hpos⟩).ne' h0
  · intro h0
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hab.le] at hv
    by_cases hD : 𝒟 t v = 0
    · simp [hD]
    · simp [h0 v hv hD]

/-- If the dissipation is zero, then the distribution is constant on each interval with a positive
diffusion coefficient. -/
lemma eq_of_dissipation_eq_zero (h : IsQuasilinearDiffusion 𝒟 f a b) (hab : a < b)
    (hG : ContDiff ℝ 2 G) (hG' : ∀ y, 0 < deriv (deriv G) y) {t : ℝ} (h𝒟 : ∀ v, 0 ≤ 𝒟 t v)
    (h0 : ∫ v in a..b, deriv (deriv G) (f t v) * (𝒟 t v * deriv (f t) v ^ 2) = 0) {c d : ℝ}
    (hcd : Icc c d ⊆ Icc a b) (hpos : ∀ v ∈ Ioo c d, 𝒟 t v ≠ 0) {v v' : ℝ} (hv : v ∈ Icc c d)
    (hv' : v' ∈ Icc c d) : f t v = f t v' := by
  have h1 := (h.dissipation_eq_zero_iff hab hG hG' h𝒟).mp h0
  have h2 : ∀ x ∈ interior (Icc c d), deriv (f t) x = 0 := fun x hx => by
    rw [interior_Icc] at hx
    exact h1 x (hcd (Ioo_subset_Icc_self hx)) (hpos x hx)
  have hdiff : DifferentiableOn ℝ (f t) (interior (Icc c d)) :=
    ((h.contDiff_line t).differentiable two_ne_zero).differentiableOn
  have hc := (h.contDiff_line t).continuous.continuousOn (s := Icc c d)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc c d) hc hdiff fun x hx => (h2 x hx).ge
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc c d) hc hdiff fun x hx => (h2 x hx).le
  rcases le_total v v' with hle | hle
  · exact le_antisymm (hm hv hv' hle) (ha hv hv' hle)
  · exact le_antisymm (ha hv' hv hle) (hm hv' hv hle)

/-!

## B. The decay to the mean value

-/

/-- The number of particles in the interval is constant. -/
lemma integral_eq (h : IsQuasilinearDiffusion 𝒟 f a b) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    ∫ v in a..b, f t v = ∫ v in a..b, f t' v := by
  refine eq_of_hasDerivAt_zero (g := fun t => ∫ v in a..b, f t v) (fun t ht => ?_) ht ht'
  have h2 := h.hasDerivAt_integral_comp (G := fun y => y) contDiff_id ht
  simpa using h2

/-- The integral of the square of a function minus a constant. -/
private lemma integral_sq_sub_const {g : ℝ → ℝ} (hg : Continuous g) (c a b : ℝ) :
    ∫ v in a..b, (g v - c) ^ 2 =
      (∫ v in a..b, g v ^ 2) - 2 * c * (∫ v in a..b, g v) + c ^ 2 * (b - a) := by
  have h1 : IntervalIntegrable (fun v => g v ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun v => 2 * c * g v) volume a b :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have h3 (v : ℝ) : (g v - c) ^ 2 = (g v ^ 2 - 2 * c * g v) + c ^ 2 := by ring
  simp only [h3]
  rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The mean square distance from the value at the left end is bounded by the integral of the square
of the derivative. -/
private lemma integral_sq_sub_left_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hab : a < b) :
    ∫ v in a..b, (g v - g a) ^ 2 ≤ (b - a) ^ 2 * ∫ v in a..b, deriv g v ^ 2 := by
  have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  set I := ∫ v in a..b, |deriv g v| with hI
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hcs : I ^ 2 ≤ (b - a) * ∫ v in a..b, deriv g v ^ 2 := by
    have h1 : 0 ≤ ∫ v in a..b, (|deriv g v| - I / (b - a)) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun v _ => sq_nonneg _
    have h2 := integral_sq_sub_const hd.abs (I / (b - a)) a b
    simp only [sq_abs] at h2
    rw [h2] at h1
    have h4 : (∫ v in a..b, deriv g v ^ 2) - 2 * (I / (b - a)) * I + (I / (b - a)) ^ 2 * (b - a) =
        (∫ v in a..b, deriv g v ^ 2) - I ^ 2 / (b - a) := by
      field_simp
      ring
    rw [h4, sub_nonneg, div_le_iff₀ hlen] at h1
    linarith
  have hpt : ∀ v ∈ Icc a b, (g v - g a) ^ 2 ≤ I ^ 2 := fun v hv => by
    have h1 : g v - g a = ∫ x in a..v, deriv g x :=
      (intervalIntegral.integral_deriv_eq_sub (fun x _ => hg.differentiable one_ne_zero x)
        (hd.intervalIntegrable _ _)).symm
    rw [h1]
    refine sq_le_sq' ?_ ?_
    · have h2 := (abs_le.mp ((intervalIntegral.abs_integral_le_integral_abs hv.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
          (Filter.Eventually.of_forall fun x => abs_nonneg (deriv g x))
            (hd.abs.intervalIntegrable (μ := volume) _ _)))).1
      exact h2
    · exact (abs_le.mp ((intervalIntegral.abs_integral_le_integral_abs hv.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
          (Filter.Eventually.of_forall fun x => abs_nonneg (deriv g x))
            (hd.abs.intervalIntegrable (μ := volume) _ _)))).2
  calc ∫ v in a..b, (g v - g a) ^ 2 ≤ ∫ _ in a..b, I ^ 2 :=
        intervalIntegral.integral_mono_on hab.le
          (((hg.continuous.sub continuous_const).pow 2).intervalIntegrable _ _)
            intervalIntegrable_const hpt
    _ = (b - a) * I ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (b - a) * ((b - a) * ∫ v in a..b, deriv g v ^ 2) := by gcongr
    _ = _ := by ring

/-- The mean square distance from the mean value is bounded by the integral of the square of the
derivative. -/
private lemma integral_sq_sub_mean_le_integral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hab : a < b) : ∫ v in a..b, (g v - (∫ x in a..b, g x) / (b - a)) ^ 2 ≤
      (b - a) ^ 2 * ∫ v in a..b, deriv g v ^ 2 := by
  refine le_trans ?_ (integral_sq_sub_left_le hg hab)
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [integral_sq_sub_const hg.continuous, integral_sq_sub_const hg.continuous, ← sub_nonneg]
  have h : (∫ v in a..b, g v ^ 2) - 2 * g a * (∫ v in a..b, g v) + g a ^ 2 * (b - a) -
      ((∫ v in a..b, g v ^ 2) - 2 * ((∫ v in a..b, g v) / (b - a)) * (∫ v in a..b, g v) +
        ((∫ v in a..b, g v) / (b - a)) ^ 2 * (b - a)) =
      ((∫ v in a..b, g v) / (b - a) - g a) ^ 2 * (b - a) := by
    field_simp
    ring
  rw [h]
  exact mul_nonneg (sq_nonneg _) (sub_pos.mpr hab).le

/-- The rate of change of the mean square deviation of the distribution from a constant. -/
private lemma hasDerivAt_integral_sq_sub_const (h : IsQuasilinearDiffusion 𝒟 f a b) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt (fun t => ∫ v in a..b, (f t v - c) ^ 2)
      (-∫ v in a..b, 2 * (𝒟 t v * deriv (f t) v ^ 2)) t := by
  have h1 := h.hasDerivAt_integral_comp (G := fun y => (y - c) ^ 2) (by fun_prop) ht
  have h2 (y : ℝ) : HasDerivAt (fun y : ℝ => y - c) 1 y := (hasDerivAt_id y).sub_const c
  have h3 : deriv (fun y : ℝ => (y - c) ^ 2) = fun y => 2 * (y - c) := by
    funext y
    rw [(HasDerivAt.fun_pow (h2 y) 2).deriv]
    simp
  have h4 (y : ℝ) : deriv (fun y : ℝ => 2 * (y - c)) y = 2 := by
    rw [((h2 y).const_mul 2).deriv, mul_one]
  simpa only [h3, h4] using h1

/-- If the diffusion coefficient is at least `d` on the interval, then the mean square deviation of
the distribution from its mean value decays exponentially. -/
lemma integral_sq_sub_mean_le (h : IsQuasilinearDiffusion 𝒟 f a b) (hab : a < b) {d : ℝ}
    (hd : 0 ≤ d) (h𝒟 : ∀ t, 0 ≤ t → ∀ v ∈ Icc a b, d ≤ 𝒟 t v) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v in a..b, (f t v - (∫ x in a..b, f 0 x) / (b - a)) ^ 2 ≤
      Real.exp (-(2 * d / (b - a) ^ 2 * t)) *
        ∫ v in a..b, (f 0 v - (∫ x in a..b, f 0 x) / (b - a)) ^ 2 := by
  set c := (∫ x in a..b, f 0 x) / (b - a) with hc
  set V : ℝ → ℝ := fun t => ∫ v in a..b, (f t v - c) ^ 2 with hV
  set r := 2 * d / (b - a) ^ 2 with hr
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hVd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt V (-∫ v in a..b, 2 * (𝒟 t v * deriv (f t) v ^ 2))
      t := hasDerivAt_integral_sq_sub_const h c ht
  have hbound (t : ℝ) (ht : 0 ≤ t) : -∫ v in a..b, 2 * (𝒟 t v * deriv (f t) v ^ 2) ≤
      -(r * V t) := by
    have hdc : Continuous (deriv (f t)) := (h.contDiff_line t).continuous_deriv one_le_two
    have h1 := integral_sq_sub_mean_le_integral_deriv ((h.contDiff_line t).of_le one_le_two) hab
    rw [h.integral_eq ht le_rfl] at h1
    have h2 : ∫ v in a..b, 2 * d * deriv (f t) v ^ 2 ≤
        ∫ v in a..b, 2 * (𝒟 t v * deriv (f t) v ^ 2) := by
      refine intervalIntegral.integral_mono_on hab.le
        ((continuous_const.mul (hdc.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul ((h.continuous_coefficient_line t).mul
          (hdc.pow 2))).intervalIntegrable _ _) fun v hv => ?_
      nlinarith [mul_le_mul_of_nonneg_right (h𝒟 t ht v hv) (sq_nonneg (deriv (f t) v))]
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : r * V t ≤ 2 * d * ∫ v in a..b, deriv (f t) v ^ 2 := by
      calc r * V t ≤ r * ((b - a) ^ 2 * ∫ v in a..b, deriv (f t) v ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by
            rw [hr]
            field_simp
    linarith
  have hanti : AntitoneOn (fun t => Real.exp (r * t) * V t) (Ici 0) := by
    have h1 (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => Real.exp (r * t) * V t)
        (Real.exp (r * t) * r * V t +
          Real.exp (r * t) * -∫ v in a..b, 2 * (𝒟 t v * deriv (f t) v ^ 2)) t := by
      have h2 : HasDerivAt (fun t => r * t) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      exact h2.exp.fun_mul (hVd t ht)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(h1 t ht0).deriv]
    nlinarith [mul_le_mul_of_nonneg_left (hbound t ht0) (Real.exp_pos (r * t)).le]
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h1
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

end IsQuasilinearDiffusion

/-!

## C. Particles and waves

-/

/-- The quasilinear equations for the distribution `f` of particles of mass `m` and the momentum
density `P` of the waves. Both are functions of time and velocity, and for the waves the velocity is
the phase velocity. The interaction has the weight `β`. The equations hold for the times `t ≥ 0`. -/
structure IsQuasilinearSystem (m : ℝ) (β : ℝ → ℝ) (P f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The particles diffuse with the coefficient `β P`. -/
  diffusion : IsQuasilinearDiffusion (fun t v => β v * P t v) f a b
  /-- The momentum density of the waves has two continuous derivatives. -/
  contDiff_wave : ContDiff ℝ 2 (Function.uncurry P)
  /-- The growth or damping of the waves by the resonant particles. -/
  wave_equation : ∀ t, 0 ≤ t → ∀ v ∈ Set.uIcc a b,
    deriv (fun t => P t v) t = m * (β v * P t v * deriv (f t) v)

namespace IsQuasilinearSystem

variable {m : ℝ} {β : ℝ → ℝ} {P f : ℝ → ℝ → ℝ} {a b : ℝ}

/-- The derivative with respect to time of an integral over the velocity. -/
private lemma hasDerivAt_integral_time {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (a b t : ℝ) : HasDerivAt (fun t => ∫ v in a..b, F t v)
      (∫ v in a..b, deriv (fun t => F t v) t) t := by
  have h2 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := a)
    (b := b) (f := F) (x₀ := t) Filter.univ_mem hF.contDiffOn).hasDerivAt
  refine h2.congr_deriv ?_
  have h3 (v : ℝ) : HasDerivAt (fun t => F t v) (deriv (fun t => F t v) t) t :=
    (hasDerivAt_fst_of_uncurry (hF.differentiable one_ne_zero) t v).differentiableAt.hasDerivAt
  have hft := contDiff_deriv_fst (n := 0) (by rw [zero_add]; exact hF)
  have h4 : Continuous fun v => fderiv ℝ (fun t => F t v) t := by
    have h5 : (fun v => fderiv ℝ (fun t => F t v) t) = fun v =>
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t => F t v) t) :=
      funext fun v => (h3 v).hasFDerivAt.fderiv
    rw [h5]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      (hft.continuous.comp (by fun_prop : Continuous fun v : ℝ => (t, v)))
  rw [ContinuousLinearMap.intervalIntegral_apply (h4.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun v _ => (h3 v).hasFDerivAt.fderiv ▸ by simp

/-- For each function `g` of the velocity the sum of `∫ m g f dv` for the particles and
`∫ g' P dv` for the waves is constant. -/
lemma integral_add_eq (h : IsQuasilinearSystem m β P f a b) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
      (∫ v in a..b, m * g v * f t v) + ∫ v in a..b, deriv g v * P t v =
      (∫ v in a..b, m * g v * f t' v) + ∫ v in a..b, deriv g v * P t' v := by
  have hgd (v : ℝ) : HasDerivAt g (deriv g v) v := (hg.differentiable two_ne_zero v).hasDerivAt
  have hg1 : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (by rw [one_add_one_eq_two]; exact hg)
  have hf := h.diffusion.contDiff
  have hzero (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => (∫ v in a..b, m * g v * f t v) +
      ∫ v in a..b, deriv g v * P t v) 0 t := by
    have h1 := hasDerivAt_integral_time (F := fun t v => m * g v * f t v)
      ((contDiff_const.mul ((hg.of_le one_le_two).comp contDiff_snd)).mul (hf.of_le one_le_two))
      a b t
    have h2 := hasDerivAt_integral_time (F := fun t v => deriv g v * P t v)
      ((hg1.comp contDiff_snd).mul (h.contDiff_wave.of_le one_le_two)) a b t
    refine (h1.fun_add h2).congr_deriv ?_
    have hfv := contDiff_deriv_snd (n := 1) (by rw [one_add_one_eq_two]; exact hf)
    have hflux : ContDiff ℝ 1 fun v => β v * P t v * deriv (f t) v :=
      (h.diffusion.contDiff_coefficient.mul hfv).comp
        (by fun_prop : ContDiff ℝ 1 fun v : ℝ => (t, v))
    have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun v _ => hgd v) (fun v _ => (hflux.differentiable one_ne_zero v).hasDerivAt)
      (hg1.continuous.intervalIntegrable _ _)
      ((hflux.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [h.diffusion.flux_left t ht, h.diffusion.flux_right t ht, mul_zero, mul_zero, sub_zero,
      zero_sub] at h3
    have h4 : ∫ v in a..b, deriv (fun t => m * g v * f t v) t =
        m * ∫ v in a..b, g v * deriv (fun v => β v * P t v * deriv (f t) v) v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [deriv_const_mul_field, h.diffusion.equation t ht v hv, mul_assoc]
    have h5 : ∫ v in a..b, deriv (fun t => deriv g v * P t v) t =
        m * ∫ v in a..b, deriv g v * (β v * P t v * deriv (f t) v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [deriv_const_mul_field, h.wave_equation t ht v hv]
      ring
    rw [h4, h5, h3]
    ring
  exact eq_of_hasDerivAt_zero hzero ht ht'

/-- The sum of the momentum of the particles and the momentum of the waves is constant. -/
lemma momentum_eq (h : IsQuasilinearSystem m β P f a b) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    (∫ v in a..b, m * v * f t v) + ∫ v in a..b, P t v =
      (∫ v in a..b, m * v * f t' v) + ∫ v in a..b, P t' v := by
  simpa using h.integral_add_eq (g := fun v => v) contDiff_id ht ht'

/-- The sum of the kinetic energy of the particles and the energy of the waves is constant. The
energy density of the waves is the product of the phase velocity and the momentum density. -/
lemma energy_eq (h : IsQuasilinearSystem m β P f a b) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    (∫ v in a..b, m * (v ^ 2 / 2) * f t v) + ∫ v in a..b, v * P t v =
      (∫ v in a..b, m * (v ^ 2 / 2) * f t' v) + ∫ v in a..b, v * P t' v := by
  have h1 (v : ℝ) : deriv (fun v : ℝ => v ^ 2 / 2) v = v := by
    rw [((hasDerivAt_pow 2 v).div_const 2).deriv]
    simp
  have h2 := h.integral_add_eq (g := fun v => v ^ 2 / 2) (by fun_prop) ht ht'
  simp only [h1] at h2
  exact h2

/-- The difference of the distribution and `(∂P/∂v) / m` is constant in time at each velocity in the
interval. The change of the wave spectrum thus follows from the change of the distribution. -/
lemma sub_deriv_eq (h : IsQuasilinearSystem m β P f a b) (hm : m ≠ 0) {v : ℝ} (hv : v ∈ Set.Ioo a b)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    f t v - deriv (P t) v / m = f t' v - deriv (P t') v / m := by
  have hzero (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => f t v - deriv (P t) v / m) 0 t := by
    have h1 := (hasDerivAt_fst_of_uncurry (h.diffusion.contDiff.differentiable two_ne_zero)
      t v).differentiableAt.hasDerivAt
    have hPv := contDiff_deriv_snd (n := 1) (by rw [one_add_one_eq_two]; exact h.contDiff_wave)
    have h2 := (hasDerivAt_fst_of_uncurry (hPv.differentiable one_ne_zero)
      t v).differentiableAt.hasDerivAt
    refine (h1.fun_sub (h2.div_const m)).congr_deriv ?_
    have hsub : Set.Ioo a b ⊆ Set.uIcc a b := Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc
    have h3 : (fun v => deriv (fun t => P t v) t) =ᶠ[nhds v]
        fun v => m * (β v * P t v * deriv (f t) v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw using h.wave_equation t ht w (hsub hw)
    rw [deriv_deriv_comm_of_contDiff h.contDiff_wave, h.diffusion.equation t ht v (hsub hv),
      h3.deriv_eq, deriv_const_mul_field]
    field_simp
    ring
  exact eq_of_hasDerivAt_zero hzero ht ht'

end IsQuasilinearSystem

end Plasma
