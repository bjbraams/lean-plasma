/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-!

# Phase mixing in several dimensions

The decay of density perturbations of free particles in a periodic box.

## i. Overview

Particles without forces move with constant velocity in a periodic box with the edge length `L`. The
number `d` of dimensions is arbitrary. Positions are given in units of `L`, so that they are points
of a torus, and the velocity `v` is a vector of a Euclidean space. The distribution function at time
`t` is `f (x - v t / L, v)` if it was `f (x, v)` initially.

The Fourier coefficient of the density with the wavevector `2 π n / L`, for a vector `n` of
integers, is at time `t` the Fourier transform with respect to the velocity of the same coefficient
of the initial distribution function, at the frequency `t n / L`. It tends to zero for `n ≠ 0`. If
the coefficient of the initial distribution function has `N` integrable derivatives with respect to
the velocity, then it decays at least as fast as `t^(-N)`. The norms of the distribution function on
phase space do not change.

## ii. Key results

- `KineticTheory.torusStreaming` : The distribution function of free particles.
- `KineticTheory.mFourierCoeff_density_torusStreaming` : The Fourier coefficients of the density.
- `KineticTheory.tendsto_mFourierCoeff_density_torusStreaming` : Phase mixing.
- `KineticTheory.norm_mFourierCoeff_density_torusStreaming_le` : The rate of decay for smooth
  functions.
- `KineticTheory.eLpNorm_torusStreaming` : The conservation of the norms on phase space.

## iii. Table of contents

- A. Free streaming
- B. The Fourier coefficients of the density
- C. Phase mixing
- D. Conservation of norms

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace KineticTheory

open Filter FourierTransform MeasureTheory Topology UnitAddTorus

open scoped Real

variable {d : Type*} [Fintype d] {L : ℝ}

/-- The product measure on the torus with the total volume one. -/
noncomputable def torusMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The total volume of the torus is one. -/
instance : IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure
  infer_instance

/-- The measure on the torus is invariant under translations. -/
instance : (torusMeasure d).IsAddHaarMeasure := by
  unfold torusMeasure
  infer_instance

/-!

## A. Free streaming

-/

/-- The displacement `v t / L` of a particle with the velocity `v` on the torus. -/
noncomputable def torusDisplacement (L t : ℝ) (v : EuclideanSpace ℝ d) : UnitAddTorus d :=
  fun i => ((v i * t / L : ℝ) : UnitAddCircle)

omit [Fintype d] in
/-- The displacement depends continuously on the velocity. -/
lemma continuous_torusDisplacement (L t : ℝ) :
    Continuous (torusDisplacement (d := d) L t) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (by fun_prop)

/-- The distribution function at time `t` of free particles in a periodic box with the edge length
`L`, for the initial distribution function `f`. -/
noncomputable def torusStreaming (L : ℝ) (f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ) (t : ℝ)
    (z : UnitAddTorus d × EuclideanSpace ℝ d) : ℂ :=
  f (z.1 - torusDisplacement L t z.2, z.2)

omit [Fintype d] in
/-- Free streaming does not change the distribution function at the initial time. -/
@[simp]
lemma torusStreaming_zero (f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ) :
    torusStreaming L f 0 = f := by
  funext z
  have h : torusDisplacement L 0 z.2 = 0 := by
    funext i
    simp [torusDisplacement]
  simp [torusStreaming, h]

omit [Fintype d] in
/-- Free streaming for the time `t₁` and then `t₂` is free streaming for the time `t₁ + t₂`. -/
lemma torusStreaming_torusStreaming (f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ) (t₁ t₂ : ℝ) :
    torusStreaming L (torusStreaming L f t₁) t₂ = torusStreaming L f (t₁ + t₂) := by
  funext z
  have h : torusDisplacement L (t₁ + t₂) z.2 =
      torusDisplacement L t₂ z.2 + torusDisplacement L t₁ z.2 := by
    funext i
    simp only [torusDisplacement, Pi.add_apply, ← AddCircle.coe_add]
    congr 1
    ring
  simp only [torusStreaming, h, sub_sub]

/-- The flow of free particles preserves the measure on phase space. -/
lemma measurePreserving_torusStreaming (L t : ℝ) :
    MeasurePreserving (fun z : UnitAddTorus d × EuclideanSpace ℝ d =>
        (z.1 - torusDisplacement L t z.2, z.2))
      ((torusMeasure d).prod volume) ((torusMeasure d).prod volume) := by
  have h : MeasurePreserving (fun z : EuclideanSpace ℝ d × UnitAddTorus d =>
      (z.1, z.2 - torusDisplacement L t z.1))
      (volume.prod (torusMeasure d)) (volume.prod (torusMeasure d)) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun v x =>
      x - torusDisplacement L t v) ?_ (Eventually.of_forall fun v =>
        (measurePreserving_sub_right _ _).map_eq)
    exact (continuous_snd.sub
      ((continuous_torusDisplacement L t).comp continuous_fst)).measurable
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

/-!

## B. The Fourier coefficients of the density

-/

/-- The Fourier coefficient of Mathlib, here with the wavevector `2 π n / L`, as an integral with
the measure of the torus. -/
lemma mFourierCoeff_eq_integral_torusMeasure (g : UnitAddTorus d → ℂ) (n : d → ℤ) :
    mFourierCoeff g n = ∫ x, mFourier (-n) x * g x ∂torusMeasure d := rfl

/-- The frequency vector `t n / L` in velocity space. -/
noncomputable def torusFrequency (L t : ℝ) (n : d → ℤ) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 fun i => n i * t / L

/-- A harmonic function on the torus is multiplicative. -/
private lemma mFourier_add_apply (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The phase of a displacement. -/
private lemma mFourier_torusDisplacement (L t : ℝ) (n : d → ℤ) (v : EuclideanSpace ℝ d) :
    mFourier (-n) (torusDisplacement L t v) =
      Complex.exp (((-2 * π * inner ℝ v (torusFrequency L t n) : ℝ) : ℂ) * Complex.I) := by
  have h : inner ℝ v (torusFrequency L t n) = ∑ i, v i * (n i * t / L) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [torusFrequency, mul_comm]
  rw [h]
  simp only [mFourier, ContinuousMap.coe_mk, torusDisplacement, AddCircle.fourier_coe_apply,
    Pi.neg_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Free streaming multiplies the Fourier coefficients at a fixed velocity by a phase. -/
lemma mFourierCoeff_torusStreaming (f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ) (t : ℝ)
    (v : EuclideanSpace ℝ d) (n : d → ℤ) :
    mFourierCoeff (fun x => torusStreaming L f t (x, v)) n =
      mFourier (-n) (torusDisplacement L t v) * mFourierCoeff (fun x => f (x, v)) n := by
  have h := integral_sub_right_eq_self (μ := torusMeasure d)
    (fun x : UnitAddTorus d => mFourier (-n) (x + torusDisplacement L t v) * f (x, v))
    (torusDisplacement L t v)
  simp only [sub_add_cancel] at h
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure,
    ← integral_const_mul]
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [mFourier_add_apply]
  ring

/-- The Fourier coefficient of the density of free particles at time `t` is the Fourier transform
with respect to the velocity of the coefficient of the initial distribution function. -/
lemma mFourierCoeff_density_torusStreaming {f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ}
    (hf : Integrable f ((torusMeasure d).prod volume)) (t : ℝ) (n : d → ℤ) :
    mFourierCoeff (fun x => ∫ v, torusStreaming L f t (x, v)) n =
      𝓕 (fun v => mFourierCoeff (fun x => f (x, v)) n) (torusFrequency L t n) := by
  have hft : Integrable (torusStreaming L f t) ((torusMeasure d).prod volume) :=
    (measurePreserving_torusStreaming L t).integrable_comp_of_integrable hf
  have hint : Integrable (Function.uncurry fun (x : UnitAddTorus d) (v : EuclideanSpace ℝ d) =>
      mFourier (-n) x * torusStreaming L f t (x, v)) ((torusMeasure d).prod volume) := by
    refine hft.bdd_mul (f := fun z : UnitAddTorus d × EuclideanSpace ℝ d => mFourier (-n) z.1)
      (c := 1) ?_ ?_
    · exact ((mFourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
    · exact Eventually.of_forall fun z =>
        ((mFourier (-n)).norm_coe_le_norm z.1).trans mFourier_norm.le
  rw [mFourierCoeff_eq_integral_torusMeasure, Real.fourier_eq']
  simp only [← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  refine (mFourierCoeff_torusStreaming f t v n).trans ?_
  rw [mFourier_torusDisplacement]
  rfl

/-!

## C. Phase mixing

-/

/-- The norm of the frequency vector grows linearly in time. -/
lemma norm_torusFrequency (L t : ℝ) (n : d → ℤ) :
    ‖torusFrequency L t n‖ = |t| / |L| * ‖torusFrequency 1 1 n‖ := by
  have h : torusFrequency L t n = (t / L) • torusFrequency 1 1 n := by
    ext i
    simp only [torusFrequency, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, norm_smul, Real.norm_eq_abs, abs_div]

/-- The length of a nonzero vector of integers is at least one. -/
lemma one_le_norm_torusFrequency {n : d → ℤ} (hn : n ≠ 0) : 1 ≤ ‖torusFrequency 1 1 n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h1 := PiLp.norm_apply_le (torusFrequency 1 1 n) i
  have h2 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  refine h2.trans (le_trans (le_of_eq ?_) h1)
  simp [torusFrequency]

/-- Phase mixing. Every Fourier coefficient of the density of free particles with a nonzero
wavevector tends to zero for large times. -/
lemma tendsto_mFourierCoeff_density_torusStreaming (hL : L ≠ 0)
    {f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ}
    (hf : Integrable f ((torusMeasure d).prod volume)) {n : d → ℤ} (hn : n ≠ 0) :
    Tendsto (fun t => mFourierCoeff (fun x => ∫ v, torusStreaming L f t (x, v)) n) atTop (𝓝 0) := by
  simp only [mFourierCoeff_density_torusStreaming hf]
  have h1 : Tendsto (𝓕 fun v => mFourierCoeff (fun x => f (x, v)) n) (cocompact _) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  refine h1.comp ?_
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h2 := one_le_norm_torusFrequency hn
  have hL' := abs_pos.mpr hL
  have h3 : Tendsto (fun t : ℝ => t * (‖torusFrequency 1 1 n‖ / |L|)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [norm_torusFrequency L t, abs_of_nonneg ht]
  ring

/-- If the Fourier coefficient of the initial distribution function has `N` integrable derivatives
with respect to the velocity, then the coefficient of the density decays at least as fast as
`t^(-N)`. -/
lemma norm_mFourierCoeff_density_torusStreaming_le (hL : 0 < L)
    {f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ}
    (hf : Integrable f ((torusMeasure d).prod volume)) {n : d → ℤ} (hn : n ≠ 0) {N : ℕ}
    (hg : ContDiff ℝ N fun v => mFourierCoeff (fun x => f (x, v)) n)
    (hgi : ∀ j ≤ N, Integrable (iteratedFDeriv ℝ j fun v => mFourierCoeff (fun x => f (x, v)) n))
    {t : ℝ} (ht : 0 < t) :
    ‖mFourierCoeff (fun x => ∫ v, torusStreaming L f t (x, v)) n‖ ≤
      (L / (2 * π * t)) ^ N *
        ∫ v, ‖iteratedFDeriv ℝ N (fun v => mFourierCoeff (fun x => f (x, v)) n) v‖ := by
  rw [mFourierCoeff_density_torusStreaming hf]
  set g := fun v => mFourierCoeff (fun x => f (x, v)) n with hgdef
  set k := torusFrequency L t n with hk
  have hkn : t / L ≤ ‖k‖ := by
    rw [hk, norm_torusFrequency, abs_of_pos ht, abs_of_pos hL]
    exact le_mul_of_one_le_right (by positivity) (one_le_norm_torusFrequency hn)
  have hk0 : 0 < ‖k‖ := (by positivity : 0 < t / L).trans_le hkn
  have h1 := congrFun (Real.fourier_iteratedFDeriv (N := N) hg
    (fun j hj => hgi j (by exact_mod_cast hj)) le_rfl) k
  have h2 : ‖𝓕 (iteratedFDeriv ℝ N g) k‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N g v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1] at h2
  have h3 := (ContinuousMultilinearMap.le_opNorm
    (VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 g) k N) fun _ => k).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [VectorFourier.fourierPowSMulRight_apply] at h3
  have hkk : innerSL ℝ k k = ‖k‖ ^ 2 := by simp
  simp only [norm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    neg_apply, hkk, norm_pow, norm_neg, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_one,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat] at h3
  have h4 : (2 * π * ‖k‖) ^ N * ‖𝓕 g k‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N g v‖ := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h3) (pow_pos hk0 N)
    rw [mul_pow, mul_pow]
    ring
  have h5 : (2 * π * t / L) ^ N * ‖𝓕 g k‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N g v‖ := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N)
      (norm_nonneg _)).trans h4
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hkn (by positivity)
  have h6 : (L / (2 * π * t)) ^ N * (2 * π * t / L) ^ N = 1 := by
    rw [← mul_pow]
    have : L / (2 * π * t) * (2 * π * t / L) = 1 := by field_simp
    rw [this, one_pow]
  calc ‖𝓕 g k‖ = (L / (2 * π * t)) ^ N * ((2 * π * t / L) ^ N * ‖𝓕 g k‖) := by
        rw [← mul_assoc, h6, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-!

## D. Conservation of norms

-/

/-- The norms of the distribution function on phase space do not change during free streaming. -/
lemma eLpNorm_torusStreaming {f : UnitAddTorus d × EuclideanSpace ℝ d → ℂ} {p : ENNReal}
    (hf : AEStronglyMeasurable f ((torusMeasure d).prod volume)) (t : ℝ) :
    eLpNorm (torusStreaming L f t) p ((torusMeasure d).prod volume) =
      eLpNorm f p ((torusMeasure d).prod volume) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_torusStreaming L t)

end KineticTheory
