/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.CauchyKernel
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Physlib.Electromagnetism.Dynamics.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-!

# Stability of collisionless plasmas against electrostatic waves

Distributions with a single maximum do not support growing electrostatic waves.

## i. Overview

The distribution functions `f₀` of the velocity component along the wavevector enter the dispersion
relation of electrostatic waves in a collisionless plasma through the weighted sum
`F = ∑ q² f₀ / (ε₀ m)` over the species. A wave with wavenumber `k` and phase velocity `u` in the
upper half-plane satisfies `1 - k⁻² ∫ F'(v) / (v - u) dv = 0`. The function on the left is the
dielectric function.

There is no such wave if `F` has a single maximum. For two streams with Lorentzian profiles of width
`Δ` centered at the velocities `U` and `-U` the dispersion relation is that of two cold streams with
`ω + i k Δ` in place of `ω`. The streams are unstable at wavenumber `k` if and only if
`k² (U² + Δ²)² < ω_p² (U² - Δ²)`.

## ii. Key results

- `Plasma.gauss_vlasovResponse_eq_dielectric` : The dielectric function in Gauss's law.
- `Plasma.HasGrowingWave` : The existence of a growing wave for one wavenumber.
- `Plasma.exists_growing_isElectrostaticMode_iff` : Growing solutions of the linearized equations
  exist exactly if the dielectric function has a zero in the upper half-plane.
- `Plasma.electrostaticDielectric_ne_zero` : Stability of a distribution with a single maximum.
- `Plasma.electrostaticDielectric_lorentzianStreams` : The dielectric function of two streams.
- `Plasma.exists_unstable_lorentzianStreams_iff` : The condition for instability at one wavenumber.
- `Plasma.exists_wavenumber_unstable_iff` : The condition for instability at some wavenumber.

## iii. Table of contents

- A. The dielectric function
- B. Distributions with a single maximum
- C. Lorentzian profiles
- D. Two Lorentzian streams

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the stability of electrostatic waves.
  [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Electromagnetism MeasureTheory Set

/-!

## A. The dielectric function

-/

/-- The dielectric function `1 - k⁻² ∫ F'(v) / (v - u) dv` at wavenumber `k` and phase velocity `u`
in the upper half-plane, for the weighted sum `F` of the distribution functions. -/
noncomputable def electrostaticDielectric (F : ℝ → ℝ) (k : ℝ) (u : ℂ) : ℂ :=
  1 - (∫ v : ℝ, ((deriv F v : ℝ) : ℂ) / (v - u)) / (k : ℂ) ^ 2

/-- The weighted sum `∑ q² f₀ / (ε₀ m)` of the distribution functions of one velocity component. -/
noncomputable def weightedDistribution {ι : Type*} [Fintype ι] (𝓕 : FreeSpace)
    (s : ι → ChargedParticle)
    (f₀ : ι → ℝ → ℝ) (v : ℝ) : ℝ := ∑ i, (s i).charge ^ 2 / (𝓕.ε₀ * (s i).mass) * f₀ i v

/-- Gauss's law for the linear response of a collisionless plasma. The amplitudes `f₁` satisfy the
linearized Vlasov equation `-i (ω - k v) f₁ + (q / m) E₁ f₀' = 0` at the frequency `ω = k u`. The
difference of `i k ε₀ E₁` and the charge density is `i k ε₀ E₁` times the dielectric function. -/
lemma gauss_vlasovResponse_eq_dielectric {ι : Type*} [Fintype ι] (𝓕 : FreeSpace)
    (s : ι → ChargedParticle) {f₀ : ι → ℝ → ℝ} {f₁ : ι → ℝ → ℂ} {k : ℝ} {u E₁ : ℂ} (hk : k ≠ 0)
    (hu : 0 < u.im) (hf₀ : ∀ i, Differentiable ℝ (f₀ i))
    (hi : ∀ i, Integrable fun v : ℝ => ((deriv (f₀ i) v : ℝ) : ℂ) / (v - u))
    (h : ∀ i, ∀ v : ℝ, -I * (k * u - k * v) * f₁ i v +
      (s i).charge / (s i).mass * E₁ * (deriv (f₀ i) v : ℝ) = 0) :
    I * k * 𝓕.ε₀ * E₁ - ∑ i, (s i).charge * ∫ v, f₁ i v =
      I * k * 𝓕.ε₀ * E₁ * electrostaticDielectric (weightedDistribution 𝓕 s f₀) k u := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hm (i : ι) : ((s i).mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr (s i).mass_ne_zero
  have hne (v : ℝ) : (v : ℂ) - u ≠ 0 := fun h0 => hu.ne' (by simpa using congrArg im h0)
  have hf₁ (i : ι) : ∫ v, f₁ i v =
      I * (s i).charge * E₁ / ((s i).mass * k) *
        ∫ v : ℝ, ((deriv (f₀ i) v : ℝ) : ℂ) / (v - u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have h1 := h i v
    have h2 := hne v
    have h3 := hm i
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero I_ne_zero hk') h2) ?_
    simp only
    field_simp
    field_simp at h1
    linear_combination -I * h1 + k * (v - u) * f₁ i v * (s i).mass * I_sq
  have hd (v : ℝ) : ((deriv (weightedDistribution 𝓕 s f₀) v : ℝ) : ℂ) / (v - u) =
      ∑ i, ((s i).charge : ℂ) ^ 2 / (𝓕.ε₀ * (s i).mass) *
        (((deriv (f₀ i) v : ℝ) : ℂ) / (v - u)) := by
    have h1 : HasDerivAt (weightedDistribution 𝓕 s f₀)
        (∑ i, (s i).charge ^ 2 / (𝓕.ε₀ * (s i).mass) * deriv (f₀ i) v) v :=
      HasDerivAt.fun_sum fun i _ => ((hf₀ i v).hasDerivAt).const_mul _
    rw [h1.deriv]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [electrostaticDielectric]
  simp only [hd]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _, mul_sub, mul_one, Finset.sum_div,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := hm i
  rw [hf₁, integral_const_mul]
  field_simp

/-- The amplitudes `E₁` of the electric field and `f₁` of the distribution functions of a wave
proportional to `exp (i (k x - ω t))` satisfy the linearized Vlasov equation for each species and
Gauss's law. -/
structure IsElectrostaticMode {ι : Type*} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (f₀ : ι → ℝ → ℝ) (k : ℝ) (ω E₁ : ℂ) (f₁ : ι → ℝ → ℂ) : Prop where
  /-- The linearized Vlasov equation. -/
  vlasov : ∀ i, ∀ v : ℝ, -I * (ω - k * v) * f₁ i v +
    (s i).charge / (s i).mass * E₁ * (deriv (f₀ i) v : ℝ) = 0
  /-- Gauss's law. -/
  gauss : I * k * 𝓕.ε₀ * E₁ = ∑ i, (s i).charge * ∫ v, f₁ i v

/-- There is a growing electrostatic wave with wavenumber `k`. The dielectric function has a zero
`u` in the upper half-plane. For `k > 0` the phase velocity of the wave is `u`, and for `k < 0` it
is the complex conjugate of `u`. -/
def HasGrowingWave (F : ℝ → ℝ) (k : ℝ) : Prop :=
  ∃ u : ℂ, 0 < u.im ∧ electrostaticDielectric F k u = 0

/-- An integrable function divided by `v - u` is integrable if `u` is in the upper half-plane. -/
private lemma integrable_div_sub {g : ℝ → ℝ} (hg : Integrable g) {u : ℂ} (hu : 0 < u.im) :
    Integrable fun v : ℝ => ((g v : ℝ) : ℂ) / (v - u) := by
  have hne (v : ℝ) : (v : ℂ) - u ≠ 0 := fun h0 => hu.ne' (by simpa using congrArg im h0)
  have hc : Continuous fun v : ℝ => ((v : ℂ) - u)⁻¹ := Continuous.inv₀ (by fun_prop) hne
  refine hg.ofReal.mul_bdd (c := u.im⁻¹) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have h := abs_im_le_norm ((v : ℂ) - u)
  rw [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hu] at h
  rw [norm_inv]
  exact inv_anti₀ hu h

section ElectrostaticMode

variable {ι : Type*} [Fintype ι] {𝓕 : FreeSpace} {s : ι → ChargedParticle} {f₀ : ι → ℝ → ℝ} {k : ℝ}

/-- The complex conjugate of a wave with the frequency `ω` is a wave with the conjugate frequency
and the same wavenumber, after a change of the sign of `f₁`. -/
lemma IsElectrostaticMode.conj {ω E₁ : ℂ} {f₁ : ι → ℝ → ℂ}
    (h : IsElectrostaticMode 𝓕 s f₀ k ω E₁ f₁) :
    IsElectrostaticMode 𝓕 s f₀ k (starRingEnd ℂ ω) (starRingEnd ℂ E₁)
      fun i v => -starRingEnd ℂ (f₁ i v) where
  vlasov i v := by
    have h1 := congrArg (starRingEnd ℂ) (h.vlasov i v)
    simp only [map_add, map_mul, map_neg, map_sub, map_div₀, conj_I, conj_ofReal, map_zero] at h1
    linear_combination h1
  gauss := by
    have h1 := congrArg (starRingEnd ℂ) h.gauss
    simp only [map_mul, map_sum, conj_I, conj_ofReal, ← integral_conj] at h1
    simp only [integral_neg, mul_neg, Finset.sum_neg_distrib]
    linear_combination -h1

/-- For a phase velocity `u` in the upper half-plane there is a wave with a nonzero electric field
if and only if the dielectric function is zero at `u`. -/
lemma exists_isElectrostaticMode_iff (hk : k ≠ 0) {u : ℂ} (hu : 0 < u.im)
    (hf₀ : ∀ i, Differentiable ℝ (f₀ i)) (hi : ∀ i, Integrable (deriv (f₀ i))) :
    (∃ E₁ f₁, E₁ ≠ 0 ∧ IsElectrostaticMode 𝓕 s f₀ k (k * u) E₁ f₁) ↔
      electrostaticDielectric (weightedDistribution 𝓕 s f₀) k u = 0 := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hgauss {E₁ : ℂ} {f₁ : ι → ℝ → ℂ} := gauss_vlasovResponse_eq_dielectric 𝓕 s (f₁ := f₁)
    (E₁ := E₁) hk hu hf₀ fun i => integrable_div_sub (hi i) hu
  constructor
  · rintro ⟨E₁, f₁, hE, h⟩
    have h1 := hgauss h.vlasov
    rw [h.gauss, sub_self, ← h.gauss, eq_comm] at h1
    exact (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hk') hε) hE)
  · intro h0
    have hv (i : ι) (v : ℝ) : -I * (k * u - k * v) * ((s i).charge / (s i).mass * 1 *
        (deriv (f₀ i) v : ℝ) / (I * (k * u - k * v))) +
          (s i).charge / (s i).mass * 1 * (deriv (f₀ i) v : ℝ) = 0 := by
      have hne : I * (k * u - k * v) ≠ 0 := by
        rw [← mul_sub]
        exact mul_ne_zero I_ne_zero (mul_ne_zero hk' fun h0 =>
          hu.ne' (by simpa using congrArg im h0))
      rw [neg_mul, neg_mul, mul_div_cancel₀ _ hne, neg_add_cancel]
    refine ⟨1, _, one_ne_zero, hv, ?_⟩
    have h1 := hgauss hv
    rwa [h0, mul_zero, sub_eq_zero] at h1

/-- The dielectric function has a zero in the upper half-plane if and only if the linearized
Vlasov equation and Gauss's law have a solution with a nonzero electric field that grows in time. -/
lemma exists_growing_isElectrostaticMode_iff (hk : k ≠ 0) (hf₀ : ∀ i, Differentiable ℝ (f₀ i))
    (hi : ∀ i, Integrable (deriv (f₀ i))) :
    (∃ ω E₁ f₁, 0 < ω.im ∧ E₁ ≠ 0 ∧ IsElectrostaticMode 𝓕 s f₀ k ω E₁ f₁) ↔
      HasGrowingWave (weightedDistribution 𝓕 s f₀) k := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have him (ω : ℂ) : (ω / k).im = ω.im / k := div_ofReal_im ω k
  constructor
  · rintro ⟨ω, E₁, f₁, hω, hE, h⟩
    rcases hk.lt_or_gt with hneg | hpos
    · have hu : 0 < (starRingEnd ℂ ω / k).im := by
        rw [him, conj_im]
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hω) hneg
      have h2 := h.conj
      rw [← (mul_div_cancel₀ _ hk' : (k : ℂ) * (starRingEnd ℂ ω / k) = _)] at h2
      exact ⟨_, hu, (exists_isElectrostaticMode_iff hk hu hf₀ hi).mp
        ⟨_, _, (map_ne_zero _).mpr hE, h2⟩⟩
    · have hu : 0 < (ω / k).im := by
        rw [him]
        exact div_pos hω hpos
      refine ⟨ω / k, hu, (exists_isElectrostaticMode_iff hk hu hf₀ hi).mp ⟨E₁, f₁, hE, ?_⟩⟩
      rwa [mul_div_cancel₀ _ hk']
  · rintro ⟨u, hu, h0⟩
    obtain ⟨E₁, f₁, hE, h⟩ := (exists_isElectrostaticMode_iff (𝓕 := 𝓕) hk hu hf₀ hi).mpr h0
    rcases hk.lt_or_gt with hneg | hpos
    · refine ⟨_, _, _, ?_, (map_ne_zero _).mpr hE, h.conj⟩
      rw [conj_im, im_ofReal_mul]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg hu)
    · refine ⟨_, E₁, f₁, ?_, hE, h⟩
      rw [im_ofReal_mul]
      exact mul_pos hpos hu

end ElectrostaticMode

/-!

## B. Distributions with a single maximum

-/

/-- For a function with a single maximum at `v₀` the product of the derivative and `v - v₀` is not
positive. -/
private lemma deriv_mul_sub_nonpos {F : ℝ → ℝ} {v₀ : ℝ} (hinc : MonotoneOn F (Iic v₀))
    (hdec : AntitoneOn F (Ici v₀)) (v : ℝ) : deriv F v * (v - v₀) ≤ 0 := by
  rcases lt_trichotomy v v₀ with hv | rfl | hv
  · have h : 0 ≤ deriv F v := by
      rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hv)]
      exact hinc.derivWithin_nonneg
    exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
  · simp
  · have h : deriv F v ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hv)]
      exact hdec.derivWithin_nonpos
    exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)

/-- A collisionless plasma is stable against electrostatic waves if the weighted sum of the
distribution functions has a single maximum. The function increases up to the velocity `v₀` and
decreases from there on. -/
lemma electrostaticDielectric_ne_zero {F : ℝ → ℝ} {v₀ k : ℝ} {u : ℂ} (hk : k ≠ 0) (hu : 0 < u.im)
    (hinc : MonotoneOn F (Iic v₀)) (hdec : AntitoneOn F (Ici v₀)) (hF : Integrable (deriv F)) :
    electrostaticDielectric F k u ≠ 0 := by
  intro h0
  have hne (v : ℝ) : (v : ℂ) - u ≠ 0 := fun h0 => hu.ne' (by simpa using congrArg im h0)
  have hi := integrable_div_sub hF hu
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 hk)
  have hval : ∫ v : ℝ, ((deriv F v : ℝ) : ℂ) / (v - u) = ((k ^ 2 : ℝ) : ℂ) := by
    rw [electrostaticDielectric, sub_eq_zero, ← ofReal_pow, eq_div_iff hk2, one_mul] at h0
    exact h0.symm
  -- The combination of the real and the imaginary part in which `v₀` replaces the real part of `u`.
  have hcomb : ∫ v : ℝ, deriv F v * (v - v₀) / normSq (v - u) = k ^ 2 := by
    have h1 : ∫ v : ℝ, (((deriv F v : ℝ) : ℂ) / (v - u)).re = k ^ 2 := by
      have h := reCLM.integral_comp_comm hi
      rw [hval] at h
      exact h.trans (ofReal_re (k ^ 2))
    have h2 : ∫ v : ℝ, (((deriv F v : ℝ) : ℂ) / (v - u)).im = 0 := by
      have h := imCLM.integral_comp_comm hi
      rw [hval] at h
      exact h.trans (ofReal_im (k ^ 2))
    have h3 := integral_add hi.re (hi.im.const_mul ((u.re - v₀) / u.im))
    rw [integral_const_mul] at h3
    refine (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)).trans
      (h3.trans ?_)
    · have hN : normSq ((v : ℂ) - u) ≠ 0 := normSq_eq_zero.not.mpr (hne v)
      change _ = (((deriv F v : ℝ) : ℂ) / (v - u)).re +
        (u.re - v₀) / u.im * (((deriv F v : ℝ) : ℂ) / (v - u)).im
      rw [div_re, div_im]
      simp only [ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, zero_div, zero_sub, add_zero]
      field_simp
      ring
    · rw [show ∫ v : ℝ, RCLike.re (((deriv F v : ℝ) : ℂ) / (v - u)) = k ^ 2 from h1,
        show ∫ v : ℝ, RCLike.im (((deriv F v : ℝ) : ℂ) / (v - u)) = 0 from h2, mul_zero, add_zero]
  have hsign (v : ℝ) : deriv F v * (v - v₀) / normSq (v - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (deriv_mul_sub_nonpos hinc hdec v) (normSq_nonneg _)
  have h := integral_nonpos (μ := volume) hsign
  rw [hcomb] at h
  exact absurd h (not_le.mpr (by positivity))

/-!

## C. Lorentzian profiles

-/

/-- The Lorentzian profile of width `Δ` centered at `U`, with integral one. -/
noncomputable def lorentzian (Δ U v : ℝ) : ℝ := Δ / (Real.pi * ((v - U) ^ 2 + Δ ^ 2))

variable {Δ U : ℝ}

/-- The derivative of a Lorentzian profile with the center `U` and the width `Δ`. -/
private lemma hasDerivAt_lorentzian (hΔ : 0 < Δ) (U v : ℝ) : HasDerivAt (lorentzian Δ U)
    (-(2 * Δ * (v - U)) / (Real.pi * ((v - U) ^ 2 + Δ ^ 2) ^ 2)) v := by
  have hπ := Real.pi_pos
  have hd : 0 < (v - U) ^ 2 + Δ ^ 2 := by positivity
  have h1 : HasDerivAt (fun v => Real.pi * ((v - U) ^ 2 + Δ ^ 2)) (Real.pi * (2 * (v - U))) v := by
    simpa using ((((hasDerivAt_id v).sub_const U).fun_pow 2).add_const (Δ ^ 2)).const_mul Real.pi
  refine ((hasDerivAt_const v Δ).fun_div h1 (by positivity)).congr_deriv ?_
  field_simp
  ring

/-- The derivative of a Lorentzian profile as a sum of two double poles. -/
private lemma deriv_lorentzian_div (hΔ : 0 < Δ) (U v : ℝ) (u : ℂ) :
    ((deriv (lorentzian Δ U) v : ℝ) : ℂ) / (v - u) = (2 * Real.pi * I)⁻¹ *
      (((v : ℂ) - u)⁻¹ * ((v : ℂ) - (U - Δ * I))⁻¹ ^ 2 -
        ((v : ℂ) - u)⁻¹ * ((v : ℂ) - (U + Δ * I))⁻¹ ^ 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (v : ℂ) - (U - Δ * I) ≠ 0 := fun h => hΔ.ne' (by simpa using congrArg im h)
  have h2 : (v : ℂ) - (U + Δ * I) ≠ 0 := fun h => hΔ.ne' (by simpa using congrArg im h)
  have h3 : ((v : ℂ) - U) ^ 2 + Δ ^ 2 = (v - (U - Δ * I)) * (v - (U + Δ * I)) := by
    linear_combination (Δ : ℂ) ^ 2 * I_sq
  have hI := I_ne_zero
  have hdiff : ((v : ℂ) - (U - Δ * I))⁻¹ ^ 2 - ((v : ℂ) - (U + Δ * I))⁻¹ ^ 2 =
      -(4 * Δ * I * (v - U)) / ((v - (U - Δ * I)) * (v - (U + Δ * I))) ^ 2 := by
    field_simp
    ring
  rw [(hasDerivAt_lorentzian hΔ U v).deriv, ← mul_sub, hdiff]
  push_cast
  rw [h3]
  field_simp
  ring

/-- The Cauchy integral of the derivative of a Lorentzian profile. -/
private lemma integral_deriv_lorentzian_div (hΔ : 0 < Δ) (U : ℝ) {u : ℂ} (hu : 0 < u.im) :
    Integrable (fun v : ℝ => ((deriv (lorentzian Δ U) v : ℝ) : ℂ) / (v - u)) ∧
      ∫ v : ℝ, ((deriv (lorentzian Δ U) v : ℝ) : ℂ) / (v - u) = 1 / (u + Δ * I - U) ^ 2 := by
  have hlow : (U - Δ * I : ℂ).im < 0 := by simpa using hΔ
  have hup : 0 < (U + Δ * I : ℂ).im := by simpa using hΔ
  have hi1 := integrable_inv_sub_mul_inv_sub_sq hu.ne' hlow.ne
  have hi2 := integrable_inv_sub_mul_inv_sub_sq hu.ne' hup.ne'
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [deriv_lorentzian_div hΔ]
  refine ⟨(hi1.sub hi2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hi1 hi2, integral_inv_sub_mul_inv_sub_sq hu hlow,
    integral_inv_sub_mul_inv_sub_sq_eq_zero hu hup, sub_zero, ← mul_div_assoc, inv_mul_cancel₀ hπ]
  congr 2
  ring

/-!

## D. Two Lorentzian streams

-/

/-- The weighted distribution function of two equal streams with velocities `U` and `-U`, Lorentzian
profiles of width `Δ` and the total squared plasma frequency `W`. -/
noncomputable def lorentzianStreams (W Δ U v : ℝ) : ℝ :=
  W / 2 * lorentzian Δ U v + W / 2 * lorentzian Δ (-U) v

/-- The dielectric function of two Lorentzian streams is that of two cold streams, with the
frequency `ω = k u` replaced by `ω + i k Δ`. -/
lemma electrostaticDielectric_lorentzianStreams {W k : ℝ} (hΔ : 0 < Δ) (hk : k ≠ 0) {u : ℂ}
    (hu : 0 < u.im) : electrostaticDielectric (lorentzianStreams W Δ U) k u =
      1 - ((W / 2 : ℂ) / (k * u + k * Δ * I - (k * U : ℝ)) ^ 2 +
        (W / 2 : ℂ) / (k * u + k * Δ * I + (k * U : ℝ)) ^ 2) := by
  obtain ⟨hi1, hI1⟩ := integral_deriv_lorentzian_div hΔ U hu
  obtain ⟨hi2, hI2⟩ := integral_deriv_lorentzian_div hΔ (-U) hu
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hd (v : ℝ) : ((deriv (lorentzianStreams W Δ U) v : ℝ) : ℂ) / (v - u) =
      (W / 2 : ℂ) * (((deriv (lorentzian Δ U) v : ℝ) : ℂ) / (v - u)) +
        (W / 2 : ℂ) * (((deriv (lorentzian Δ (-U)) v : ℝ) : ℂ) / (v - u)) := by
    have h1 := (hasDerivAt_lorentzian hΔ U v).differentiableAt.hasDerivAt.const_mul (W / 2)
    have h2 := (hasDerivAt_lorentzian hΔ (-U) v).differentiableAt.hasDerivAt.const_mul (W / 2)
    have h3 : deriv (lorentzianStreams W Δ U) v =
        W / 2 * deriv (lorentzian Δ U) v + W / 2 * deriv (lorentzian Δ (-U)) v :=
      (h1.fun_add h2).deriv
    rw [h3]
    push_cast
    ring
  have e1 : (k * u + k * Δ * I - (k * U : ℝ) : ℂ) = k * (u + Δ * I - U) := by
    push_cast
    ring
  have e2 : (k * u + k * Δ * I + (k * U : ℝ) : ℂ) = k * (u + Δ * I - (-U : ℝ)) := by
    push_cast
    ring
  have n1 : u + Δ * I - U ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  have n2 : u + Δ * I - (-U : ℝ) ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  rw [electrostaticDielectric]
  simp only [hd]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    hI1, hI2, e1, e2]
  generalize u + Δ * I - U = x at *
  generalize u + Δ * I - (-U : ℝ) = y at *
  field_simp

/-- Away from resonance the dispersion relation for two equal streams with velocities `U` and `-U`
and total squared plasma frequency `W` is a quadratic equation for `ω ^ 2`, with `b = k U`. -/
private lemma twoStream_dispersion_iff {ω : ℂ} {b W : ℝ} (h₁ : ω - b ≠ 0) (h₂ : ω + b ≠ 0) :
    1 = (W / 2 : ℂ) / (ω - b) ^ 2 + (W / 2 : ℂ) / (ω + b) ^ 2 ↔
      (ω ^ 2 - (b : ℂ) ^ 2) ^ 2 = W * (ω ^ 2 + (b : ℂ) ^ 2) := by
  rw [div_add_div _ _ (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂),
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂))]
  constructor <;> intro h <;> linear_combination h

/-- For `a ≥ 0` and `W > 0` a solution of the quadratic equation for `ω ^ 2` is real. -/
private lemma im_sq_eq_zero_of_twoStream {ω : ℂ} {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W)
    (h : (ω ^ 2 - a) ^ 2 = W * (ω ^ 2 + a)) : (ω ^ 2).im = 0 := by
  set X := ω ^ 2 with hX
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, add_im, sub_im, mul_im, zero_mul,
    sub_zero, add_zero] at hre him
  by_contra hne
  have hsum : 2 * (X.re - a) = W := by
    apply mul_right_cancel₀ hne
    linear_combination him
  have hpos : 0 < X.im * X.im := mul_self_pos.mpr hne
  nlinarith

/-- A growing solution of the dispersion relation for two cold streams with growth rate above `d`
exists if and only if the quadratic polynomial for the squared frequency is negative at `-d²`. -/
private lemma exists_growing_above_iff {a W d : ℝ} (ha : 0 ≤ a) (hW : 0 < W) (hd : 0 < d) :
    (∃ ω : ℂ, d < ω.im ∧ (ω ^ 2 - a) ^ 2 = W * (ω ^ 2 + a)) ↔
      (d ^ 2 + a) ^ 2 < W * (a - d ^ 2) := by
  constructor
  · rintro ⟨ω, hω, h⟩
    have hpos : 0 < ω.im := hd.trans hω
    have him := im_sq_eq_zero_of_twoStream ha hW h
    have hre0 : ω.re = 0 := by
      have h2 : 2 * ω.re * ω.im = 0 := by
        rw [← him, sq, mul_im]
        ring
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 hpos.ne'
    have hsq : ω ^ 2 = ((-(ω.im ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [sq, mul_re, hre0, ofReal_re]
        ring
      · rw [him, ofReal_im]
    rw [hsq] at h
    have hr : (-(ω.im ^ 2) - a) ^ 2 = W * (-(ω.im ^ 2) + a) := by exact_mod_cast h
    have hlt : d ^ 2 < ω.im ^ 2 := pow_lt_pow_left₀ hω hd.le two_ne_zero
    nlinarith [mul_pos hW (sub_pos.mpr hlt), sq_nonneg d]
  · intro h
    have had : d ^ 2 < a := by
      by_contra! hle
      have : W * (a - d ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hW.le (by linarith)
      nlinarith [sq_nonneg (d ^ 2 + a)]
    have hc : ContinuousOn (fun g : ℝ => (g + a) ^ 2 - W * (a - g)) (Icc (d ^ 2) a) := by fun_prop
    obtain ⟨g, hg, hg0⟩ := intermediate_value_Ioo had.le hc (show (0 : ℝ) ∈ Ioo _ _ from
      ⟨by linarith, by nlinarith [pow_pos (hd) 2]⟩)
    have hgpos : 0 < g := (by positivity : 0 < d ^ 2).trans hg.1
    refine ⟨√g * I, ?_, ?_⟩
    · simpa using Real.lt_sqrt_of_sq_lt hg.1
    · have hsq : ((√g : ℂ) * I) ^ 2 = ((-g : ℝ) : ℂ) := by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hgpos.le]
        push_cast
        ring
      rw [hsq]
      norm_cast
      simp only at hg0
      linear_combination hg0

/-- Two Lorentzian streams with velocities `U` and `-U` and width `Δ` are unstable at wavenumber `k`
if and only if `k² (U² + Δ²)² < W (U² - Δ²)`, where `W` is the total squared plasma frequency. -/
lemma exists_unstable_lorentzianStreams_iff {W k : ℝ} (hΔ : 0 < Δ) (hk : 0 < k) (hW : 0 < W) :
    (∃ u : ℂ, 0 < u.im ∧ electrostaticDielectric (lorentzianStreams W Δ U) k u = 0) ↔
      k ^ 2 * (U ^ 2 + Δ ^ 2) ^ 2 < W * (U ^ 2 - Δ ^ 2) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hd : 0 < k * Δ := mul_pos hk hΔ
  have hzero {ω : ℂ} (hω : k * Δ < ω.im) : 1 - ((W / 2 : ℂ) / (ω - (k * U : ℝ)) ^ 2 +
      (W / 2 : ℂ) / (ω + (k * U : ℝ)) ^ 2) = 0 ↔
        (ω ^ 2 - ((k * U) ^ 2 : ℝ)) ^ 2 = W * (ω ^ 2 + ((k * U) ^ 2 : ℝ)) := by
    have n1 : ω - (k * U : ℝ) ≠ 0 := fun h => by
      have := congrArg im h
      rw [sub_im, ofReal_im, zero_im] at this
      linarith
    have n2 : ω + (k * U : ℝ) ≠ 0 := fun h => by
      have := congrArg im h
      rw [add_im, ofReal_im, zero_im] at this
      linarith
    rw [sub_eq_zero, twoStream_dispersion_iff n1 n2, ofReal_pow]
  have hscale : ((k * Δ) ^ 2 + (k * U) ^ 2) ^ 2 < W * ((k * U) ^ 2 - (k * Δ) ^ 2) ↔
      k ^ 2 * (U ^ 2 + Δ ^ 2) ^ 2 < W * (U ^ 2 - Δ ^ 2) := by
    have e1 : ((k * Δ) ^ 2 + (k * U) ^ 2) ^ 2 = k ^ 2 * (k ^ 2 * (U ^ 2 + Δ ^ 2) ^ 2) := by ring
    have e2 : W * ((k * U) ^ 2 - (k * Δ) ^ 2) = k ^ 2 * (W * (U ^ 2 - Δ ^ 2)) := by ring
    rw [e1, e2, mul_lt_mul_iff_right₀ (by positivity)]
  rw [← hscale, ← exists_growing_above_iff (sq_nonneg _) hW hd]
  constructor
  · rintro ⟨u, hu, h⟩
    have hω : k * Δ < (k * u + k * Δ * I : ℂ).im := by
      simpa [← ofReal_mul] using mul_pos hk hu
    rw [electrostaticDielectric_lorentzianStreams hΔ hk.ne' hu] at h
    exact ⟨_, hω, (hzero hω).mp h⟩
  · rintro ⟨ω, hω, h⟩
    have hu : 0 < ((ω - k * Δ * I) / k).im := by
      rw [div_ofReal_im]
      refine div_pos ?_ hk
      simpa [← ofReal_mul] using hω
    refine ⟨_, hu, ?_⟩
    rw [electrostaticDielectric_lorentzianStreams hΔ hk.ne' hu, mul_div_cancel₀ _ hk',
      sub_add_cancel]
    exact (hzero hω).mpr h

/-- Two Lorentzian streams with velocities `U` and `-U` and width `Δ` are unstable at some
wavenumber if and only if `Δ < |U|`. -/
lemma exists_wavenumber_unstable_iff {W : ℝ} (hΔ : 0 < Δ) (hW : 0 < W) :
    (∃ k : ℝ, 0 < k ∧ ∃ u : ℂ, 0 < u.im ∧
      electrostaticDielectric (lorentzianStreams W Δ U) k u = 0) ↔ Δ < |U| := by
  have hA : 0 < (U ^ 2 + Δ ^ 2) ^ 2 := by positivity
  rw [← abs_of_pos hΔ, ← sq_lt_sq, abs_of_pos hΔ]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [exists_unstable_lorentzianStreams_iff hΔ hk hW] at h
    have h1 : 0 < W * (U ^ 2 - Δ ^ 2) := lt_of_le_of_lt (by positivity) h
    exact sub_pos.mp (pos_of_mul_pos_right h1 hW.le)
  · intro h
    have h1 : 0 < W * (U ^ 2 - Δ ^ 2) / (2 * (U ^ 2 + Δ ^ 2) ^ 2) :=
      div_pos (mul_pos hW (sub_pos.mpr h)) (by positivity)
    refine ⟨_, Real.sqrt_pos.mpr h1, ?_⟩
    rw [exists_unstable_lorentzianStreams_iff hΔ (Real.sqrt_pos.mpr h1) hW, Real.sq_sqrt h1.le]
    have h2 : W * (U ^ 2 - Δ ^ 2) / (2 * (U ^ 2 + Δ ^ 2) ^ 2) * (U ^ 2 + Δ ^ 2) ^ 2 =
        W * (U ^ 2 - Δ ^ 2) / 2 := by
      field_simp
    rw [h2]
    exact half_lt_self (mul_pos hW (sub_pos.mpr h))

end Plasma
