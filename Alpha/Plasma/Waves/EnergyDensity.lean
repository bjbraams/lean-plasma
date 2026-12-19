/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.WaveEnergy
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# The energy of a wave in a dispersive medium

The energy density of a slowly growing wave from the dielectric tensor.

## i. Overview

An external current drives a plane wave with a fixed real wavevector `k` and the complex frequency
`ω + i γ`. The medium has a dielectric tensor that depends on the frequency and is Hermitian at the
real frequency `ω`. The field grows in proportion to `exp (γ t)`, and its energy in proportion to
`exp (2 γ t)`. The energy density is therefore the limit, for `γ → 0`, of the mean power supplied by
the current divided by `2 γ`. The result is the sum of the magnetic energy `|B|² / (4 μ₀)` and the
electric part `(ε₀ / 4) E† ∂(ω K)/∂ω E`, which includes the kinetic energy of the medium. The
amplitudes `E` and `B` are peak values.

A small dissipative part of the dielectric tensor makes a free wave decay. To first order the decay
rate of the energy is the absorbed power divided by the energy.

## ii. Key results

- `Plasma.integral_re_mul_re` : The mean of the product of two oscillating quantities.
- `Plasma.sourcePower_eq` : The mean power supplied by the external current.
- `Plasma.tendsto_sourcePower_div` : The energy density of a wave.
- `Plasma.im_frequency_mul_waveEnergy` : The damping of a wave by weak dissipation.

## iii. Table of contents

- A. Means of oscillating quantities
- B. The power supplied by an external current
- C. The energy density
- D. Weak damping

## iv. References

* T. H. Stix, Waves in Plasmas, on the energy of waves in a dispersive medium. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open Electromagnetism Complex Filter Topology Matrix

/-!

## A. Means of oscillating quantities

-/

/-- The mean over a period of the product of the physical quantities with complex amplitudes `a`
and `b` is `Re (a* b) / 2`. The phase of the oscillation is `θ = ω t`. -/
lemma integral_re_mul_re (a b : ℂ) : (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
    (a * exp (-I * θ)).re * (b * exp (-I * θ)).re = (star a * b).re / 2 := by
  have h (c : ℂ) (θ : ℝ) : (c * exp (-I * θ)).re = c.re * Real.cos θ + c.im * Real.sin θ := by
    have he : -I * θ = ((-θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  have hfun : (fun θ : ℝ => (a * exp (-I * θ)).re * (b * exp (-I * θ)).re) = fun θ =>
      a.re * b.re * Real.cos θ ^ 2 + a.im * b.im * Real.sin θ ^ 2 +
        (a.re * b.im + a.im * b.re) * (Real.sin θ * Real.cos θ) := by
    funext θ
    rw [h, h]
    ring
  have hc : Continuous Real.cos := Real.continuous_cos
  have hs : Continuous Real.sin := Real.continuous_sin
  rw [hfun, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  have hπ := Real.pi_ne_zero
  simp [mul_re]
  field_simp

/-!

## B. The power supplied by an external current

-/

variable (𝓕 : FreeSpace) (k : Fin 3 → ℝ) (w : ℂ) (K : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℂ)

/-- The amplitude of the magnetic field according to Faraday's law `k ⨯ E = w B` for a plane wave
with wavevector `k` and frequency `w`. -/
noncomputable def waveMagneticField : Fin 3 → ℂ := w⁻¹ • crossProduct (fun i => (k i : ℂ)) E

/-- The amplitude of the external current according to Ampère's law
`i k ⨯ B = μ₀ (J - i w ε₀ K E)` in a medium with dielectric tensor `K`. -/
noncomputable def sourceCurrent : Fin 3 → ℂ :=
  (I / 𝓕.μ₀) • crossProduct (fun i => (k i : ℂ)) (waveMagneticField k w E) +
    (I * w * 𝓕.ε₀) • K.mulVec E

/-- The mean power `-Re (E* ⬝ J) / 2` per unit volume that the external current supplies. The factor
`exp (2 Im w t)` is omitted. -/
noncomputable def sourcePower : ℝ := -(star E ⬝ᵥ sourceCurrent 𝓕 k w K E).re / 2

/-- The squared length of a complex amplitude. -/
noncomputable def amplitudeSq (B : Fin 3 → ℂ) : ℝ := (star B ⬝ᵥ B).re

/-- The inner product of a complex amplitude with itself is the sum of the squares of the absolute
values of its components. -/
private lemma star_dotProduct_self (B : Fin 3 → ℂ) : star B ⬝ᵥ B = (amplitudeSq B : ℂ) := by
  have h : (star B ⬝ᵥ B).im = 0 := conj_eq_iff_im.mp (star_dotProduct B B).symm
  apply Complex.ext <;> simp [amplitudeSq, h]

/-- The inner product of the electric amplitude with `k ⨯ B` is `-w̄ |B|²`, where `B` is the
magnetic amplitude according to Faraday's law. -/
private lemma star_dotProduct_cross (hw : w ≠ 0) :
    star E ⬝ᵥ crossProduct (fun i => (k i : ℂ)) (waveMagneticField k w E) =
      -(starRingEnd ℂ w) * amplitudeSq (waveMagneticField k w E) := by
  have h : crossProduct (fun i => (k i : ℂ)) E = w • waveMagneticField k w E := by
    rw [waveMagneticField, smul_inv_smul₀ hw]
  have h1 (B : Fin 3 → ℂ) : star E ⬝ᵥ crossProduct (fun i => (k i : ℂ)) B =
      -(star (crossProduct (fun i => (k i : ℂ)) E) ⬝ᵥ B) := by
    simp only [vec3_dotProduct, cross_apply, Pi.star_apply, cons_val_zero, cons_val_one, cons_val,
      star_sub, star_mul', star_def, conj_ofReal]
    ring
  rw [h1, h, star_smul, smul_dotProduct, star_dotProduct_self, smul_eq_mul, neg_mul]
  rfl

/-- The energy balance of a wave with frequency `w`. The external current supplies the increase of
the magnetic energy and the work on the medium and the electric field. -/
lemma sourcePower_eq (hw : w ≠ 0) : sourcePower 𝓕 k w K E =
    w.im * amplitudeSq (waveMagneticField k w E) / (2 * 𝓕.μ₀) +
      𝓕.ε₀ / 2 * (w * (star E ⬝ᵥ K.mulVec E)).im := by
  have h1 : I / 𝓕.μ₀ * (-(starRingEnd ℂ w) * amplitudeSq (waveMagneticField k w E)) =
      ((amplitudeSq (waveMagneticField k w E) / 𝓕.μ₀ : ℝ) : ℂ) * (-I * starRingEnd ℂ w) := by
    push_cast
    ring
  have h2 (q : ℂ) : I * w * 𝓕.ε₀ * q = ((𝓕.ε₀ : ℝ) : ℂ) * (I * (w * q)) := by ring
  rw [sourcePower, sourceCurrent, dotProduct_add, dotProduct_smul, dotProduct_smul,
    star_dotProduct_cross _ _ _ hw, smul_eq_mul, smul_eq_mul, h1, h2, add_re, re_ofReal_mul,
    re_ofReal_mul, I_mul_re]
  simp only [neg_mul, neg_re, I_mul_re, conj_im, neg_neg]
  ring

/-!

## C. The energy density

-/

/-- The mean energy density `|B|² / (4 μ₀) + (ε₀ / 4) Re (E† A E)` of a wave with peak amplitudes
`E` and `B`. The matrix `A` is the derivative of `ω K` with respect to the frequency. -/
noncomputable def waveEnergyDensity (A : Matrix (Fin 3) (Fin 3) ℂ) (B E : Fin 3 → ℂ) : ℝ :=
  amplitudeSq B / (4 * 𝓕.μ₀) + 𝓕.ε₀ / 4 * (star E ⬝ᵥ A.mulVec E).re

variable {𝓕 k E} {ω : ℝ} {K : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {K' : Matrix (Fin 3) (Fin 3) ℂ}

/-- The derivative of a dielectric tensor that is Hermitian at real frequencies is Hermitian. The
electric part of the wave energy is therefore a real quadratic form. -/
lemma isHermitian_deriv (hK : ∀ i j, HasDerivAt (fun w => K w i j) (K' i j) ω)
    (hH : ∀ᶠ x : ℝ in 𝓝 ω, (K x).IsHermitian) : K'.IsHermitian := by
  ext i j
  have h1 := (hK i j).comp_ofReal
  have h2 := ((hK j i).comp_ofReal).star
  refine (h2.congr_of_eventuallyEq ?_).unique h1
  filter_upwards [hH] with x hx
  exact (hx.apply i j).symm

/-- The square of the magnetic amplitude depends continuously on the frequency and on the electric
amplitude if the frequency is not zero. -/
private lemma continuousAt_amplitudeSq {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {F : X → Fin 3 → ℂ} {x : X} (hf : ContinuousAt f x) (hF : ContinuousAt F x) (h0 : f x ≠ 0) :
    ContinuousAt (fun y => amplitudeSq (waveMagneticField k (f y) (F y))) x := by
  have hi (i : Fin 3) : ContinuousAt (fun y => F y i) x := (continuous_apply i).continuousAt.comp hF
  have hinv := hf.inv₀ h0
  have hs {g : X → ℂ} (hg : ContinuousAt g x) : ContinuousAt (fun y => starRingEnd ℂ (g y)) x :=
    continuous_conj.continuousAt.comp hg
  have h (i : Fin 3) : ContinuousAt (fun y => waveMagneticField k (f y) (F y) i) x := by
    fin_cases i <;> simp only [waveMagneticField, cross_apply, Pi.smul_apply, smul_eq_mul] <;>
      exact hinv.mul (((continuousAt_const.mul (hi _))).sub (continuousAt_const.mul (hi _)))
  simp only [amplitudeSq, vec3_dotProduct]
  exact continuous_re.continuousAt.comp
    ((((hs (h 0)).mul (h 0)).add ((hs (h 1)).mul (h 1))).add ((hs (h 2)).mul (h 2)))

/-- The derivative of `f F* ⬝ M F` with respect to a real variable on which the factor `f`, the
vector `F` and the matrix `M` depend. -/
private lemma hasDerivAt_quadratic {f : ℝ → ℂ} {f' : ℂ} {F : ℝ → Fin 3 → ℂ} {F' : Fin 3 → ℂ}
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {M' : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hF : HasDerivAt F F' x)
    (hM : ∀ i j, HasDerivAt (fun y => M y i j) (M' i j) x) :
    HasDerivAt (fun y => f y * (star (F y) ⬝ᵥ (M y).mulVec (F y)))
      (f' * (star (F x) ⬝ᵥ (M x).mulVec (F x)) +
        f x * (star F' ⬝ᵥ (M x).mulVec (F x) + star (F x) ⬝ᵥ M'.mulVec (F x) +
          star (F x) ⬝ᵥ (M x).mulVec F')) x := by
  have hFi := hasDerivAt_pi.mp hF
  have h : HasDerivAt (fun y => ∑ i, star (F y i) * ∑ j, M y i j * F y j)
      (∑ i, (star (F' i) * ∑ j, M x i j * F x j +
        star (F x i) * ∑ j, (M' i j * F x j + M x i j * F' j))) x :=
    HasDerivAt.fun_sum fun i _ => ((hFi i).star).fun_mul
      (HasDerivAt.fun_sum fun j _ => (hM i j).fun_mul (hFi j))
  refine (hf.fun_mul h).congr_deriv ?_
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.sum_add_distrib, mul_add]
  ring

/-- For a Hermitian matrix `M` the number `F* ⬝ M G + G* ⬝ M F` is real. -/
private lemma im_quadratic_of_isHermitian {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian)
    (F G : Fin 3 → ℂ) : (star F ⬝ᵥ M.mulVec G + star G ⬝ᵥ M.mulVec F).im = 0 := by
  have h : star G ⬝ᵥ M.mulVec F = starRingEnd ℂ (star F ⬝ᵥ M.mulVec G) := by
    rw [starRingEnd_apply, star_dotProduct, star_mulVec, hM.eq, ← dotProduct_mulVec]
  rw [h, add_im, conj_im, add_neg_cancel]

/-- The energy density of a wave with real frequency `ω`. It is the limit of the power supplied by
an external current at the frequency `ω + i γ`, divided by the growth rate `2 γ` of the energy. The
matrix `K'` is the derivative of the dielectric tensor `K`. -/
lemma tendsto_sourcePower_div (hω : ω ≠ 0) (hH : (K ω).IsHermitian)
    (hK : ∀ i j, HasDerivAt (fun w => K w i j) (K' i j) ω) :
    Tendsto (fun γ : ℝ => sourcePower 𝓕 k (ω + I * γ) (K (ω + I * γ)) E / (2 * γ)) (𝓝[≠] 0)
      (𝓝 (waveEnergyDensity 𝓕 (K ω + (ω : ℂ) • K') (waveMagneticField k ω E) E)) := by
  have hf : HasDerivAt (fun γ : ℝ => (ω : ℂ) + I * γ) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul I).const_add (ω : ℂ)
  have hf0 : (ω : ℂ) + I * ((0 : ℝ) : ℂ) = ω := by simp
  have hM (i j : Fin 3) : HasDerivAt (fun γ : ℝ => K (ω + I * γ) i j) (I * K' i j) 0 := by
    have h := HasDerivAt.scomp (0 : ℝ) (hf0 ▸ hK i j) hf
    simpa [Function.comp_def] using h
  have hq := hasDerivAt_quadratic hf (hasDerivAt_const (0 : ℝ) E)
    (M' := I • K') (fun i j => by simpa using hM i j)
  have him := (hasDerivAt_iff_tendsto_slope.mp
    (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq)).div_const 4
  have hB := ((continuousAt_amplitudeSq (k := k) hf.continuousAt (continuousAt_const (y := E))
    (by simpa using hω)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).div_const (4 * 𝓕.μ₀)
  have hsum := hB.add (him.const_mul 𝓕.ε₀)
  have hzero : ((ω : ℂ) * (star E ⬝ᵥ (K ω).mulVec E)).im = 0 := by
    have h := im_quadratic_of_isHermitian hH E E
    rw [add_im] at h
    rw [im_ofReal_mul, show (star E ⬝ᵥ (K ω).mulVec E).im = 0 by linarith, mul_zero]
  have hlim : amplitudeSq (waveMagneticField k (ω + I * ((0 : ℝ) : ℂ)) E) / (4 * 𝓕.μ₀) +
      𝓕.ε₀ * (imCLM (I * (star E ⬝ᵥ (K (ω + I * ((0 : ℝ) : ℂ))).mulVec E) +
        (ω + I * ((0 : ℝ) : ℂ)) * (star 0 ⬝ᵥ (K (ω + I * ((0 : ℝ) : ℂ))).mulVec E +
          star E ⬝ᵥ (I • K').mulVec E + star E ⬝ᵥ (K (ω + I * ((0 : ℝ) : ℂ))).mulVec 0)) / 4) =
      waveEnergyDensity 𝓕 (K ω + (ω : ℂ) • K') (waveMagneticField k ω E) E := by
    rw [hf0, waveEnergyDensity, star_zero, zero_dotProduct, mulVec_zero, dotProduct_zero,
      smul_mulVec, dotProduct_smul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    simp only [imCLM_apply, smul_eq_mul, zero_add, add_zero, add_im, add_re, I_mul_im,
      im_ofReal_mul, re_ofReal_mul]
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  have hne : ∀ᶠ γ : ℝ in 𝓝[≠] 0, (ω : ℂ) + I * γ ≠ 0 :=
    (hf.continuousAt.eventually_ne (by simpa using hω)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with γ h1 (h2 : γ ≠ 0)
  have hμ := 𝓕.μ₀_ne_zero
  have him' : ((ω : ℂ) + I * γ).im = γ := by simp
  rw [sourcePower_eq _ _ _ _ _ h1, him', slope_def_field]
  simp only [Function.comp_apply, imCLM_apply, hf0, hzero, sub_zero]
  field_simp
  ring

/-!

## D. Weak damping

-/

/-- The product of a differentiable function that vanishes at a point and a function that is
continuous there is differentiable at the point. -/
private lemma hasDerivAt_mul_of_eq_zero {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
    {f g : ℝ → M} {f' : M} {x : ℝ} (hf : HasDerivAt f f' x) (h0 : f x = 0)
    (hg : ContinuousAt g x) : HasDerivAt (fun s => f s * g s) (f' * g x) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine (hf.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s => ?_
  simp only [slope_def_module, h0, zero_mul, sub_zero, smul_mul_assoc]

/-- The damping of a wave by a small change `s K₁` of the dielectric tensor. A free wave with the
frequency `w s` and the amplitude `F s` is followed from a wave with real frequency `ω` in a medium
without absorption. To first order in `s` the energy decreases at the rate `-2 Im w` by the power
that the change of the dielectric tensor absorbs. -/
lemma im_frequency_mul_waveEnergy {K₁ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {w : ℝ → ℂ} {w' : ℂ}
    {F : ℝ → Fin 3 → ℂ} {F' : Fin 3 → ℂ} (hω : ω ≠ 0) (hH' : ∀ᶠ x : ℝ in 𝓝 ω, (K x).IsHermitian)
    (hK : ∀ i j, HasDerivAt (fun w => K w i j) (K' i j) ω)
    (hK₁ : ∀ i j, ContinuousAt (fun w => K₁ w i j) ω) (hw : HasDerivAt w w' 0) (hw0 : w 0 = ω)
    (hF : HasDerivAt F F' 0)
    (hfree : ∀ᶠ s : ℝ in 𝓝 0, sourceCurrent 𝓕 k (w s) (K (w s) + (s : ℂ) • K₁ (w s)) (F s) = 0) :
    2 * w'.im * waveEnergyDensity 𝓕 (K ω + (ω : ℂ) • K') (waveMagneticField k ω (F 0)) (F 0) =
      -absorbedPower 𝓕 ω (K₁ ω) (F 0) := by
  have hH : (K ω).IsHermitian := hH'.self_of_nhds
  have hM (i j : Fin 3) : HasDerivAt (fun s : ℝ => (K (w s) + (s : ℂ) • K₁ (w s)) i j)
      ((w' • K' + K₁ ω) i j) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => K (w s) i j) (w' * K' i j) 0 := by
      exact HasDerivAt.scomp (h := w) (0 : ℝ) (hw0 ▸ hK i j) hw
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * K₁ (w s) i j) (K₁ ω i j) 0 := by
      have hc : ContinuousAt (fun s : ℝ => K₁ (w s) i j) 0 :=
        ContinuousAt.comp (g := fun w => K₁ w i j) (by rw [hw0]; exact hK₁ i j) hw.continuousAt
      have h := hasDerivAt_mul_of_eq_zero (hasDerivAt_id (0 : ℝ)).ofReal_comp (by simp) hc
      simpa [hw0] using h
    exact h1.fun_add h2
  have hq := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_quadratic hw hF hM)
  have hB := continuousAt_amplitudeSq (k := k) hw.continuousAt hF.continuousAt
    (by rw [hw0]; exact ofReal_ne_zero.mpr hω)
  -- The magnetic term is a product of a continuous function and one that vanishes at `0`.
  have hmag : HasDerivAt (fun s => (w s).im * amplitudeSq (waveMagneticField k (w s) (F s)))
      (w'.im * amplitudeSq (waveMagneticField k ω (F 0))) 0 := by
    have h := hasDerivAt_mul_of_eq_zero (imCLM.hasFDerivAt.comp_hasDerivAt _ hw)
      (by simp [hw0]) hB
    rwa [hw0] at h
  have htot := (hmag.div_const (2 * 𝓕.μ₀)).fun_add (hq.const_mul (𝓕.ε₀ / 2))
  have hzero : (fun s => (w s).im * amplitudeSq (waveMagneticField k (w s) (F s)) / (2 * 𝓕.μ₀) +
      𝓕.ε₀ / 2 * (imCLM ∘ fun s => w s * (star (F s) ⬝ᵥ
        (K (w s) + (s : ℂ) • K₁ (w s)).mulVec (F s))) s) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hfree, hw.continuousAt.eventually_ne
      (by rw [hw0]; exact ofReal_ne_zero.mpr hω : w 0 ≠ 0)] with s h1 h2
    have h := sourcePower_eq 𝓕 k (w s) (K (w s) + (s : ℂ) • K₁ (w s)) (F s) h2
    rw [sourcePower, h1, dotProduct_zero, zero_re, neg_zero, zero_div] at h
    exact h.symm
  have hd := (htot.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hcross := im_quadratic_of_isHermitian hH F' (F 0)
  have hreal {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
      (star (F 0) ⬝ᵥ M.mulVec (F 0)).im = 0 := by
    have h := im_quadratic_of_isHermitian hM (F 0) (F 0)
    rw [add_im] at h
    linarith
  have hreal₀ := hreal hH
  have hreal₁ := hreal (isHermitian_deriv hK hH')
  have habs : absorbedPower 𝓕 ω (K₁ ω) (F 0) =
      ω * 𝓕.ε₀ / 2 * (star (F 0) ⬝ᵥ (K₁ ω).mulVec (F 0)).im := by
    have h := absorbedPower_eq 𝓕 ω (K₁ ω) (F 0)
    rw [dotProduct_imaginaryPart_mulVec] at h
    exact_mod_cast h
  rw [add_im] at hcross
  rw [habs, waveEnergyDensity, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  simp only [hw0, ofReal_zero, zero_smul, add_zero, imCLM_apply, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, add_im, add_re, mul_im, re_ofReal_mul,
    ofReal_re, ofReal_im, hreal₀, hreal₁, mul_zero, zero_mul, zero_add] at hd ⊢
  linear_combination hd - 𝓕.ε₀ * ω / 2 * hcross

end Plasma
