/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
public import Alpha.Plasma.DebyeLength
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-!

# The dielectric function of a Maxwellian plasma

The susceptibility in terms of the plasma dispersion function.

## i. Overview

A longitudinal perturbation proportional to `exp (i (k x - ω t))` of a Maxwellian plasma changes the
distribution function of the velocity `v` along the wave by an amplitude that follows from the
linearized Vlasov equation. The charge density of the perturbation is the product of the electric
field with a function of `ω` and `k`, the susceptibility. For `Im ω > 0` the susceptibility is
`(1 + ζ Z ζ) / (k² λ_D²)`, where `Z` is the plasma dispersion function, `ζ = ω / (k v_T)` and
`v_T` is the thermal speed `√(2 k_B T / m)`.

The dielectric function is one plus the susceptibility. Its continuation to the lower half-plane,
with the entire function `Z`, describes Landau damping.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.maxwellianDensity` : The Maxwellian distribution of one
  velocity component.
- `ClassicalMechanics.ChargedParticle.maxwellian_eq_mul_maxwellianDensity` : The Maxwellian in
  three dimensions as a product over the velocity components.
- `PlasmaSpecies.IsVlasovResponse` : The linearized Vlasov equation for the
  amplitudes.
- `PlasmaSpecies.landauDielectric` : The dielectric function.
- `PlasmaSpecies.gauss_vlasovResponse` : Gauss's law in terms of the dielectric
  function.

## iii. Table of contents

- A. The Maxwellian distribution of one velocity component
- B. The dielectric function

## iv. References

* B. D. Fried and S. D. Conte, The Plasma Dispersion Function. [ref: fried_conte_1961]
* D. R. Nicholson, Introduction to Plasma Theory, on Landau damping. [ref: nicholson_1983]
* L. Landau, On the vibrations of the electronic plasma. [ref: landau_1946]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 30, for the plasma
  dispersion function. [ref: beresnyak_2023]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Electromagnetism Complex MeasureTheory

namespace ClassicalMechanics.ChargedParticle

variable (kB : BoltzmannConstant) (s : ChargedParticle) (T : Temperature)

/-!

## A. The Maxwellian distribution of one velocity component

-/

/-- The Maxwellian distribution `n exp (-v² / v_T²) / (√π v_T)` of one velocity component. -/
noncomputable def maxwellianDensity (n v : ℝ) : ℝ :=
  n / (√Real.pi * thermalSpeed s.mass kB T) * Real.exp (-(v / thermalSpeed s.mass kB T) ^ 2)

open VelocityDistribution in
/-- The Maxwellian distribution of one velocity component is the density `n` times the normal
probability density with mean zero and variance `k_B T / m`. -/
lemma maxwellianDensity_eq_gaussianPDFReal (n v : ℝ) : s.maxwellianDensity kB T n v =
    n * ProbabilityTheory.gaussianPDFReal 0 (velocityVariance s.mass kB T) v := by
  have hsqrt : √(2 * Real.pi * (velocityVariance s.mass kB T : ℝ)) =
      √Real.pi * thermalSpeed s.mass kB T := by
    rw [mul_right_comm, two_mul_velocityVariance s.mass_pos, mul_comm,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (thermalSpeed_nonneg _ kB T)]
  rw [maxwellianDensity, ProbabilityTheory.gaussianPDFReal_def, hsqrt,
    two_mul_velocityVariance s.mass_pos]
  simp only [sub_zero]
  rw [div_pow, neg_div, div_eq_mul_inv, mul_assoc]

open VelocityDistribution in
/-- The Maxwellian of a gas at rest in three dimensions is the product of the distributions of the
three velocity components. -/
lemma maxwellian_eq_mul_maxwellianDensity (n : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian s.mass kB T n 0 v = s.maxwellianDensity kB T n (v 0) *
      s.maxwellianDensity kB T 1 (v 1) * s.maxwellianDensity kB T 1 (v 2) := by
  simp only [maxwellianDensity_eq_gaussianPDFReal, maxwellian_eq_gaussianDistribution s.mass_pos,
    gaussianDistribution, Fin.prod_univ_three, PiLp.zero_apply]
  ring

/-- The derivative of the Maxwellian distribution of one velocity component. -/
lemma hasDerivAt_maxwellianDensity (n v : ℝ) :
    HasDerivAt (s.maxwellianDensity kB T n)
      (-2 * v / thermalSpeed s.mass kB T ^ 2 * s.maxwellianDensity kB T n v) v := by
  have h :=
      ((((hasDerivAt_id v).div_const (thermalSpeed s.mass kB T)).fun_pow 2).fun_neg.exp).const_mul
    (n / (√Real.pi * thermalSpeed s.mass kB T))
  refine h.congr_deriv ?_
  simp only [maxwellianDensity, id]
  ring

end ClassicalMechanics.ChargedParticle

namespace PlasmaSpecies

variable (𝓕 : FreeSpace) (kB : BoltzmannConstant) (S : PlasmaSpecies) (T : Temperature)

/-!

## B. The dielectric function

-/

/-- The amplitude `f₁` of the distribution function satisfies the linearized Vlasov equation
`-i (ω - k v) f₁ + (q / m) E₁ ∂f₀/∂v = 0` for the Maxwellian distribution `f₀` with
the density of the species and an electric field with amplitude `E₁`. -/
def IsVlasovResponse (k : ℝ) (ω E₁ : ℂ) (f₁ : ℝ → ℂ) : Prop :=
  ∀ v : ℝ, -I * (ω - k * v) * f₁ v +
    S.charge / S.mass * E₁ * (deriv (S.maxwellianDensity kB T S.numberDensity) v : ℝ) = 0

/-- The dielectric function `1 + (1 + ζ Z ζ) / (k² λ_D²)` of a Maxwellian plasma, with
`ζ = ω / (k v_T)` and the plasma dispersion function `Z`. -/
noncomputable def landauDielectric (k : ℝ) (ω : ℂ) : ℂ :=
  1 + (1 + ω / (k * thermalSpeed S.mass kB T) * plasmaDispersion
      (ω / (k * thermalSpeed S.mass kB T))) /
    (k ^ 2 * S.debyeLength 𝓕 kB T ^ 2 : ℝ)

variable {𝓕 kB S T}

/-- The first moment integral of the dielectric function. -/
lemma integral_mul_exp_div_sub {ζ : ℂ} (hζ : 0 < ζ.im) {a : ℝ} (ha : 0 < a) :
    ∫ v : ℝ, (v / a : ℂ) * exp (-(v / a : ℂ) ^ 2) / (v / a - ζ) =
      a * √Real.pi * (1 + ζ * plasmaDispersion ζ) := by
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := Measure.integral_comp_div
    (fun t : ℝ => (t : ℂ) * exp (-(t : ℂ) ^ 2) / (t - ζ)) a
  simp only [ofReal_div] at h
  rw [h, integral_mul_gaussian_div_sub hζ, abs_of_pos ha, plasmaDispersion_eq_integral hζ,
    Complex.real_smul]
  field_simp

/-- The density of the linear response of a Maxwellian plasma to an electric field. -/
lemma integral_vlasovResponse {k : ℝ} {ω E₁ : ℂ} {f₁ : ℝ → ℂ} (hk : 0 < k) (hω : 0 < ω.im)
    (hT : 0 < (T : ℝ)) (h : S.IsVlasovResponse kB T k ω E₁ f₁) :
    ∫ v, f₁ v = -I * (2 * S.numberDensity * S.charge * E₁ /
      (S.mass * k * thermalSpeed S.mass kB T ^ 2)) * (1 + ω / (k * thermalSpeed S.mass kB T) *
        plasmaDispersion (ω / (k * thermalSpeed S.mass kB T))) := by
  set a := thermalSpeed S.mass kB T with ha'
  have ha : 0 < a := thermalSpeed_pos S.mass_pos kB T hT
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hζ : 0 < (ω / (k * a)).im := by
    rw [← ofReal_mul, div_ofReal_im]
    exact div_pos hω (mul_pos hk ha)
  have hpt (v : ℝ) : f₁ v =
      -I * (2 * S.numberDensity * S.charge * E₁ / (S.mass * k * a ^ 3 * √Real.pi)) *
        ((v / a : ℂ) * exp (-(v / a : ℂ) ^ 2) / (v / a - ω / (k * a))) := by
    have hne : ω - k * v ≠ 0 := by
      intro h0
      have him := congrArg im h0
      rw [sub_im, ← ofReal_mul, ofReal_im, sub_zero, zero_im] at him
      exact hω.ne' him
    have hne' : (v / a - ω / (k * a) : ℂ) ≠ 0 := by
      have h1 : (v / a - ω / (k * a) : ℂ) = -(ω - k * v) / (k * a) := by
        field_simp
        ring
      rw [h1]
      exact div_ne_zero (neg_ne_zero.mpr hne) (mul_ne_zero hk' haC)
    have h1 := h v
    rw [(S.hasDerivAt_maxwellianDensity kB T S.numberDensity v).deriv,
      ChargedParticle.maxwellianDensity, ← ha'] at h1
    push_cast at h1
    have h2 : (v / a - ω / (k * a) : ℂ) = -(ω - k * v) / (k * a) := by
      field_simp
      ring
    rw [h2]
    refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hne) ?_
    rw [eq_neg_of_add_eq_zero_left h1]
    generalize exp (-((v : ℂ) / a) ^ 2) = e
    generalize ω - k * v = d at hne
    field_simp
    linear_combination (S.charge * E₁ * v * S.numberDensity * e) * I_sq
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_mul_exp_div_sub hζ ha]
  field_simp

/-- Gauss's law for the linear response of a Maxwellian plasma. The difference of `i k ε₀ E₁` and
the charge density of the response is `i k ε₀ E₁` times the dielectric function. An electric field
without external charges therefore requires a zero of the dielectric function. -/
lemma gauss_vlasovResponse {k : ℝ} {ω E₁ : ℂ} {f₁ : ℝ → ℂ} (hk : 0 < k) (hω : 0 < ω.im)
    (hT : 0 < (T : ℝ))
    (h : S.IsVlasovResponse kB T k ω E₁ f₁) :
    I * k * 𝓕.ε₀ * E₁ - S.charge * ∫ v, f₁ v =
      I * k * 𝓕.ε₀ * E₁ * S.landauDielectric 𝓕 kB T k ω := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hε := 𝓕.ε₀_pos
  have hm := S.mass_pos
  have hl : k ^ 2 * S.debyeLength 𝓕 kB T ^ 2 =
      k ^ 2 * 𝓕.ε₀ * S.mass * thermalSpeed S.mass kB T ^ 2 /
        (2 * S.numberDensity * S.charge ^ 2) := by
    have h2 : 0 ≤ 2 * (kB : ℝ) * T / S.mass := by
      rw [mul_assoc]
      positivity
    have hn := S.numberDensity_pos
    have hq := S.charge_ne_zero
    rw [debyeLength_sq, thermalSpeed, Real.sq_sqrt h2]
    field_simp
  have ha : (thermalSpeed S.mass kB T : ℂ) ≠ 0 := ofReal_ne_zero.mpr
      (thermalSpeed_pos S.mass_pos kB T hT).ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hmC : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hεC : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have hnC : (S.numberDensity : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hqC : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  rw [integral_vlasovResponse hk hω hT h, landauDielectric, hl]
  generalize ω / (k * thermalSpeed S.mass kB T) * plasmaDispersion
      (ω / (k * thermalSpeed S.mass kB T)) = W
  push_cast
  field_simp
  ring

end PlasmaSpecies
