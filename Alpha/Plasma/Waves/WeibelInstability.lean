/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionImaginary
public import Alpha.Plasma.Waves.LandauDielectric
public import PhyslibAlpha.KineticTheory.Maxwellian.BiMaxwellian
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-!

# The Weibel instability

A temperature anisotropy generates a magnetic field.

## i. Overview

A plasma without a magnetic field has a bi-Maxwellian velocity distribution, with temperature `T₂`
along the wavevector of a transverse wave and temperature `T₁` across it. The wave is
proportional to `exp (i (k z - ω t))`, with the electric field along the `x` axis and the magnetic
field along the `y` axis. The linearized Vlasov equation gives the current, and Ampère's law gives
the dispersion relation

`ω² - c² k² - ω_p² (1 - (T₁ / T₂) (1 + ζ Z(ζ))) = 0`, with `ζ = ω / (k v_T)`,

where `Z` is the plasma dispersion function and `v_T` the thermal speed for the temperature `T₂`.
A purely growing wave with the wavenumber `k` exists if and only if
`c² k² < ω_p² (T₁ / T₂ - 1)`. The anisotropy is then unstable for long wavelengths if `T₂ < T₁`.

The velocity component along the magnetic field of the wave does not enter. Distribution functions
are integrated over it, and velocities are pairs `(v_x, v_z)`.

## ii. Key results

- `PlasmaSpecies.IsTransverseResponse` : The linearized Vlasov equation for a transverse wave.
- `PlasmaSpecies.ampere_transverseResponse` : Ampère's law in terms of the dispersion function.
- `PlasmaSpecies.exists_isTransverseMode_iff` : The dispersion relation for waves with a nonzero
  electric field.
- `Plasma.exists_growing_transverseDispersion_iff` : The criterion for a growing wave.
- `Plasma.growing_transverseDispersion_unique` : The growth rate is unique.
- `PlasmaSpecies.exists_weibel_instability_iff` : Instability for some wavenumber.

## iii. Table of contents

- A. The current of a transverse wave
- B. The dispersion relation
- C. The instability

## iv. References

* E. S. Weibel, Spontaneously growing transverse waves in a plasma due to an anisotropic velocity
  distribution, Physical Review Letters 2, 83 (1959). [ref: weibel_1959]
-/

@[expose] public section

open ClassicalMechanics
open KineticTheory
open Complex Electromagnetism MeasureTheory Set

namespace Plasma

/-- The dispersion function `ω² - c² k² - P (1 - A (1 + ζ Z(ζ)))` with `ζ = ω / (k v)` for
transverse waves in a bi-Maxwellian plasma, with the speed of light `c`, the square `P` of the
plasma frequency, the ratio `A` of the temperatures across and along the wavevector, and the thermal
speed `v` along the wavevector. -/
noncomputable def transverseDispersion (c P A v k : ℝ) (ω : ℂ) : ℂ :=
  ω ^ 2 - (c * k) ^ 2 - P * (1 - A * (1 + ω / (k * v) * plasmaDispersion (ω / (k * v))))

end Plasma

namespace ClassicalMechanics.ChargedParticle

variable {kB : BoltzmannConstant} {s : ChargedParticle} {T₁ : Temperature}

/-!

## A. The current of a transverse wave

-/

variable (kB s) in
/-- The bi-Maxwellian distribution of the velocity components `(v_x, v_z)`, with temperature `T₁`
across and `T₂` along the wavevector. -/
noncomputable def biMaxwellianPlane (T₁ T₂ : Temperature) (n : ℝ) (v : ℝ × ℝ) : ℝ :=
  s.maxwellianDensity kB T₁ n v.1 * s.maxwellianDensity kB T₂ 1 v.2

open VelocityDistribution in
/-- The bi-Maxwellian in three dimensions, with the third axis along the wavevector, is the product
of `biMaxwellianPlane` and the Maxwellian distribution of the remaining velocity component. -/
lemma biMaxwellian_eq_biMaxwellianPlane_mul (T₁ T₂ : Temperature) (n : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : biMaxwellian s.mass kB T₁ T₂ n 0 v =
      s.biMaxwellianPlane kB T₁ T₂ n (v 0, v 2) * s.maxwellianDensity kB T₁ 1 (v 1) := by
  simp only [biMaxwellianPlane, maxwellianDensity_eq_gaussianPDFReal, biMaxwellian,
    gaussianDistribution, Fin.prod_univ_three, PiLp.zero_apply, Matrix.cons_val]
  ring

/-- The second moment of the Maxwellian distribution of one velocity component. -/
lemma integral_sq_mul_maxwellianDensity (hT : 0 < (T₁ : ℝ)) (n : ℝ) :
    ∫ v, v ^ 2 * s.maxwellianDensity kB T₁ n v = n * thermalSpeed s.mass kB T₁ ^ 2 / 2 := by
  have ha := thermalSpeed_pos s.mass_pos kB T₁ hT
  set a := thermalSpeed s.mass kB T₁ with ha'
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h0 : ∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2) = √Real.pi / 2 := by
    have hi0 : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
      simpa using integrable_exp_neg_mul_sq one_pos
    have hi1 : Integrable fun t : ℝ => t * Real.exp (-t ^ 2) := by
      simpa using integrable_mul_exp_neg_mul_sq one_pos
    have hi2 : Integrable fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2) := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq one_pos (s := 2) (by norm_num)
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t * Real.exp (-t ^ 2))
        (Real.exp (-t ^ 2) - 2 * (t ^ 2 * Real.exp (-t ^ 2))) t := by
      refine ((hasDerivAt_id t).fun_mul (hasDerivAt_pow 2 t).fun_neg.exp).congr_deriv ?_
      simp only [id]
      ring
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi0.sub (hi2.const_mul 2)) hi1
    rw [integral_sub hi0 (hi2.const_mul 2), integral_const_mul] at h
    have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by simpa using integral_gaussian 1
    linarith
  have h := Measure.integral_comp_div (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2)) a
  rw [h0, smul_eq_mul, abs_of_pos ha] at h
  have h1 (v : ℝ) : v ^ 2 * s.maxwellianDensity kB T₁ n v =
      n * a / √Real.pi * ((v / a) ^ 2 * Real.exp (-(v / a) ^ 2)) := by
    simp only [maxwellianDensity, ← ha']
    field_simp
  simp only [h1]
  rw [integral_const_mul, h]
  field_simp

/-- The Maxwellian distribution of one velocity component has the integral `n`. -/
lemma integral_maxwellianDensity (hT : 0 < (T₁ : ℝ)) (n : ℝ) :
    ∫ v, s.maxwellianDensity kB T₁ n v = n := by
  have ha := thermalSpeed_pos s.mass_pos kB T₁ hT
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [maxwellianDensity]
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => Real.exp (-t ^ 2))]
  have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by simpa using integral_gaussian 1
  rw [hg, smul_eq_mul, abs_of_pos ha]
  field_simp

/-- The Maxwellian distribution of one velocity component is integrable. -/
lemma integrable_maxwellianDensity (hT : 0 < (T₁ : ℝ)) (n : ℝ) :
    Integrable (s.maxwellianDensity kB T₁ n) := by
  have h : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  exact (h.comp_div (thermalSpeed_pos s.mass_pos kB T₁ hT).ne').const_mul _

end ClassicalMechanics.ChargedParticle

namespace PlasmaSpecies

open ClassicalMechanics Plasma

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {S : PlasmaSpecies} {T₁ T₂ : Temperature}
  {k : ℝ} {ω E₁ B₁ : ℂ} {f₁ : ℝ × ℝ → ℂ}

variable (kB S) in
/-- The amplitude `f₁` of the distribution function satisfies the linearized Vlasov equation
`-i (ω - k v_z) f₁ + (q / m) ((E₁ - v_z B₁) ∂f₀/∂v_x + v_x B₁ ∂f₀/∂v_z) = 0` for the bi-Maxwellian
distribution `f₀`, an electric field `E₁` along `x` and a magnetic field `B₁` along `y`. -/
def IsTransverseResponse (T₁ T₂ : Temperature) (k : ℝ) (ω E₁ B₁ : ℂ) (f₁ : ℝ × ℝ → ℂ) : Prop :=
  ∀ v : ℝ × ℝ, -I * (ω - k * v.2) * f₁ v + S.charge / S.mass *
    ((E₁ - v.2 * B₁) *
      (deriv (fun u => S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (u, v.2)) v.1 : ℝ) +
        v.1 * B₁ * (deriv (fun u =>
          S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (v.1, u)) v.2 : ℝ)) = 0

/-- The integral over the velocity component along the wavevector in the current. -/
private lemma integral_maxwellianDensity_div_sub (hk : 0 < k) (hω : 0 < ω.im)
    (hT : 0 < (T₂ : ℝ)) :
    ∫ v : ℝ, (S.maxwellianDensity kB T₂ 1 v : ℂ) * (k * v / (ω - k * v)) =
      -(1 + ω / (k * thermalSpeed S.mass kB T₂) *
        plasmaDispersion (ω / (k * thermalSpeed S.mass kB T₂))) := by
  have ha := thermalSpeed_pos S.mass_pos kB T₂ hT
  set a := thermalSpeed S.mass kB T₂ with ha'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hζ : 0 < (ω / (k * a)).im := by
    rw [← ofReal_mul, div_ofReal_im]
    exact div_pos hω (mul_pos hk ha)
  have hpt (v : ℝ) : (S.maxwellianDensity kB T₂ 1 v : ℂ) * (k * v / (ω - k * v)) =
      -(1 / (√Real.pi * a)) * ((v / a : ℂ) * exp (-(v / a : ℂ) ^ 2) / (v / a - ω / (k * a))) := by
    have hne : ω - k * v ≠ 0 := fun h0 => hω.ne' (by simpa using congrArg im h0)
    have h2 : (v / a - ω / (k * a) : ℂ) = -(ω - k * v) / (k * a) := by
      field_simp
      ring
    rw [h2, ChargedParticle.maxwellianDensity, ← ha']
    push_cast
    generalize exp (-((v : ℂ) / a) ^ 2) = e
    generalize ω - k * v = d at hne
    field_simp
  simp only [hpt]
  rw [integral_const_mul, integral_mul_exp_div_sub hζ ha]
  field_simp

/-- The response is an explicit function of the velocity. -/
private lemma IsTransverseResponse.mul_eq (hω : 0 < ω.im) (hF : k * E₁ = ω * B₁)
    (h : S.IsTransverseResponse kB T₁ T₂ k ω E₁ B₁ f₁) (v : ℝ × ℝ) :
    I * ω * (v.1 * f₁ v) = -(2 * S.charge / S.mass * E₁) *
      (((v.1 ^ 2 * S.maxwellianDensity kB T₁ S.numberDensity v.1 : ℝ) : ℂ) *
        ((S.maxwellianDensity kB T₂ 1 v.2 : ℂ) / (thermalSpeed S.mass kB T₁ : ℂ) ^ 2 +
          (S.maxwellianDensity kB T₂ 1 v.2 : ℂ) * (k * v.2 / (ω - k * v.2)) /
            (thermalSpeed S.mass kB T₂ : ℂ) ^ 2)) := by
  have hne : ω - k * v.2 ≠ 0 := fun h0 => hω.ne' (by simpa using congrArg im h0)
  have h1 := h v
  have hd1 : deriv (fun u => S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (u, v.2)) v.1 =
      -2 * v.1 / thermalSpeed S.mass kB T₁ ^ 2 * S.maxwellianDensity kB T₁ S.numberDensity v.1 *
        S.maxwellianDensity kB T₂ 1 v.2 :=
    ((S.hasDerivAt_maxwellianDensity kB T₁ S.numberDensity v.1).mul_const
      (S.maxwellianDensity kB T₂ 1 v.2)).deriv
  have hd2 : deriv (fun u => S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (v.1, u)) v.2 =
      S.maxwellianDensity kB T₁ S.numberDensity v.1 * (-2 * v.2 / thermalSpeed S.mass kB T₂ ^ 2 *
        S.maxwellianDensity kB T₂ 1 v.2) :=
    ((S.hasDerivAt_maxwellianDensity kB T₂ 1 v.2).const_mul
      (S.maxwellianDensity kB T₁ S.numberDensity v.1)).deriv
  rw [hd1, hd2] at h1
  push_cast at h1 ⊢
  refine mul_left_cancel₀ hne ?_
  generalize (S.maxwellianDensity kB T₁ S.numberDensity v.1 : ℂ) = M at *
  generalize (S.maxwellianDensity kB T₂ 1 v.2 : ℂ) = N at *
  have hc : (ω - k * v.2) * ((k * v.2 : ℂ) / (ω - k * v.2)) = k * v.2 := mul_div_cancel₀ _ hne
  simp only [div_eq_mul_inv] at h1 hc ⊢
  generalize ((thermalSpeed S.mass kB T₁ : ℂ) ^ 2)⁻¹ = a at *
  generalize ((thermalSpeed S.mass kB T₂ : ℂ) ^ 2)⁻¹ = b at *
  generalize (S.mass : ℂ)⁻¹ = m at *
  linear_combination (-ω * v.1) * h1 +
    (2 * S.charge * m * E₁ * v.1 ^ 2 * M * N * b) * hc +
    (2 * S.charge * m * v.1 ^ 2 * M * N * v.2 * (b - a)) * hF

/-- The current of the response to a transverse wave. Faraday's law relates the amplitudes of the
fields by `k E₁ = ω B₁`. -/
lemma integral_transverseResponse (hk : 0 < k) (hω : 0 < ω.im) (hT₁ : 0 < (T₁ : ℝ))
    (hT₂ : 0 < (T₂ : ℝ)) (hF : k * E₁ = ω * B₁)
    (h : S.IsTransverseResponse kB T₁ T₂ k ω E₁ B₁ f₁) :
    I * ω * ∫ v : ℝ × ℝ, v.1 * f₁ v = -(S.numberDensity * S.charge / S.mass * E₁ *
      (1 - ((T₁ : ℝ) / T₂ : ℝ) * (1 + ω / (k * thermalSpeed S.mass kB T₂) *
        plasmaDispersion (ω / (k * thermalSpeed S.mass kB T₂))))) := by
  have ha := thermalSpeed_pos S.mass_pos kB T₁ hT₁
  have hb := thermalSpeed_pos S.mass_pos kB T₂ hT₂
  have hi : Integrable fun v : ℝ => (S.maxwellianDensity kB T₂ 1 v : ℂ) :=
    (ChargedParticle.integrable_maxwellianDensity hT₂ 1).ofReal
  -- The resonant denominator is bounded from below.
  have hi2 : Integrable fun v : ℝ =>
      (S.maxwellianDensity kB T₂ 1 v : ℂ) * (k * v / (ω - k * v)) := by
    have hc : Continuous fun v : ℝ => (k * v / (ω - k * v) : ℂ) :=
      Continuous.div (by fun_prop) (by fun_prop) fun v h0 => hω.ne' (by simpa using congrArg im h0)
    have hbound (v : ℝ) : ‖(k * v / (ω - k * v) : ℂ)‖ ≤ 1 + ‖ω‖ / ω.im := by
      have hne : ω - k * v ≠ 0 := fun h0 => hω.ne' (by simpa using congrArg im h0)
      have h1 : (k * v / (ω - k * v) : ℂ) = -1 + ω / (ω - k * v) := by
        field_simp
        ring
      have h2 : ω.im ≤ ‖ω - k * v‖ := by
        simpa using (le_abs_self _).trans (abs_im_le_norm (ω - k * v))
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_one, norm_div]
      gcongr
    exact hi.mul_bdd (c := 1 + ‖ω‖ / ω.im) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  rw [← integral_const_mul]
  simp only [h.mul_eq hω hF]
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
      (fun x : ℝ => ((x ^ 2 * S.maxwellianDensity kB T₁ S.numberDensity x : ℝ) : ℂ))
      (fun x : ℝ => (S.maxwellianDensity kB T₂ 1 x : ℂ) / (thermalSpeed S.mass kB T₁ : ℂ) ^ 2 +
        (S.maxwellianDensity kB T₂ 1 x : ℂ) * (k * x / (ω - k * x)) /
          (thermalSpeed S.mass kB T₂ : ℂ) ^ 2),
    integral_add (hi.div_const _) (hi2.div_const _), integral_div, integral_div,
    integral_maxwellianDensity_div_sub hk hω hT₂, integral_complex_ofReal, integral_complex_ofReal,
    ChargedParticle.integral_maxwellianDensity hT₂,
    ChargedParticle.integral_sq_mul_maxwellianDensity hT₁]
  generalize ω / (k * thermalSpeed S.mass kB T₂) *
    plasmaDispersion (ω / (k * thermalSpeed S.mass kB T₂)) = W
  have hratio :
      ((T₁ : ℝ) / T₂ : ℝ) = thermalSpeed S.mass kB T₁ ^ 2 / thermalSpeed S.mass kB T₂ ^ 2 := by
    have := kB.val_pos
    have := S.mass_pos
    rw [thermalSpeed_sq S.mass_pos, thermalSpeed_sq S.mass_pos]
    field_simp
  have haC : (thermalSpeed S.mass kB T₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hbC : (thermalSpeed S.mass kB T₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  rw [hratio]
  push_cast
  field_simp
  ring

/-!

## B. The dispersion relation

-/

/-- Ampère's law for the response of a bi-Maxwellian plasma to a transverse wave. The difference of
the two sides of `ε₀ (c² k² - ω²) E₁ = i ω j₁`, where `j₁` is the current of the response, is the
product of `-ε₀ E₁` and the dispersion function. A wave without external currents requires a
zero of the dispersion function. -/
lemma ampere_transverseResponse (hk : 0 < k) (hω : 0 < ω.im) (hT₁ : 0 < (T₁ : ℝ))
    (hT₂ : 0 < (T₂ : ℝ)) (hF : k * E₁ = ω * B₁)
    (h : S.IsTransverseResponse kB T₁ T₂ k ω E₁ B₁ f₁) :
    𝓕.ε₀ * ((𝓕.c * k) ^ 2 - ω ^ 2) * E₁ - I * ω * (S.charge * ∫ v : ℝ × ℝ, v.1 * f₁ v) =
      -(𝓕.ε₀ * E₁ * transverseDispersion 𝓕.c (S.plasmaFrequency 𝓕 ^ 2) (T₁ / T₂)
        (thermalSpeed S.mass kB T₂) k ω) := by
  have h1 := integral_transverseResponse hk hω hT₁ hT₂ hF h
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_pos.ne'
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  have h2 : (𝓕.ε₀ : ℂ) * ((S.plasmaFrequency 𝓕 ^ 2 : ℝ) : ℂ) =
      S.charge * (S.numberDensity * S.charge / S.mass) := by
    rw [plasmaFrequency_sq _ _]
    push_cast
    field_simp
  rw [transverseDispersion]
  linear_combination (-(S.charge : ℂ)) * h1 - E₁ * (1 - ((T₁ : ℝ) / T₂ : ℝ) *
    (1 + ω / (k * thermalSpeed S.mass kB T₂) * plasmaDispersion
        (ω / (k * thermalSpeed S.mass kB T₂)))) * h2

/-- The amplitudes `E₁` and `B₁` of the fields and `f₁` of the distribution function of a transverse
wave satisfy the linearized Vlasov equation, Faraday's law `k E₁ = ω B₁` and Ampère's law
`ε₀ (c² k² - ω²) E₁ = i ω j₁`, where `j₁` is the current of the response. The other species are at
rest and only neutralize the charge. -/
structure IsTransverseMode (𝓕 : FreeSpace) (kB : BoltzmannConstant) (S : PlasmaSpecies)
    (T₁ T₂ : Temperature) (k : ℝ) (ω E₁ B₁ : ℂ) (f₁ : ℝ × ℝ → ℂ) : Prop where
  /-- The linearized Vlasov equation. -/
  vlasov : S.IsTransverseResponse kB T₁ T₂ k ω E₁ B₁ f₁
  /-- Faraday's law. -/
  faraday : k * E₁ = ω * B₁
  /-- Ampère's law. -/
  ampere : 𝓕.ε₀ * ((𝓕.c * k) ^ 2 - ω ^ 2) * E₁ =
    I * ω * (S.charge * ∫ v : ℝ × ℝ, v.1 * f₁ v)

/-- At a frequency in the upper half-plane there is a transverse wave with a nonzero electric field
if and only if the dispersion function is zero. -/
lemma exists_isTransverseMode_iff (hk : 0 < k) (hω : 0 < ω.im) (hT₁ : 0 < (T₁ : ℝ))
    (hT₂ : 0 < (T₂ : ℝ)) :
    (∃ E₁ B₁ f₁, E₁ ≠ 0 ∧ IsTransverseMode 𝓕 kB S T₁ T₂ k ω E₁ B₁ f₁) ↔
      transverseDispersion 𝓕.c (S.plasmaFrequency 𝓕 ^ 2) (T₁ / T₂)
        (thermalSpeed S.mass kB T₂) k ω = 0 := by
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_pos.ne'
  constructor
  · rintro ⟨E₁, B₁, f₁, hE, h⟩
    have h1 := ampere_transverseResponse (𝓕 := 𝓕) hk hω hT₁ hT₂ h.faraday h.vlasov
    rw [h.ampere, sub_self, eq_comm, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hε hE)
  · intro h0
    have hω0 : ω ≠ 0 := fun h => hω.ne' (by simp [h])
    have hF : (k : ℂ) * 1 = ω * (k / ω) := by field_simp
    -- The solution of the linearized Vlasov equation for the electric field one.
    let f₁ : ℝ × ℝ → ℂ := fun v => S.charge / S.mass *
      ((1 - v.2 * (k / ω)) *
        (deriv (fun u => S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (u, v.2)) v.1 : ℝ) +
          v.1 * (k / ω) * (deriv (fun u =>
            S.biMaxwellianPlane kB T₁ T₂ S.numberDensity (v.1, u)) v.2 : ℝ)) / (I * (ω - k * v.2))
    have hf : S.IsTransverseResponse kB T₁ T₂ k ω 1 (k / ω) f₁ := fun v => by
      have hne : I * (ω - k * v.2) ≠ 0 :=
        mul_ne_zero I_ne_zero fun h0 => hω.ne' (by simpa using congrArg im h0)
      rw [neg_mul, neg_mul, mul_div_cancel₀ _ hne, neg_add_cancel]
    refine ⟨1, k / ω, f₁, one_ne_zero, hf, hF, ?_⟩
    have h1 := ampere_transverseResponse (𝓕 := 𝓕) hk hω hT₁ hT₂ hF hf
    rwa [h0, mul_zero, neg_zero, sub_eq_zero] at h1

end PlasmaSpecies

namespace Plasma

/-!

## C. The instability

-/

variable {c P A v k : ℝ}

/-- The dispersion function is real for purely growing waves. -/
lemma transverseDispersion_I_mul (hv : 0 < v) (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) :
    transverseDispersion c P A v k (I * γ) =
      ((-(γ ^ 2 + (c * k) ^ 2 + P * (1 - A * plasmaDispersionImag (γ / (k * v)))) : ℝ) : ℂ) := by
  have h := ofReal_plasmaDispersionImag (div_pos hγ (mul_pos hk hv))
  have h1 : I * γ / (k * v) = I * ((γ / (k * v) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [transverseDispersion, h1]
  push_cast at h ⊢
  rw [h]
  linear_combination (γ : ℂ) ^ 2 * I_sq

/-- A purely growing transverse wave with the wavenumber `k` exists if and only if
`c² k² < ω_p² (A - 1)`, where `A` is the ratio of the temperatures across and along the
wavevector. -/
lemma exists_growing_transverseDispersion_iff (hv : 0 < v) (hk : 0 < k) (hP : 0 ≤ P)
    (hA : 0 ≤ A) :
    (∃ γ : ℝ, 0 < γ ∧ transverseDispersion c P A v k (I * γ) = 0) ↔
      (c * k) ^ 2 < P * (A - 1) := by
  have hkv := mul_pos hk hv
  constructor
  · rintro ⟨γ, hγ, h⟩
    rw [transverseDispersion_I_mul hv hk hγ, ofReal_eq_zero] at h
    have h1 := plasmaDispersionImag_le_one (div_pos hγ hkv).le
    nlinarith [mul_nonneg hP (mul_nonneg hA (sub_nonneg.mpr h1)), pow_pos hγ 2]
  · intro h
    let F (γ : ℝ) : ℝ := γ ^ 2 + (c * k) ^ 2 + P * (1 - A * plasmaDispersionImag (γ / (k * v)))
    have hF : Continuous F := by fun_prop
    have h0 : F 0 < 0 := by
      simp only [F, zero_div, plasmaDispersionImag_zero]
      linarith
    set Γ : ℝ := √(P * A) with hΓ
    have hΓ0 : 0 ≤ Γ := Real.sqrt_nonneg _
    have h1 : 0 ≤ F Γ := by
      have h2 := plasmaDispersionImag_le_one (div_nonneg hΓ0 hkv.le)
      have h3 : Γ ^ 2 = P * A := Real.sq_sqrt (mul_nonneg hP hA)
      simp only [F]
      nlinarith [mul_nonneg hP (mul_nonneg hA (sub_nonneg.mpr h2)), sq_nonneg (c * k)]
    obtain ⟨γ, hγ, hγ0⟩ := intermediate_value_Icc hΓ0 hF.continuousOn ⟨h0.le, h1⟩
    have hpos : 0 < γ := hγ.1.lt_of_ne fun h => by
      rw [← h] at hγ0
      exact h0.ne hγ0
    refine ⟨γ, hpos, ?_⟩
    rw [transverseDispersion_I_mul hv hk hpos, ofReal_eq_zero, neg_eq_zero]
    exact hγ0

/-- A wavenumber has at most one growth rate of a purely growing transverse wave. -/
lemma growing_transverseDispersion_unique (hv : 0 < v) (hk : 0 < k) (hP : 0 ≤ P) (hA : 0 ≤ A)
    {γ₁ γ₂ : ℝ} (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₁' : transverseDispersion c P A v k (I * γ₁) = 0)
    (h₂' : transverseDispersion c P A v k (I * γ₂) = 0) : γ₁ = γ₂ := by
  have hkv := mul_pos hk hv
  wlog hlt : γ₁ < γ₂ generalizing γ₁ γ₂
  · rcases (not_lt.mp hlt).eq_or_lt with h | h
    · exact h.symm
    · exact (this h₂ h₁ h₂' h₁' h).symm
  rw [transverseDispersion_I_mul hv hk h₁, ofReal_eq_zero] at h₁'
  rw [transverseDispersion_I_mul hv hk h₂, ofReal_eq_zero] at h₂'
  have h := antitoneOn_plasmaDispersionImag (mem_Ici.mpr (div_pos h₁ hkv).le)
    (mem_Ici.mpr (div_pos h₂ hkv).le) (by gcongr : γ₁ / (k * v) ≤ γ₂ / (k * v))
  nlinarith [mul_nonneg hP (mul_nonneg hA (sub_nonneg.mpr h)),
    pow_lt_pow_left₀ hlt h₁.le two_ne_zero]

end Plasma

namespace PlasmaSpecies

open ClassicalMechanics Plasma

/-- A bi-Maxwellian plasma has a purely growing transverse wave for some wavenumber if and only if
the temperature `T₂` along the wavevector is less than the temperature `T₁` across it. -/
lemma exists_weibel_instability_iff (𝓕 : FreeSpace) (kB : BoltzmannConstant) (S : PlasmaSpecies)
    {T₁ T₂ : Temperature} (hT₁ : 0 < (T₁ : ℝ))
    (hT₂ : 0 < (T₂ : ℝ)) :
    (∃ k > 0, ∃ γ > 0, ∃ E₁ B₁ f₁, E₁ ≠ 0 ∧
      IsTransverseMode 𝓕 kB S T₁ T₂ k (I * (γ : ℝ)) E₁ B₁ f₁) ↔ (T₂ : ℝ) < T₁ := by
  have hv := thermalSpeed_pos S.mass_pos kB T₂ hT₂
  have hP := pow_pos (S.plasmaFrequency_pos 𝓕) 2
  have hA : 0 ≤ (T₁ : ℝ) / T₂ := div_nonneg T₁.val.2 hT₂.le
  have hA' : (T₂ : ℝ) < T₁ ↔ 0 < (T₁ : ℝ) / T₂ - 1 := by rw [sub_pos, one_lt_div hT₂]
  have hmode {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) := exists_isTransverseMode_iff (𝓕 := 𝓕) (kB := kB)
    (S := S) (ω := I * γ) hk (by simpa using hγ) hT₁ hT₂
  rw [hA']
  constructor
  · rintro ⟨k, hk, γ, hγ, h⟩
    have h1 := (exists_growing_transverseDispersion_iff hv hk hP.le hA).mp
      ⟨γ, hγ, (hmode hk hγ).mp h⟩
    exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt h1) hP.le
  · intro h
    have hc : 0 < (𝓕.c : ℝ) := 𝓕.c.val_pos
    have hr := mul_pos hP h
    set r := S.plasmaFrequency 𝓕 ^ 2 * ((T₁ : ℝ) / T₂ - 1)
    have hk : 0 < √(r / 2) / 𝓕.c := by positivity
    have hlt : (𝓕.c * (√(r / 2) / 𝓕.c)) ^ 2 < r := by
      rw [mul_div_cancel₀ _ hc.ne', Real.sq_sqrt (by positivity)]
      exact half_lt_self hr
    obtain ⟨γ, hγ, h0⟩ := (exists_growing_transverseDispersion_iff hv hk hP.le hA).mpr hlt
    exact ⟨_, hk, γ, hγ, (hmode hk hγ).mpr h0⟩

end PlasmaSpecies
