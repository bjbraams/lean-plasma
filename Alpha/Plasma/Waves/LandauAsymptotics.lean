/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.HalfLineFourier
public import Alpha.Plasma.Waves.LandauInitialValue
import Alpha.Mathematics.ForMathlib.VolterraResidues
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionBoundary
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionHalfLine
import Alpha.Plasma.Waves.ElectrostaticStability
import Alpha.Plasma.Waves.LandauDamping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
/-!

# Landau damping for all wavenumbers

The electric field of a perturbed Maxwellian plasma decays exponentially.

## i. Overview

Let a perturbation `f(t, v) exp (i k x)` of a Maxwellian plasma and its electric field
`E(t) exp (i k x)` satisfy the linearized Vlasov equation and Gauss's law. The field satisfies the
integral equation `E(t) = S(t) + ∫_0^t K(t - s) E(s) ds` of
`Alpha.Plasma.Waves.LandauInitialValue`, where `S` is the field of free particles. Let

`Ŝ(ω) = ∫_0^∞ S(t) exp (i ω t) dt`.

The same integral of the kernel is `1 - D(ω)` for every complex `ω`, where `D` is Landau's
dielectric function with its analytic continuation to the lower half-plane. The equation becomes
`D(ω) Ê(ω) = Ŝ(ω)`.

The dielectric function has no zero in the upper half-plane or on the real axis. The zeros are
bounded away from the real axis, and the field decays exponentially for every wavenumber `k > 0` if
the field of free particles does.

The zeros `z` of `D` with `Im z > -γ` give the behaviour of the field for long times. If they are
simple, then

`E(t) = -i ∑ Ŝ(z) / D'(z) exp (-i z t) + O(exp (-γ t))`.

This is Landau's result. Each term is a wave with the frequency `Re z` and the damping rate `-Im z`.
Simplicity of the zeros is an assumption here. It is proved in
`Alpha.Plasma.Waves.LandauDamping` for the zero near the plasma frequency if `k λ_D` is small.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.halfLineFourier_fieldKernel` : The Fourier integral of the
  kernel.
- `ClassicalMechanics.ChargedParticle.exists_landauDielectric_ne_zero` : A strip below the real axis
  without zeros.
- `ClassicalMechanics.ChargedParticle.finite_setOf_landauDielectric_eq_zero` : The zeros above a
  given line.
- `Plasma.IsLinearizedVlasovPoissonSolution.exists_norm_field_le_of_pos` : Exponential decay for
  every wavenumber.
- `Plasma.IsLinearizedVlasovPoissonSolution.exists_norm_field_sub_sum_le` : The field as a sum over
  the zeros of the dielectric function.

## iii. Table of contents

- A. The Fourier integral of the kernel
- B. The zeros of the dielectric function
- C. The decay of the field
- D. The sum over the zeros

## iv. References

* L. Landau, On the vibrations of the electronic plasma. [ref: landau_1946]
* D. R. Nicholson, Introduction to Plasma Theory, on Landau damping. [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open KineticTheory

open Complex Electromagnetism Filter MeasureTheory Set Topology

variable {𝓕 : FreeSpace} {kB : BoltzmannConstant} {s : ChargedParticle} {T : Temperature} {n k : ℝ}

/-!

## A. The Fourier integral of the kernel

-/

/-- The thermal speed in terms of the Debye length and the plasma frequency. -/
private lemma thermalSpeed_sq_eq (hq : s.charge ≠ 0) (hn : 0 < n) :
    thermalSpeed s.mass kB T ^ 2 = 2 * s.debyeLength 𝓕 kB T n ^ 2 * s.plasmaFrequency 𝓕 n ^ 2 := by
  rw [thermalSpeed_eq_sqrt_two_mul, rmsVelocityComponent,
    ← s.debyeLength_mul_plasmaFrequency 𝓕 kB T hq hn, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The kernel in terms of the first moment of a Gaussian function. -/
private lemma fieldKernel_eq (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k) (τ : ℝ) :
    fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k τ =
      -((2 * s.plasmaFrequency 𝓕 n ^ 2 / (k * thermalSpeed s.mass kB T) : ℝ) : ℂ) *
        (((k * thermalSpeed s.mass kB T * τ : ℝ) : ℂ) / 2 *
          exp (-(((k * thermalSpeed s.mass kB T * τ : ℝ) : ℂ) ^ 2 / 4))) := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have haC : (thermalSpeed s.mass kB T : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have h1 : -(((k * thermalSpeed s.mass kB T * τ : ℝ) : ℂ) ^ 2 / 4) =
      ((-(k * thermalSpeed s.mass kB T * τ / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [ChargedParticle.fieldKernel_maxwellianDensity hT hn.le hk.ne', h1]
  push_cast
  field_simp

/-- The kernel is bounded by exponential functions of every rate. -/
private lemma norm_fieldKernel_le (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k) (c : ℝ) :
    ∃ B : ℝ, ∀ t, 0 ≤ t →
      ‖fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k t‖ ≤ B * Real.exp (-(c * t)) := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hka : 0 < k * thermalSpeed s.mass kB T := mul_pos hk ha
  refine ⟨‖(-((2 * s.plasmaFrequency 𝓕 n ^ 2 / (k * thermalSpeed s.mass kB T) : ℝ) : ℂ))‖ *
    Real.exp ((c / (k * thermalSpeed s.mass kB T) + 1) ^ 2), fun t ht => ?_⟩
  have h1 := norm_half_mul_gaussian_quarter_le (c / (k * thermalSpeed s.mass kB T))
    (mul_nonneg hka.le ht)
  have h2 : c / (k * thermalSpeed s.mass kB T) * (k * thermalSpeed s.mass kB T * t) = c * t := by
    field_simp
  rw [h2] at h1
  rw [fieldKernel_eq hn hT hk, norm_mul]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- The Fourier integral of the kernel on the half-line is `1 - D(ω)` with Landau's dielectric
function `D`, for every complex frequency `ω`. -/
lemma _root_.ClassicalMechanics.ChargedParticle.halfLineFourier_fieldKernel (hq : s.charge ≠ 0)
    (hn : 0 < n) (hT : 0 < (T : ℝ))
    (hk : 0 < k) (ω : ℂ) :
    halfLineFourier (fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k) ω =
      1 - s.landauDielectric 𝓕 kB T n k ω := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hl : 0 < s.debyeLength 𝓕 kB T n := ChargedParticle.debyeLength_pos hq hn hT
  have hal := thermalSpeed_sq_eq (𝓕 := 𝓕) (kB := kB) (T := T) hq hn
  set a := thermalSpeed s.mass kB T with ha'
  have hka : 0 < k * a := mul_pos hk ha
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have h1 := integral_comp_mul_left_Ioi (fun σ : ℝ => exp (I * (ω / (k * a)) * σ) *
    ((σ : ℂ) / 2 * exp (-((σ : ℂ) ^ 2 / 4)))) 0 hka
  rw [mul_zero] at h1
  rw [ChargedParticle.landauDielectric, ← ha', one_add_mul_plasmaDispersion_eq_halfLineFourier]
  have h2 : halfLineFourier (fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k) ω =
      -((2 * s.plasmaFrequency 𝓕 n ^ 2 / (k * a) : ℝ) : ℂ) * ((k * a)⁻¹ : ℝ) *
        halfLineFourier (fun σ : ℝ => (σ : ℂ) / 2 * exp (-((σ : ℂ) ^ 2 / 4))) (ω / (k * a)) := by
    rw [halfLineFourier, halfLineFourier, mul_assoc, ← real_smul, ← h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have h3 : I * (ω / (k * a)) * ((k * a * τ : ℝ) : ℂ) = I * ω * τ := by
      push_cast
      field_simp
    simp only
    rw [h3, fieldKernel_eq hn hT hk, ← ha']
    ring
  rw [h2]
  generalize halfLineFourier (fun σ : ℝ => (σ : ℂ) / 2 * exp (-((σ : ℂ) ^ 2 / 4)))
    (ω / (k * a)) = J
  have h4 : 2 * s.plasmaFrequency 𝓕 n ^ 2 / (k * a) * (k * a)⁻¹ =
      (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2)⁻¹ := by
    have hp := s.plasmaFrequency_pos 𝓕 hq hn
    have h5 : 2 * s.plasmaFrequency 𝓕 n ^ 2 / (k * a) * (k * a)⁻¹ =
        2 * s.plasmaFrequency 𝓕 n ^ 2 / (k ^ 2 * a ^ 2) := by
      field_simp
    rw [h5, hal]
    field_simp
  rw [neg_mul, ← ofReal_mul, h4, ofReal_inv]
  ring

/-- The Fourier integral of the kernel decays as `(Re ω)⁻²` in every half-plane `Im ω ≥ -γ`. -/
private lemma exists_norm_halfLineFourier_fieldKernel_le (hq : s.charge ≠ 0) (hn : 0 < n)
    (hT : 0 < (T : ℝ)) (hk : 0 < k) (γ : ℝ) :
    ∃ C ρ : ℝ, ∀ ω : ℂ, -γ ≤ ω.im → ρ ≤ |ω.re| →
      ‖halfLineFourier (fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k) ω‖ ≤ C / ω.re ^ 2 := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hl : 0 < s.debyeLength 𝓕 kB T n := ChargedParticle.debyeLength_pos hq hn hT
  obtain ⟨C, hC, h⟩ := exists_norm_one_add_mul_plasmaDispersion_le
  have hka : 0 < k * thermalSpeed s.mass kB T := mul_pos hk ha
  refine ⟨C * (k * thermalSpeed s.mass kB T) ^ 2 / (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2),
    max (k * thermalSpeed s.mass kB T) (2 * γ), fun ω h1 h2 => ?_⟩
  have h3 : k * thermalSpeed s.mass kB T ≤ |ω.re| := (le_max_left _ _).trans h2
  have h4 : 2 * γ ≤ |ω.re| := (le_max_right _ _).trans h2
  have hre : (ω / (k * thermalSpeed s.mass kB T)).re = ω.re / (k * thermalSpeed s.mass kB T) := by
    rw [← ofReal_mul, div_ofReal_re]
  have him : (ω / (k * thermalSpeed s.mass kB T)).im = ω.im / (k * thermalSpeed s.mass kB T) := by
    rw [← ofReal_mul, div_ofReal_im]
  have h5 : |ω.re| / (k * thermalSpeed s.mass kB T) ≤ ‖ω / (k * thermalSpeed s.mass kB T)‖ := by
    have h6 := abs_re_le_norm (ω / (k * thermalSpeed s.mass kB T))
    rwa [hre, abs_div, abs_of_pos hka] at h6
  have hω : 0 < |ω.re| := hka.trans_le h3
  have h6 := h (ω / (k * thermalSpeed s.mass kB T)) (((one_le_div hka).mpr h3).trans h5) (by
    rw [hre, him, abs_div, abs_of_pos hka, ← mul_div_assoc, ← neg_div]
    gcongr
    linarith)
  rw [ChargedParticle.halfLineFourier_fieldKernel hq hn hT hk, ChargedParticle.landauDielectric,
    sub_add_cancel_left, norm_neg, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ C / (|ω.re| / (k * thermalSpeed s.mass kB T)) ^ 2 /
        (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2) := by
        gcongr
        exact h6.trans (by gcongr)
    _ = _ := by
        rw [div_pow, sq_abs]
        field_simp

/-!

## B. The zeros of the dielectric function

-/

/-- The derivative of the Gaussian function. -/
private lemma deriv_exp_neg_sq :
    deriv (fun v : ℝ => Real.exp (-v ^ 2)) = fun v => -2 * v * Real.exp (-v ^ 2) := by
  funext v
  refine (((hasDerivAt_id v).fun_pow 2).fun_neg.exp.congr_deriv ?_).deriv
  simp only [id]
  push_cast
  ring

/-- The velocity integral in the dielectric function of a Gaussian distribution in terms of the
plasma dispersion function. -/
private lemma integral_deriv_gaussian_div_sub {ζ : ℂ} (h0 : 0 < ζ.im) :
    ∫ v : ℝ, ((deriv (fun v : ℝ => Real.exp (-v ^ 2)) v : ℝ) : ℂ) / (v - ζ) =
      -(2 * √Real.pi) * (1 + ζ * plasmaDispersion ζ) := by
  have h1 := integral_mul_gaussian_div_sub h0
  have hπC : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2 : ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - ζ) = √Real.pi * plasmaDispersion ζ := by
    rw [plasmaDispersion_eq_integral h0, mul_inv_cancel_left₀ hπC]
  rw [h2] at h1
  have h3 : ∫ v : ℝ, ((deriv (fun v : ℝ => Real.exp (-v ^ 2)) v : ℝ) : ℂ) / (v - ζ) =
      ∫ v : ℝ, (-2) * (v * exp (-(v : ℂ) ^ 2) / (v - ζ)) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [deriv_exp_neg_sq]
    push_cast
    ring
  rw [h3, integral_const_mul, h1]
  ring

/-- The function `d² + 1 + x Z x` has no real zero. Its imaginary part `√π x exp (-x²)` vanishes
only at `x = 0`, where the value is `d² + 1`. -/
private lemma sq_add_one_add_ne_zero_of_im_eq_zero (d : ℝ) {ζ : ℂ} (h0 : 0 = ζ.im) :
    ((d ^ 2 : ℝ) : ℂ) + (1 + ζ * plasmaDispersion ζ) ≠ 0 := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  intro h
  have hx : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [← h0])
  rw [← hx] at h
  have h1 := congrArg im h
  rw [add_im, ofReal_im, add_im, one_im, im_ofReal_mul, plasmaDispersion_ofReal_im, zero_im,
    zero_add, zero_add] at h1
  have h2 : ζ.re = 0 := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 (by positivity)
  rw [h2, ofReal_zero, zero_mul, add_zero] at h
  have h3 : d ^ 2 + 1 = 0 := by exact_mod_cast h
  have h4 := sq_nonneg d
  linarith

/-- The function `d² + 1 + ζ Z ζ` has no zero in the open upper half-plane for `d > 0`, because a
Gaussian distribution is stable. -/
private lemma sq_add_one_add_ne_zero_of_im_pos {d : ℝ} (hd : 0 < d) {ζ : ℂ} (h0 : 0 < ζ.im) :
    ((d ^ 2 : ℝ) : ℂ) + (1 + ζ * plasmaDispersion ζ) ≠ 0 := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 = 2 * √Real.pi * d ^ 2 :=
    ⟨√(2 * √Real.pi * d ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hstab := electrostaticDielectric_ne_zero (F := fun v : ℝ => Real.exp (-v ^ 2)) (v₀ := 0)
    (k := κ) hκ.ne' h0 (fun v hv w hw hvw => Real.exp_le_exp.mpr (neg_le_neg
      (by nlinarith [show v ≤ 0 from hv, show w ≤ 0 from hw])))
    (fun v hv w hw hvw => Real.exp_le_exp.mpr (neg_le_neg
      (by nlinarith [show 0 ≤ v from hv, show 0 ≤ w from hw]))) (by
      rw [deriv_exp_neg_sq]
      refine ((integrable_mul_exp_neg_mul_sq one_pos).const_mul (-2)).congr
        (Eventually.of_forall fun v => ?_)
      simp only [neg_mul, one_mul]
      ring)
  intro h
  refine hstab ?_
  have hκC : (κ : ℂ) ^ 2 = 2 * √Real.pi * (d : ℂ) ^ 2 := by exact_mod_cast hκ2
  have hπC : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have hdC : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have h4 : 1 + ζ * plasmaDispersion ζ = -(d : ℂ) ^ 2 := by
    push_cast at h
    linear_combination h
  rw [electrostaticDielectric, integral_deriv_gaussian_div_sub h0, hκC, h4]
  field_simp
  ring

/-- The function `d² + 1 + ζ Z ζ` has no zero in the closed upper half-plane for `d > 0`. -/
private lemma sq_add_one_add_ne_zero {d : ℝ} (hd : 0 < d) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ((d ^ 2 : ℝ) : ℂ) + (1 + ζ * plasmaDispersion ζ) ≠ 0 := by
  rcases eq_or_lt_of_le hζ with h0 | h0
  · exact sq_add_one_add_ne_zero_of_im_eq_zero d h0
  · exact sq_add_one_add_ne_zero_of_im_pos hd h0

/-- The dielectric function of a Maxwellian plasma has no zero in the closed upper half-plane. -/
lemma _root_.ClassicalMechanics.ChargedParticle.landauDielectric_ne_zero (hq : s.charge ≠ 0)
    (hn : 0 < n) (hT : 0 < (T : ℝ))
    (hk : 0 < k) {ω : ℂ} (hω : 0 ≤ ω.im) : s.landauDielectric 𝓕 kB T n k ω ≠ 0 := by
  have ha := thermalSpeed_pos s.mass_pos kB T hT
  have hl : 0 < s.debyeLength 𝓕 kB T n := ChargedParticle.debyeLength_pos hq hn hT
  have hd : 0 < k * s.debyeLength 𝓕 kB T n := mul_pos hk hl
  intro h
  rw [ChargedParticle.landauDielectric_eq_zero_iff hd.ne'] at h
  refine sq_add_one_add_ne_zero hd (ζ := ω / (k * thermalSpeed s.mass kB T)) ?_ ?_
  · rw [← ofReal_mul, div_ofReal_im]
    positivity
  · rw [ofReal_pow, ← add_assoc]
    exact h

/-- The dielectric function is an entire function of the frequency. -/
private lemma differentiable_landauDielectric :
    Differentiable ℂ (s.landauDielectric 𝓕 kB T n k) := fun ω =>
  (ChargedParticle.hasDerivAt_landauDielectric ω).differentiableAt

/-- The zeros of the dielectric function with `-γ ≤ Im ω` form a compact set. -/
private lemma isCompact_zeros (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k)
    (γ : ℝ) : IsCompact {ω : ℂ | -γ ≤ ω.im ∧ s.landauDielectric 𝓕 kB T n k ω = 0} := by
  obtain ⟨C, ρ, h⟩ := exists_norm_halfLineFourier_fieldKernel_le (𝓕 := 𝓕) (kB := kB) hq hn hT hk γ
  have hclosed : IsClosed {ω : ℂ | -γ ≤ ω.im ∧ s.landauDielectric 𝓕 kB T n k ω = 0} :=
    (isClosed_le continuous_const continuous_im).inter
      (isClosed_eq differentiable_landauDielectric.continuous continuous_const)
  set R : ℝ := max ρ (|C| + 1) with hR
  refine (isCompact_Icc.reProdIm (isCompact_Icc (a := -γ) (b := 0))).of_isClosed_subset
    (s := Icc (-R) R ×ℂ Icc (-γ) 0) hclosed fun ω hω => ⟨abs_le.mp ?_, hω.1, ?_⟩
  · by_contra hlt
    have h1 := not_le.mp hlt
    have h2 := h ω hω.1 ((le_max_left _ _).trans h1.le)
    have h3 : |C| + 1 < |ω.re| := (le_max_right _ _).trans_lt h1
    have h4 : 0 < ω.re ^ 2 := by
      rw [← sq_abs]
      exact pow_pos (by linarith [abs_nonneg C]) 2
    rw [ChargedParticle.halfLineFourier_fieldKernel hq hn hT hk, hω.2, sub_zero, norm_one,
      le_div_iff₀ h4, ← sq_abs] at h2
    nlinarith [abs_nonneg C, le_abs_self C]
  · by_contra hlt
    exact ChargedParticle.landauDielectric_ne_zero hq hn hT hk (not_le.mp hlt).le hω.2

/-- The zeros of the dielectric function of a Maxwellian plasma are bounded away from the real axis.
There is a strip below the real axis without zeros. -/
lemma _root_.ClassicalMechanics.ChargedParticle.exists_landauDielectric_ne_zero (hq : s.charge ≠ 0)
    (hn : 0 < n) (hT : 0 < (T : ℝ))
    (hk : 0 < k) : ∃ γ : ℝ, 0 < γ ∧
      ∀ ω : ℂ, -γ ≤ ω.im → s.landauDielectric 𝓕 kB T n k ω ≠ 0 := by
  have hc := isCompact_zeros (𝓕 := 𝓕) (kB := kB) hq hn hT hk 1
  rcases eq_empty_or_nonempty {ω : ℂ | -1 ≤ ω.im ∧ s.landauDielectric 𝓕 kB T n k ω = 0} with h | h
  · exact ⟨1, one_pos, fun ω hω h0 => (h ▸ (show ω ∈ {ω : ℂ | -1 ≤ ω.im ∧
      s.landauDielectric 𝓕 kB T n k ω = 0} from ⟨hω, h0⟩) : ω ∈ (∅ : Set ℂ))⟩
  · obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn h continuous_im.continuousOn
    have hz0 : z.im < 0 := by
      by_contra hlt
      exact ChargedParticle.landauDielectric_ne_zero hq hn hT hk (not_lt.mp hlt) hz.2
    refine ⟨-z.im / 2, by linarith, fun ω hω h0 => ?_⟩
    have h1 : ω.im ≤ z.im := hmax ⟨by linarith [hz.1], h0⟩
    linarith

/-- The dielectric function has finitely many zeros in every half-plane `Im ω ≥ -γ`. -/
lemma _root_.ClassicalMechanics.ChargedParticle.finite_setOf_landauDielectric_eq_zero
    (hq : s.charge ≠ 0) (hn : 0 < n)
    (hT : 0 < (T : ℝ)) (hk : 0 < k) (γ : ℝ) :
    {ω : ℂ | -γ ≤ ω.im ∧ s.landauDielectric 𝓕 kB T n k ω = 0}.Finite := by
  by_contra hinf
  obtain ⟨z, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_zeros hq hn hT hk γ) Subset.rfl
  have hfreq := accPt_iff_frequently_nhdsNE.mp hacc
  have han : AnalyticOnNhd ℂ (s.landauDielectric 𝓕 kB T n k) univ :=
    differentiable_landauDielectric.differentiableOn.analyticOnNhd isOpen_univ
  have h0 := han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
    (mem_univ z) (hfreq.mono fun ω hω => hω.2)
  exact ChargedParticle.landauDielectric_ne_zero hq hn hT hk (ω := 0) (by simp) (h0 (mem_univ 0))

/-!

## C. The decay of the field

-/

/-- The decay of the field at a given rate. Let the dielectric function have no zero with
`Im ω ≥ -γ`, where `γ ≥ 0`, and let the field of free particles decay at a rate `γ₀ > γ`. Then the
electric field is bounded by a constant times `exp (-γ t)`. The constant depends on the initial
perturbation only through the bound `A` of the field of free particles. -/
lemma IsLinearizedVlasovPoissonSolution.exists_norm_field_le_of_ne_zero (hq : s.charge ≠ 0)
    (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k) {γ γ₀ : ℝ} (hγ : 0 ≤ γ) (hγ₀ : γ < γ₀)
    (hne : ∀ ω : ℂ, -γ ≤ ω.im → s.landauDielectric 𝓕 kB T n k ω ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ → ℂ) (E : ℝ → ℂ) (A : ℝ),
      IsLinearizedVlasovPoissonSolution 𝓕 s (s.maxwellianDensity kB T n) k f E →
      (∀ t, 0 ≤ t → ‖freeField 𝓕 s k (f 0) t‖ ≤ A * Real.exp (-(γ₀ * t))) →
      ∀ t, 0 ≤ t → ‖E t‖ ≤ C * A * Real.exp (-(γ * t)) := by
  have hf₀ := (integrable_maxwellianDensity (kB := kB) (s := s) hT n).2
  obtain ⟨B, hB⟩ := norm_fieldKernel_le (𝓕 := 𝓕) (kB := kB) (s := s) hn hT hk (γ + 1)
  obtain ⟨C, ρ, h2⟩ := exists_norm_halfLineFourier_fieldKernel_le (𝓕 := 𝓕) (kB := kB) hq hn hT hk γ
  obtain ⟨C', hC', h⟩ := exists_norm_le_of_volterra_of_ne_one
    (continuous_fieldKernel hf₀).continuousOn hB hγ (by linarith) h2 (fun ω hω h1 => hne ω hω (by
      rw [ChargedParticle.halfLineFourier_fieldKernel hq hn hT hk] at h1
      linear_combination -h1)) hγ₀
  exact ⟨C', hC', fun f E A hE hS => h E _ A hE.continuousOn_field
    (continuous_freeField hE.integrable_initial).continuousOn hS
    fun t ht => hE.field_eq hk.ne' hf₀ ht⟩

/-- Landau damping of waves of every wavenumber. In a Maxwellian plasma let the field of free
particles with the initial perturbation decay at the rate `γ₀ > 0`. Then the electric field decays
exponentially. The rate `γ` and the constant `C` depend only on the plasma, `k` and `γ₀`. -/
lemma IsLinearizedVlasovPoissonSolution.exists_norm_field_le_of_pos (hq : s.charge ≠ 0) (hn : 0 < n)
    (hT : 0 < (T : ℝ)) (hk : 0 < k) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ (f : ℝ → ℝ → ℂ) (E : ℝ → ℂ) (A : ℝ),
      IsLinearizedVlasovPoissonSolution 𝓕 s (s.maxwellianDensity kB T n) k f E →
      (∀ t, 0 ≤ t → ‖freeField 𝓕 s k (f 0) t‖ ≤ A * Real.exp (-(γ₀ * t))) →
      ∀ t, 0 ≤ t → ‖E t‖ ≤ C * A * Real.exp (-(γ * t)) := by
  obtain ⟨γ₁, hγ₁, hne⟩ := ChargedParticle.exists_landauDielectric_ne_zero (𝓕 := 𝓕)
    (kB := kB) hq hn hT hk
  have hγ : 0 < min γ₁ (γ₀ / 2) := lt_min hγ₁ (half_pos hγ₀)
  obtain ⟨C, hC, h⟩ := IsLinearizedVlasovPoissonSolution.exists_norm_field_le_of_ne_zero
    (𝓕 := 𝓕) (kB := kB) hq hn hT hk
    hγ.le ((min_le_right _ _).trans_lt (half_lt_self hγ₀))
    fun ω hω => hne ω (by linarith [min_le_left γ₁ (γ₀ / 2)])
  exact ⟨_, C, hγ, hC, h⟩

/-!

## D. The sum over the zeros

-/

/-- Landau's result for the field at long times. Let `Z` be the finite set of the zeros of the
dielectric function `D` with `Im z ≥ -γ`, where `γ ≥ 0`. Let the zeros be simple and not on the line
`Im z = -γ`. Let the field `S` of free particles with the initial perturbation decay at a rate
`γ₀ > γ`. The difference of the electric field and the sum of the terms
`-i Ŝ(z) / D'(z) exp (-i z t)` is bounded by a constant times `exp (-γ t)`. -/
lemma IsLinearizedVlasovPoissonSolution.exists_norm_field_sub_sum_le {f : ℝ → ℝ → ℂ} {E : ℝ → ℂ}
    (h : IsLinearizedVlasovPoissonSolution 𝓕 s (s.maxwellianDensity kB T n) k f E)
    (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ)) (hk : 0 < k) {γ γ₀ A : ℝ}
    (hγ : 0 ≤ γ) (hγ₀ : γ < γ₀) (Z : Finset ℂ)
    (hZ : ∀ ω : ℂ, -γ ≤ ω.im → (s.landauDielectric 𝓕 kB T n k ω = 0 ↔ ω ∈ Z))
    (hZγ : ∀ z ∈ Z, -γ < z.im)
    (hZ' : ∀ z ∈ Z, deriv (s.landauDielectric 𝓕 kB T n k) z ≠ 0)
    (hS : ∀ t, 0 ≤ t → ‖freeField 𝓕 s k (f 0) t‖ ≤ A * Real.exp (-(γ₀ * t))) :
    ∃ C : ℝ, ∀ t, 0 ≤ t →
      ‖E t - ∑ z ∈ Z, -I * halfLineFourier (freeField 𝓕 s k (f 0)) z /
        deriv (s.landauDielectric 𝓕 kB T n k) z * exp (-(I * z * t))‖ ≤
          C * Real.exp (-(γ * t)) := by
  have hf₀ := (integrable_maxwellianDensity (kB := kB) (s := s) hT n).2
  obtain ⟨B, hB⟩ := norm_fieldKernel_le (𝓕 := 𝓕) (kB := kB) (s := s) hn hT hk (γ + 1)
  obtain ⟨C, ρ, h2⟩ := exists_norm_halfLineFourier_fieldKernel_le (𝓕 := 𝓕) (kB := kB) hq hn hT hk γ
  have hK : halfLineFourier (fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k) =
      fun ω => 1 - s.landauDielectric 𝓕 kB T n k ω :=
    funext (ChargedParticle.halfLineFourier_fieldKernel hq hn hT hk)
  have hder (z : ℂ) : deriv (halfLineFourier
      (fieldKernel 𝓕 s (s.maxwellianDensity kB T n) k)) z =
        -deriv (s.landauDielectric 𝓕 kB T n k) z := by
    rw [hK, deriv_const_sub]
  obtain ⟨C', hC'⟩ := exists_norm_sub_sum_le_of_volterra
    (continuous_fieldKernel hf₀).continuousOn hB hγ (by linarith) h2 Z
    (fun ω hω => by rw [← hZ ω hω, hK]; simp) hZγ
    (fun z hz => by rw [hder]; exact neg_ne_zero.mpr (hZ' z hz)) hγ₀ h.continuousOn_field
    (continuous_freeField h.integrable_initial).continuousOn hS
    fun t ht => h.field_eq hk.ne' hf₀ ht
  refine ⟨C', fun t ht => ?_⟩
  have h1 := hC' t ht
  simp only [hder, div_neg] at h1
  simpa only [neg_mul, neg_div] using h1

end Plasma
