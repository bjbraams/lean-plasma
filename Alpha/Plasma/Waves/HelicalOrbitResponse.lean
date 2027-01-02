/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
public import Alpha.Plasma.Waves.BernsteinModes
public import PhyslibAlpha.KineticTheory.Maxwellian.BiMaxwellian
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The response of a hot magnetized plasma by integration along helices

The perturbed distribution function as an integral along the unperturbed orbits.

## i. Overview

A wave `exp (i (k_x x + k_z z - ω t))` propagates at an arbitrary angle to a uniform magnetic field
along the `z` axis. The unperturbed particle orbits are helices with the signed gyrofrequency `Ω`.
The linearized Vlasov equation determines the derivative of the amplitude `f₁` along the helices. If
the amplitude of the wave grows, then the solution is the integral of the source along the orbit
over all earlier times.

The unperturbed distribution function is a bi-Maxwellian with the temperatures `T_⊥` across and
`T_∥` along the magnetic field, in units of energy. For an electrostatic wave the integrals over
velocity and time give the density of the response as a series over the harmonics of the
gyrofrequency. The gyration contributes the weights `exp (-b) I_|j|(b)` with
`b = k_x² T_⊥ / (m Ω²)`. The motion along the magnetic field contributes the integrals

`R_j = ∫ g(u) (ω + (T_⊥ / T_∥ - 1) k_z u) / (ω - j Ω - k_z u) du`

with the Maxwellian distribution `g` of the velocity along the field, which are expressed with the
plasma dispersion function `Z`. For `T_⊥ = T_∥ = T` the density of the response to the potential
`φ₁` is

`-(q φ₁ n / T) (1 + ζ₀ ∑ⱼ exp (-b) I_|j|(b) Z(ζⱼ))`, with `ζⱼ = (ω - j Ω) / (k_z v_T)`.

The velocity is written as `((v_x, v_y), v_z)`.

## ii. Key results

- `Plasma.IsHelicalResponse` : The linearized kinetic equation with a source.
- `Plasma.isHelicalResponse_iff` : Its unique solution is the integral along the orbits.
- `Plasma.integral_helical_harmonics` : The expansion of the integral over velocity and time in
  harmonics of the gyrofrequency.
- `Plasma.parallelResonance_eq` : The integrals over the velocity along the magnetic field.
- `Plasma.biMaxwellian_eq_magnetizedMaxwellian` : The bi-Maxwellian of PhyslibAlpha in these
  variables.
- `Plasma.integral_electrostaticResponse` : The density of the response of a bi-Maxwellian.
- `Plasma.integral_electrostaticResponse_maxwellian` : The density of the response of a Maxwellian.

## iii. Table of contents

- A. Helices
- B. The linearized kinetic equation
- C. The expansion in harmonics
- D. The motion along the magnetic field
- E. The response of a bi-Maxwellian to an electrostatic wave

## iv. References

* T. H. Stix, Waves in Plasmas, on the susceptibilities of a hot plasma in a magnetic field.
  [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Filter MeasureTheory Set Topology

/-!

## A. Helices

-/

/-- The velocity at time `t` of a particle with velocity `v` at time zero that moves on a helix with
the signed gyrofrequency `Ω`. -/
noncomputable def helix (Ω t : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (gyrate Ω t v.1, v.2)

/-- The phase factor of the wave with wavevector components `kx` across and `kz` along the magnetic
field and with frequency `ω` on a helix, relative to its value at time zero. -/
noncomputable def helicalPhase (Ω kx kz : ℝ) (ω : ℂ) (v : (ℝ × ℝ) × ℝ) (t : ℝ) : ℂ :=
  exp (I * (kx * gyrationDisplacement Ω t v.1 + kz * v.2 * t - ω * t))

variable {Ω kx kz : ℝ} {ω : ℂ}

/-- The helix starts at the initial velocity. -/
@[simp]
lemma helix_zero (v : (ℝ × ℝ) × ℝ) : helix Ω 0 v = v := by simp [helix]

/-- The velocity on a helix is a continuous function of time. -/
lemma continuous_helix (v : (ℝ × ℝ) × ℝ) : Continuous fun t => helix Ω t v := by
  unfold helix gyrate
  fun_prop

/-- The motion on a helix over two successive times. -/
lemma helix_helix (t t' : ℝ) (v : (ℝ × ℝ) × ℝ) : helix Ω t' (helix Ω t v) = helix Ω (t + t') v := by
  simp [helix, gyrate_gyrate]

/-- The phase factor is one at the initial time. -/
@[simp]
lemma helicalPhase_zero (v : (ℝ × ℝ) × ℝ) : helicalPhase Ω kx kz ω v 0 = 1 := by
  simp [helicalPhase, gyrationDisplacement]

/-- The displacement over two successive times. -/
lemma gyrationDisplacement_add (t t' : ℝ) (v : ℝ × ℝ) : gyrationDisplacement Ω (t + t') v =
    gyrationDisplacement Ω t v + gyrationDisplacement Ω t' (gyrate Ω t v) := by
  simp only [gyrationDisplacement, gyrate, mul_add, Real.cos_add, Real.sin_add]
  ring

/-- The phase factor over two successive times. -/
lemma helicalPhase_add (t t' : ℝ) (v : (ℝ × ℝ) × ℝ) : helicalPhase Ω kx kz ω v (t + t') =
    helicalPhase Ω kx kz ω v t * helicalPhase Ω kx kz ω (helix Ω t v) t' := by
  simp only [helicalPhase, helix, gyrationDisplacement_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase factor is the product of a factor for the gyration across the magnetic field and a
factor for the motion along the field. -/
lemma helicalPhase_eq_mul (v : (ℝ × ℝ) × ℝ) (t : ℝ) : helicalPhase Ω kx kz ω v t =
    exp (I * (kx * gyrationDisplacement Ω t v.1)) * exp (I * ((kz * v.2 : ℝ) - ω) * t) := by
  rw [helicalPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase factor of the gyration has absolute value one. -/
lemma norm_cexp_gyrationDisplacement (k t : ℝ) (v : ℝ × ℝ) :
    ‖exp (I * (k * gyrationDisplacement Ω t v))‖ = 1 := by
  rw [← ofReal_mul, mul_comm, norm_exp_ofReal_mul_I]

/-- The derivative of the phase factor along a helix. -/
lemma hasDerivAt_helicalPhase (hΩ : Ω ≠ 0) (v : (ℝ × ℝ) × ℝ) (t : ℝ) :
    HasDerivAt (helicalPhase Ω kx kz ω v) (helicalPhase Ω kx kz ω v t *
      (I * (kx * (helix Ω t v).1.1 + kz * v.2 - ω))) t := by
  have h1 := (((hasDerivAt_gyrationDisplacement hΩ t v.1).ofReal_comp.const_mul (kx : ℂ)).fun_add
    ((hasDerivAt_id t).ofReal_comp.const_mul (kz * v.2 : ℂ))).fun_sub
      ((hasDerivAt_id t).ofReal_comp.const_mul ω)
  refine (h1.const_mul I).cexp.congr_deriv ?_
  simp [helicalPhase, helix]

/-- The absolute value of the phase factor. -/
lemma norm_helicalPhase (v : (ℝ × ℝ) × ℝ) (t : ℝ) :
    ‖helicalPhase Ω kx kz ω v t‖ = Real.exp (ω.im * t) := by
  rw [helicalPhase, norm_exp]
  congr 1
  simp

/-- The phase factor is a continuous function of time. -/
lemma continuous_helicalPhase (v : (ℝ × ℝ) × ℝ) : Continuous (helicalPhase Ω kx kz ω v) := by
  unfold helicalPhase gyrationDisplacement
  fun_prop

/-!

## B. The linearized kinetic equation

-/

/-- The amplitude `f₁` satisfies the linearized kinetic equation with the source `S`. The
derivative along the helices contains the term with the unperturbed magnetic field, and the
equation is `-i ω f₁ + i (k_x v_x + k_z v_z) f₁ + (q / m) (v ⨯ B) ⬝ ∂f₁/∂v = S`. -/
def IsHelicalResponse (Ω kx kz : ℝ) (ω : ℂ) (S f₁ : (ℝ × ℝ) × ℝ → ℂ) : Prop :=
  ∀ v, HasDerivAt (fun t : ℝ => f₁ (helix Ω t v))
    (I * (ω - kx * v.1.1 - kz * v.2) * f₁ v + S v) 0

variable {S f₁ : (ℝ × ℝ) × ℝ → ℂ}

/-- A continuous function along a helix is bounded. -/
lemma exists_norm_le_helix (hΩ : Ω ≠ 0) {h : (ℝ × ℝ) × ℝ → ℂ} {v : (ℝ × ℝ) × ℝ}
    (hc : Continuous fun t => h (helix Ω t v)) : ∃ C, ∀ t, ‖h (helix Ω t v)‖ ≤ C := by
  have hper : Function.Periodic (fun t => h (helix Ω t v)) (2 * Real.pi / Ω) := fun t => by
    have he : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by field_simp
    simp only [helix, gyrate, he, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous (by positivity) hc).exists_norm_le
  exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩

/-- The product of a function along a helix and the phase factor of a growing wave is integrable
over earlier times. -/
lemma integrableOn_mul_helicalPhase (hΩ : Ω ≠ 0) (hω : 0 < ω.im) {h : (ℝ × ℝ) × ℝ → ℂ}
    {v : (ℝ × ℝ) × ℝ} (hc : Continuous fun t => h (helix Ω t v)) (s : ℝ) :
    IntegrableOn (fun t => h (helix Ω t v) * helicalPhase Ω kx kz ω v t) (Iic s) := by
  obtain ⟨C, hC⟩ := exists_norm_le_helix hΩ hc
  refine Integrable.mono' (g := fun t => C * Real.exp (ω.im * t))
    ((integrableOn_exp_mul_Iic hω s).const_mul C)
    (hc.mul (continuous_helicalPhase v)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_helicalPhase]
  exact mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le

/-- The solution of the linearized kinetic equation for a growing wave is the integral of the source
along the orbit over all earlier times. -/
lemma IsHelicalResponse.eq_integral (hΩ : Ω ≠ 0) (hω : 0 < ω.im)
    (hS : ∀ v, Continuous fun t => S (helix Ω t v)) (h : IsHelicalResponse Ω kx kz ω S f₁)
    (v : (ℝ × ℝ) × ℝ) :
    f₁ v = ∫ t in Iic (0 : ℝ), S (helix Ω t v) * helicalPhase Ω kx kz ω v t := by
  have horbit (t : ℝ) : HasDerivAt (fun t : ℝ => f₁ (helix Ω t v))
      (I * (ω - kx * (helix Ω t v).1.1 - kz * v.2) * f₁ (helix Ω t v) + S (helix Ω t v)) t := by
    have h1 := h (helix Ω t v)
    simp only [helix_helix] at h1
    have h2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h1)
    simp only [add_sub_cancel] at h2
    exact h2
  have hd (t : ℝ) : HasDerivAt (fun t => f₁ (helix Ω t v) * helicalPhase Ω kx kz ω v t)
      (S (helix Ω t v) * helicalPhase Ω kx kz ω v t) t := by
    refine ((horbit t).fun_mul (hasDerivAt_helicalPhase hΩ v t)).congr_deriv ?_
    ring
  obtain ⟨C, hC⟩ := exists_norm_le_helix hΩ
    (continuous_iff_continuousAt.mpr fun t => (horbit t).continuousAt)
  have hlim : Tendsto (fun t => f₁ (helix Ω t v) * helicalPhase Ω kx kz ω v t) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => C * Real.exp (ω.im * t)) atBot (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hω)).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun t => ?_) h1
    rw [norm_mul, norm_helicalPhase]
    exact mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun t _ => hd t) (integrableOn_mul_helicalPhase hΩ hω (hS v) 0) hlim
  rw [h1, helix_zero, helicalPhase_zero, mul_one, sub_zero]

/-- The linearized kinetic equation for a growing wave has a unique solution. It is the integral of
the source along the orbit over all earlier times. -/
lemma isHelicalResponse_iff (hΩ : Ω ≠ 0) (hω : 0 < ω.im)
    (hS : ∀ v, Continuous fun t => S (helix Ω t v)) : IsHelicalResponse Ω kx kz ω S f₁ ↔
      ∀ v, f₁ v = ∫ t in Iic (0 : ℝ), S (helix Ω t v) * helicalPhase Ω kx kz ω v t := by
  refine ⟨fun h => h.eq_integral hΩ hω hS, fun h v => ?_⟩
  set G : ℝ → ℂ := fun t => S (helix Ω t v) * helicalPhase Ω kx kz ω v t with hG
  have hGc : Continuous G := (hS v).mul (continuous_helicalPhase v)
  have hGi (s : ℝ) : IntegrableOn G (Iic s) := integrableOn_mul_helicalPhase hΩ hω (hS v) s
  have hne (s : ℝ) : helicalPhase Ω kx kz ω v s ≠ 0 := exp_ne_zero _
  have hf (s : ℝ) : f₁ (helix Ω s v) =
      (f₁ v + ∫ t in (0 : ℝ)..s, G t) * (helicalPhase Ω kx kz ω v s)⁻¹ := by
    have h1 : f₁ (helix Ω s v) * helicalPhase Ω kx kz ω v s = ∫ t in Iic s, G t := by
      have h2 := (measurePreserving_add_left volume s).setIntegral_preimage_emb
        (measurableEmbedding_addLeft s) G (Iic s)
      have h3 : (fun t => s + t) ⁻¹' Iic s = Iic 0 := by
        ext t
        simp
      rw [h3] at h2
      rw [← h2, h, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hG, helix_helix, helicalPhase_add]
      ring
    have h2 := intervalIntegral.integral_Iic_sub_Iic (hGi 0) (hGi s)
    have h3 : f₁ v = ∫ t in Iic (0 : ℝ), G t := h v
    rw [h3, ← h2, add_sub_cancel, ← h1, mul_inv_cancel_right₀ (hne s)]
  have hd := ((intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 0)
    (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_add (f₁ v)).fun_mul
      ((hasDerivAt_helicalPhase (kx := kx) (kz := kz) (ω := ω) hΩ v 0).fun_inv (hne 0))
  simp only [hf]
  refine hd.congr_deriv ?_
  simp only [hG, helix_zero, helicalPhase_zero, intervalIntegral.integral_same]
  ring

/-!

## C. The expansion in harmonics

-/

/-- The integral of an exponential function over earlier times. -/
lemma integral_cexp_mul_Iic (hω : 0 < ω.im) (a : ℝ) :
    ∫ t in Iic (0 : ℝ), exp (I * (a - ω) * t) = I / (ω - a) := by
  have hre : 0 < (I * (a - ω)).re := by simpa using hω
  have hne : (ω - a : ℂ) ≠ 0 := fun h => hω.ne' (by simpa using congrArg im h)
  have hne' : (a - ω : ℂ) ≠ 0 := fun h => hne (by linear_combination -h)
  rw [integral_exp_mul_complex_Iic hre]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_eq_div_iff (mul_ne_zero I_ne_zero hne') hne]
  linear_combination (ω - a) * I_sq

/-- The absolute value of an exponential function of time with the frequency `ω - a`. -/
private lemma norm_cexp_mul (a t : ℝ) : ‖exp (I * (a - ω) * t)‖ = Real.exp (ω.im * t) := by
  rw [norm_exp]
  congr 1
  simp

/-- The integral over velocity and earlier times in the response to a growing wave converges
absolutely. -/
private lemma integrable_helical_harmonics (hω : 0 < ω.im) {F : ℝ × ℝ → ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    {G : ℝ → ℂ} (hFc : Continuous (Function.uncurry F)) (hD : Integrable D)
    (hF : ∀ v t, ‖F v t‖ ≤ D v) (hG : Integrable G) (hGc : Continuous G) :
    Integrable (Function.uncurry fun (v : (ℝ × ℝ) × ℝ) (t : ℝ) =>
      F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t))
      (volume.prod (volume.restrict (Iic 0))) := by
  have h1 : Integrable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => D p.1.1 * ‖G p.1.2‖ * Real.exp (ω.im * p.2))
      (volume.prod (volume.restrict (Iic 0))) :=
    (hD.mul_prod hG.norm).mul_prod (integrableOn_exp_mul_Iic hω 0)
  refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
  · have h2 : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ => F p.1.1 p.2 :=
      hFc.comp (by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1, p.2))
    exact ((h2.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · rw [Function.uncurry, norm_mul, norm_mul, norm_cexp_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hF _ _) (norm_nonneg _)) (Real.exp_pos _).le

/-- A shift of the frequency by a harmonic of the gyrofrequency is a phase factor in the integral
over the velocity along the magnetic field. -/
private lemma integral_mul_cexp_harmonic (G : ℝ → ℂ) (j : ℤ) (t : ℝ) :
    ∫ u, G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t) =
      exp (j * (Ω * t : ℝ) * I) * ∫ u, G u * exp (I * ((kz * u : ℝ) - ω) * t) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The integral of a series of harmonics over earlier times, term by term. The time integral of
each harmonic gives a resonant denominator. -/
private lemma integral_tsum_harmonics (hω : 0 < ω.im) {G : ℝ → ℂ} {c : ℤ → ℂ} (hG : Integrable G)
    (hGc : Continuous G) (hc : Summable (‖c ·‖)) :
    ∫ t in Iic (0 : ℝ), ∑' j : ℤ, c j * ∫ u, G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t) =
      ∑' j : ℤ, c j * ∫ u, G u * (I / (ω - (j * Ω + kz * u : ℝ))) := by
  have hintG (j : ℤ) : Integrable (Function.uncurry fun (u t : ℝ) =>
      G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t)) (volume.prod (volume.restrict (Iic 0))) := by
    refine (hG.norm.mul_prod (integrableOn_exp_mul_Iic hω 0)).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry fun (u t : ℝ) =>
        G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t))).aestronglyMeasurable
    · rw [Function.uncurry, norm_mul, norm_cexp_mul]
  have hterm (j : ℤ) : Integrable (fun t : ℝ =>
      c j * ∫ u, G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t)) (volume.restrict (Iic 0)) :=
    (hintG j).integral_prod_right.const_mul _
  have hn (j : ℤ) : ∫ t in Iic (0 : ℝ),
      ‖c j * ∫ u, G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t)‖ =
      ‖c j‖ * ∫ t in Iic (0 : ℝ), ‖∫ u, G u * exp (I * ((kz * u : ℝ) - ω) * t)‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [integral_mul_cexp_harmonic, norm_mul, norm_mul]
    have h1 : ‖exp (j * (Ω * t : ℝ) * I)‖ = 1 := by
      have h2 : (j * (Ω * t : ℝ) * I : ℂ) = ((j * (Ω * t) : ℝ) : ℂ) * I := by push_cast; ring
      rw [h2, norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hs := hasSum_integral_of_summable_integral_norm hterm (by
    simp only [hn]
    exact hc.mul_right _)
  rw [← hs.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [integral_const_mul, ← integral_integral_swap (hintG j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_const_mul, integral_cexp_mul_Iic hω]

/-- The expansion of an integral over velocity and earlier times in harmonics of the
gyrofrequency. The function `F` of the velocity across the magnetic field and of time has an
integral over velocity with the Fourier coefficients `c j`. The function `G` depends on the velocity
along the field. -/
lemma integral_helical_harmonics (hω : 0 < ω.im) {F : ℝ × ℝ → ℝ → ℂ} {D : ℝ × ℝ → ℝ} {G : ℝ → ℂ}
    {c : ℤ → ℂ} (hFc : Continuous (Function.uncurry F)) (hD : Integrable D)
    (hF : ∀ v t, ‖F v t‖ ≤ D v) (hG : Integrable G) (hGc : Continuous G) (hc : Summable (‖c ·‖))
    (hsum : ∀ t, HasSum (fun j : ℤ => c j * exp (j * (Ω * t : ℝ) * I)) (∫ v, F v t)) :
    Integrable (fun v : (ℝ × ℝ) × ℝ =>
        ∫ t in Iic (0 : ℝ), F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t)) ∧
      ∫ v : (ℝ × ℝ) × ℝ, ∫ t in Iic (0 : ℝ), F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t) =
        ∑' j : ℤ, c j * ∫ u, G u * (I / (ω - (j * Ω + kz * u : ℝ))) := by
  have hint := integrable_helical_harmonics (kz := kz) hω hFc hD hF hG hGc
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  -- The integral over the velocity along the magnetic field.
  have hinner (t : ℝ) : ∫ v : (ℝ × ℝ) × ℝ, F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t) =
      ∑' j : ℤ, c j * ∫ u, G u * exp (I * ((j * Ω + kz * u : ℝ) - ω) * t) := by
    have h1 := integral_prod_mul (μ := volume) (ν := volume) (fun v : ℝ × ℝ => F v t)
      (fun u : ℝ => G u * exp (I * ((kz * u : ℝ) - ω) * t))
    simp only [← mul_assoc] at h1
    refine h1.trans ?_
    rw [← (hsum t).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [integral_mul_cexp_harmonic]
    simp only [mul_assoc]
  simp only [hinner]
  exact integral_tsum_harmonics hω hG hGc hc

/-!

## D. The motion along the magnetic field

-/

/-- The Maxwellian distribution of the velocity component along the magnetic field, with integral
one, mass `m` and temperature `T` in units of energy. -/
noncomputable def maxwellianLine (m T u : ℝ) : ℝ :=
  √(m / (2 * Real.pi * T)) * Real.exp (-(m / (2 * T)) * u ^ 2)

/-- The integral `∫ g(u) (ω + (A - 1) k_z u) / (ω - ν - k_z u) du` over the velocity along the
magnetic field, with the Maxwellian distribution `g` and the ratio `A` of the temperatures across
and along the field. The frequency `ν` is a multiple of the gyrofrequency. -/
noncomputable def parallelResonance (m T A kz : ℝ) (ω : ℂ) (ν : ℝ) : ℂ :=
  ∫ u, (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) / (ω - ν - kz * u))

variable {m T A : ℝ}

/-- The Maxwellian distribution of one velocity component is not negative. -/
lemma maxwellianLine_nonneg (m T u : ℝ) : 0 ≤ maxwellianLine m T u := by
  rw [maxwellianLine]
  positivity

/-- The Maxwellian distribution of one velocity component is continuous. -/
lemma continuous_maxwellianLine (m T : ℝ) : Continuous (maxwellianLine m T) := by
  unfold maxwellianLine
  fun_prop

/-- The product of the Maxwellian distribution of one velocity component and a continuous function
of polynomial growth is integrable. -/
lemma integrable_maxwellianLine_mul (hm : 0 < m) (hT : 0 < T) {g : ℝ → ℂ} (hg : Continuous g)
    {C : ℝ} {N : ℕ} (hC : ∀ u, ‖g u‖ ≤ C * (1 + |u|) ^ N) :
    Integrable fun u => (maxwellianLine m T u : ℂ) * g u := by
  have h := (integrable_mul_exp_neg_mul_sq_of_le (β := m / (2 * T)) (by positivity) hg
    hC).const_mul (√(m / (2 * Real.pi * T)) : ℂ)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [maxwellianLine, real_smul]
  push_cast
  ring

/-- The linear factor in the source is integrable with the Maxwellian distribution of the velocity
along the magnetic field. -/
lemma integrable_maxwellianLine_mul_linear (hm : 0 < m) (hT : 0 < T) (ω : ℂ) (a : ℝ) :
    Integrable fun u : ℝ => (maxwellianLine m T u : ℂ) * (ω + (a * u : ℝ)) := by
  refine integrable_maxwellianLine_mul hm hT (by fun_prop) (C := ‖ω‖ + |a|) (N := 1) fun u => ?_
  rw [pow_one]
  have h1 : ‖((a * u : ℝ) : ℂ)‖ = |a| * |u| := by rw [norm_real, Real.norm_eq_abs, abs_mul]
  have h2 := norm_add_le ω ((a * u : ℝ) : ℂ)
  nlinarith [norm_nonneg ω, abs_nonneg a, abs_nonneg u, mul_nonneg (norm_nonneg ω) (abs_nonneg u)]

/-- The resonant integral over the velocity along the magnetic field for the harmonic with the
frequency `ν`, as it appears in the expansion of a response in harmonics. -/
lemma integral_maxwellianLine_mul_resonance (m T A kz : ℝ) (ω : ℂ) (ν : ℝ) :
    ∫ u, (maxwellianLine m T u : ℂ) * (ω + ((A - 1) * kz * u : ℝ)) *
      (I / (ω - (ν + kz * u : ℝ))) = I * parallelResonance m T A kz ω ν := by
  rw [parallelResonance, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [show (ω - (ν + kz * u : ℝ) : ℂ) = ω - ν - kz * u by push_cast; ring]
  push_cast
  ring

/-- The integrand of the resonant integral in units of a thermal speed `a` with `a² = 2 T / m`, with
the resonance at the complex velocity `ζ = (ω - ν) / (k_z a)`. -/
private lemma maxwellianLine_mul_resonance_scaled {a ν : ℝ} {ζ : ℂ} (hm : 0 < m) (hT : 0 < T)
    (ha : a ≠ 0) (hkz : kz ≠ 0) (ha2 : a ^ 2 = 2 * T / m) (hζ : ζ = (ω - ν) / (kz * a))
    (A : ℝ) {t : ℝ} (hne : (t - ζ : ℂ) ≠ 0) :
    (maxwellianLine m T (t * a) : ℂ) *
      ((ω + (A - 1) * kz * (t * a : ℝ)) / (ω - ν - kz * (t * a : ℝ))) =
        -(√(m / (2 * Real.pi * T)) : ℂ) * (ω / (kz * a) * (exp (-(t : ℂ) ^ 2) / (t - ζ)) +
          (A - 1) * (t * exp (-(t : ℂ) ^ 2) / (t - ζ))) := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have hkC : (kz : ℂ) ≠ 0 := ofReal_ne_zero.mpr hkz
  have he : -(m / (2 * T)) * (t * a) ^ 2 = -t ^ 2 := by
    rw [mul_pow, ha2]
    field_simp
  have hden : (ω - ν - kz * (t * a : ℝ) : ℂ) = -(kz * a) * (t - ζ) := by
    rw [hζ]
    push_cast
    field_simp
    ring
  rw [maxwellianLine, he, hden]
  push_cast
  field_simp

/-- The integral over the velocity along the magnetic field in terms of the plasma dispersion
function, with the thermal speed `a = √(2 T / m)`. -/
lemma parallelResonance_eq (hm : 0 < m) (hT : 0 < T) (hkz : 0 < kz) (hω : 0 < ω.im) (A ν : ℝ) :
    parallelResonance m T A kz ω ν = -(ω / (kz * √(2 * T / m)) *
      plasmaDispersion ((ω - ν) / (kz * √(2 * T / m))) +
        (A - 1) * (1 + (ω - ν) / (kz * √(2 * T / m)) *
          plasmaDispersion ((ω - ν) / (kz * √(2 * T / m))))) := by
  set a := √(2 * T / m) with ha'
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * T / m := Real.sq_sqrt (by positivity)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hka : 0 < kz * a := mul_pos hkz ha
  set ζ : ℂ := (ω - ν) / (kz * a) with hζ
  have hζi : 0 < ζ.im := by
    have h1 : ζ = (ω - ν) / ((kz * a : ℝ) : ℂ) := by rw [hζ]; push_cast; rfl
    rw [h1, div_ofReal_im]
    simpa using div_pos hω hka
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hπ2 : ((√Real.pi : ℝ) : ℂ)⁻¹ * (√Real.pi : ℝ) = 1 := inv_mul_cancel₀ hπ
  have hN : √(m / (2 * Real.pi * T)) * a = (√Real.pi)⁻¹ := by
    rw [ha', ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
  -- The integral in units of the thermal speed.
  have h1 := Measure.integral_comp_mul_right
    (fun u : ℝ => (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) / (ω - ν - kz * u))) a
  have hne (t : ℝ) : (t - ζ : ℂ) ≠ 0 := fun h => hζi.ne' (by simpa using (congrArg im h).symm)
  have hI0 := integrable_gaussian_div_sub hζi
  have hI1 : Integrable fun t : ℝ => (t : ℂ) * exp (-(t : ℂ) ^ 2) / (t - ζ) := by
    simpa only [pow_one] using integrable_pow_mul_gaussian_div_sub hζi.ne' 1
  simp only [maxwellianLine_mul_resonance_scaled hm hT ha.ne' hkz.ne' ha2 hζ A (hne _)] at h1
  rw [integral_const_mul, integral_add (hI0.const_mul _) (hI1.const_mul _), integral_const_mul,
    integral_const_mul, integral_mul_gaussian_div_sub hζi, abs_inv, abs_of_pos ha] at h1
  rw [plasmaDispersion_eq_integral hζi]
  generalize (∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - ζ)) = J at h1 ⊢
  have hN' : (√(m / (2 * Real.pi * T)) : ℂ) * a = ((√Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_mul, hN, ofReal_inv]
  have h2 : parallelResonance m T A kz ω ν = a * ((a⁻¹ : ℝ) • parallelResonance m T A kz ω ν) := by
    rw [real_smul, ofReal_inv, mul_inv_cancel_left₀ haC]
  rw [h2]
  refine (congrArg ((a : ℂ) * ·) h1.symm).trans ?_
  linear_combination -(ω / (kz * a) * J + (A - 1) * ((√Real.pi : ℝ) + ζ * J)) * hN' -
    (A - 1) * hπ2

/-!

## E. The response of a bi-Maxwellian to an electrostatic wave

-/

/-- The bi-Maxwellian distribution with density `n`, mass `m` and the temperatures `Tperp` across
and `Tpar` along the magnetic field, in units of energy. -/
noncomputable def magnetizedMaxwellian (n m Tperp Tpar : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ :=
  maxwellianPlane n m Tperp v.1 * maxwellianLine m Tpar v.2

open VelocityDistribution in
/-- The Maxwellian distribution of the velocity along the field is the normal probability density
with mean zero and variance `k_B T / m`. -/
lemma maxwellianLine_eq_gaussianPDFReal {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    (T : Temperature) (u : ℝ) : maxwellianLine m (kB * T) u =
      ProbabilityTheory.gaussianPDFReal 0 (velocityVariance m kB T) u := by
  rw [maxwellianLine, ProbabilityTheory.gaussianPDFReal_def, coe_velocityVariance hm,
    ← Real.sqrt_inv]
  simp only [sub_zero]
  congr 2 <;> field_simp

open VelocityDistribution in
/-- The Maxwellian distribution of the velocities across the field is the density times the product
of two normal probability densities with mean zero and variance `k_B T / m`. -/
lemma maxwellianPlane_eq_gaussianPDFReal {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    (n : ℝ) (T : Temperature) (v : ℝ × ℝ) : maxwellianPlane n m (kB * T) v =
      n * (ProbabilityTheory.gaussianPDFReal 0 (velocityVariance m kB T) v.1 *
        ProbabilityTheory.gaussianPDFReal 0 (velocityVariance m kB T) v.2) := by
  have hkT : 0 ≤ (kB : ℝ) * T := mul_nonneg kB.val_nonneg T.val.2
  have h1 : 0 ≤ m / (2 * Real.pi * (kB * T)) := by positivity
  have h2 := Real.mul_self_sqrt h1
  rw [← maxwellianLine_eq_gaussianPDFReal hm, ← maxwellianLine_eq_gaussianPDFReal hm,
    maxwellianPlane, maxwellianLine, maxwellianLine, mul_add, Real.exp_add]
  linear_combination -(n * Real.exp (-(m / (2 * (kB * T))) * v.1 ^ 2) *
    Real.exp (-(m / (2 * (kB * T))) * v.2 ^ 2)) * h2

open VelocityDistribution in
/-- The bi-Maxwellian of a plasma at rest is this distribution at the velocity components
`((v_x, v_y), v_z)`. -/
lemma biMaxwellian_eq_magnetizedMaxwellian {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    (Tperp Tpar : Temperature) (n : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    biMaxwellian m kB Tperp Tpar n 0 v =
      magnetizedMaxwellian n m (kB * Tperp) (kB * Tpar) ((v 0, v 1), v 2) := by
  simp only [magnetizedMaxwellian, maxwellianPlane_eq_gaussianPDFReal hm,
    maxwellianLine_eq_gaussianPDFReal hm, biMaxwellian, gaussianDistribution,
    Fin.prod_univ_three, PiLp.zero_apply, Matrix.cons_val]
  ring

/-- The source `(q / m) i φ₁ (k_x ∂f₀/∂v_x + k_z ∂f₀/∂v_z)` of the linearized kinetic equation for
particles of charge `q` and mass `m` in the electrostatic potential
`φ₁ exp (i (k_x x + k_z z - ω t))`. -/
noncomputable def electrostaticSource (q m : ℝ) (f₀ : (ℝ × ℝ) × ℝ → ℝ) (kx kz : ℝ) (φ₁ : ℂ)
    (v : (ℝ × ℝ) × ℝ) : ℂ :=
  q / m * (I * φ₁) * (kx * (deriv (fun u => f₀ ((u, v.1.2), v.2)) v.1.1 : ℝ) +
    kz * (deriv (fun u => f₀ (v.1, u)) v.2 : ℝ))

variable {q n Tperp Tpar : ℝ} {φ₁ : ℂ}

/-- The derivative of the Maxwellian distribution across the magnetic field in its first
argument. -/
lemma deriv_maxwellianPlane_fst (hT : T ≠ 0) (v : ℝ × ℝ) :
    deriv (fun u => maxwellianPlane n m T (u, v.2)) v.1 =
      -(m / T) * v.1 * maxwellianPlane n m T v := by
  have h1 : HasDerivAt (fun u : ℝ => -(m / (2 * T)) * (u ^ 2 + v.2 ^ 2))
      (-(m / (2 * T)) * (2 * v.1)) v.1 := by
    simpa using ((hasDerivAt_pow 2 v.1).add_const (v.2 ^ 2)).const_mul (-(m / (2 * T)))
  refine (h1.exp.const_mul (n * (m / (2 * Real.pi * T)))).deriv.trans ?_
  simp only [maxwellianPlane]
  field_simp

/-- The derivative of the Maxwellian distribution across the magnetic field in its second
argument. -/
lemma deriv_maxwellianPlane_snd (hT : T ≠ 0) (v : ℝ × ℝ) :
    deriv (fun u => maxwellianPlane n m T (v.1, u)) v.2 =
      -(m / T) * v.2 * maxwellianPlane n m T v := by
  have h1 : HasDerivAt (fun u : ℝ => -(m / (2 * T)) * (v.1 ^ 2 + u ^ 2))
      (-(m / (2 * T)) * (2 * v.2)) v.2 := by
    simpa using ((hasDerivAt_pow 2 v.2).const_add (v.1 ^ 2)).const_mul (-(m / (2 * T)))
  refine (h1.exp.const_mul (n * (m / (2 * Real.pi * T)))).deriv.trans ?_
  simp only [maxwellianPlane]
  field_simp

/-- The derivative of the Maxwellian distribution of the velocity along the magnetic field. -/
lemma deriv_maxwellianLine (hT : T ≠ 0) (u : ℝ) :
    deriv (maxwellianLine m T) u = -(m / T) * u * maxwellianLine m T u := by
  have h1 : HasDerivAt (fun u : ℝ => -(m / (2 * T)) * u ^ 2) (-(m / (2 * T)) * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (-(m / (2 * T)))
  refine (h1.exp.const_mul (√(m / (2 * Real.pi * T)))).deriv.trans ?_
  simp only [maxwellianLine]
  field_simp

/-- The Maxwellian distribution across the magnetic field does not change along a helix. -/
lemma maxwellianPlane_gyrate_eq (t : ℝ) (v : ℝ × ℝ) :
    maxwellianPlane n m T (gyrate Ω t v) = maxwellianPlane n m T v := by
  rw [maxwellianPlane, gyrate_sq_add_sq, maxwellianPlane]

/-- The Maxwellian distribution across the magnetic field as a product of Gaussian functions. -/
lemma maxwellianPlane_eq_mul (n m T : ℝ) (v : ℝ × ℝ) : maxwellianPlane n m T v =
    n * (m / (2 * Real.pi * T)) * (Real.exp (-(m / (2 * T)) * v.1 ^ 2) *
      Real.exp (-(m / (2 * T)) * v.2 ^ 2)) := by
  rw [maxwellianPlane, ← Real.exp_add, mul_add]

/-- The phase factor of the displacement on a gyration as a product of exponential functions of the
two velocity components. -/
lemma cexp_gyrationDisplacement (hΩ : Ω ≠ 0) (k t : ℝ) (v : ℝ × ℝ) :
    exp (I * (k * gyrationDisplacement Ω t v)) =
      exp (I * (k * Real.sin (Ω * t) / Ω : ℝ) * v.1) *
        exp (I * (k * (1 - Real.cos (Ω * t)) / Ω : ℝ) * v.2) := by
  have hΩ' : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩ
  rw [← Complex.exp_add, gyrationDisplacement]
  congr 1
  push_cast
  field_simp

/-- The product of the two one-dimensional Fourier integrals of a Maxwellian on a gyration, with
`b = k² T / (m Ω²)`. -/
lemma gaussian_mul_gaussian_gyration (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    √(Real.pi / (m / (2 * T))) * Real.exp (-(k * Real.sin (Ω * t) / Ω) ^ 2 / (4 * (m / (2 * T)))) *
      (√(Real.pi / (m / (2 * T))) *
        Real.exp (-(k * (1 - Real.cos (Ω * t)) / Ω) ^ 2 / (4 * (m / (2 * T))))) =
      2 * Real.pi * T / m * Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 1
  · field_simp
  · congr 1
    field_simp
    linear_combination (-2 * k ^ 2) * Real.sin_sq_add_cos_sq (Ω * t)

/-- The integral over the velocities across the magnetic field of a Maxwellian distribution and the
phase factor of a wave, with `b = k² T / (m Ω²)`. -/
lemma integral_maxwellianPlane_mul_phase (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    ∫ v : ℝ × ℝ, (maxwellianPlane n m T v : ℂ) * exp (I * (k * gyrationDisplacement Ω t v)) =
      n * (Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℂ) := by
  have hβ : 0 < m / (2 * T) := by positivity
  have he (v : ℝ × ℝ) : (maxwellianPlane n m T v : ℂ) * exp (I * (k * gyrationDisplacement Ω t v)) =
      (n * (m / (2 * Real.pi * T)) : ℂ) *
        ((exp (I * (k * Real.sin (Ω * t) / Ω : ℝ) * v.1) *
          (Real.exp (-(m / (2 * T)) * v.1 ^ 2) : ℂ)) *
        (exp (I * (k * (1 - Real.cos (Ω * t)) / Ω : ℝ) * v.2) *
          (Real.exp (-(m / (2 * T)) * v.2 ^ 2) : ℂ))) := by
    rw [maxwellianPlane_eq_mul, cexp_gyrationDisplacement hΩ]
    push_cast
    ring
  simp only [he]
  have hp := integral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ => exp (I * (k * Real.sin (Ω * t) / Ω : ℝ) * x) *
      (Real.exp (-(m / (2 * T)) * x ^ 2) : ℂ))
    (fun x : ℝ => exp (I * (k * (1 - Real.cos (Ω * t)) / Ω : ℝ) * x) *
      (Real.exp (-(m / (2 * T)) * x ^ 2) : ℂ))
  rw [integral_const_mul]
  refine (congrArg _ hp).trans ?_
  rw [integral_cexp_mul_gaussian hβ, integral_cexp_mul_gaussian hβ, ← ofReal_mul,
    gaussian_mul_gaussian_gyration hm hT hΩ]
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The Maxwellian distribution across the magnetic field is integrable. -/
lemma integrable_maxwellianPlane (hm : 0 < m) (hT : 0 < T) (n : ℝ) :
    Integrable (maxwellianPlane n m T) := by
  have h := integrable_exp_neg_mul_sq (b := m / (2 * T)) (by positivity)
  refine ((h.mul_prod h).const_mul (n * (m / (2 * Real.pi * T)))).congr
    (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [maxwellianPlane_eq_mul]

/-- The Maxwellian distribution across the magnetic field is continuous. -/
lemma continuous_maxwellianPlane (n m T : ℝ) : Continuous (maxwellianPlane n m T) := by
  unfold maxwellianPlane
  fun_prop

/-- The total number of particles in the distribution across the magnetic field. -/
lemma integral_maxwellianPlane (hm : 0 < m) (hT : 0 < T) (n : ℝ) :
    ∫ v, maxwellianPlane n m T v = n := by
  have h := integral_maxwellianPlane_mul_phase (n := n) (Ω := 1) hm hT one_ne_zero 0 0
  simp only [ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, Real.cos_zero, sub_self,
    neg_zero, Real.exp_zero, ofReal_one, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The integral of the Maxwellian distribution of one velocity component is one. -/
lemma integral_maxwellianLine (hm : 0 < m) (hT : 0 < T) : ∫ u, maxwellianLine m T u = 1 := by
  simp only [maxwellianLine]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
  congr 1
  field_simp

/-- The Maxwellian distribution of one velocity component is integrable. -/
lemma integrable_maxwellianLine (hm : 0 < m) (hT : 0 < T) : Integrable (maxwellianLine m T) :=
  (integrable_exp_neg_mul_sq (b := m / (2 * T)) (by positivity)).const_mul _

/-- The bi-Maxwellian distribution is continuous. -/
lemma continuous_magnetizedMaxwellian (n m Tperp Tpar : ℝ) :
    Continuous (magnetizedMaxwellian n m Tperp Tpar) :=
  ((continuous_maxwellianPlane n m Tperp).comp continuous_fst).mul
    ((continuous_maxwellianLine m Tpar).comp continuous_snd)

/-- The bi-Maxwellian distribution is integrable. -/
lemma integrable_magnetizedMaxwellian (hm : 0 < m) (hperp : 0 < Tperp) (hpar : 0 < Tpar) (n : ℝ) :
    Integrable (magnetizedMaxwellian n m Tperp Tpar) :=
  (integrable_maxwellianPlane hm hperp n).mul_prod (integrable_maxwellianLine hm hpar)

/-- The integral of the bi-Maxwellian distribution is the density. -/
lemma integral_magnetizedMaxwellian (hm : 0 < m) (hperp : 0 < Tperp) (hpar : 0 < Tpar) (n : ℝ) :
    ∫ v, magnetizedMaxwellian n m Tperp Tpar v = n := by
  have h := integral_prod_mul (μ := volume) (ν := volume) (maxwellianPlane n m Tperp)
    (maxwellianLine m Tpar)
  rwa [integral_maxwellianPlane hm hperp, integral_maxwellianLine hm hpar, mul_one] at h

/-- The source of an electrostatic wave in a bi-Maxwellian distribution. -/
lemma electrostaticSource_magnetizedMaxwellian (hm : m ≠ 0) (hperp : Tperp ≠ 0) (hpar : Tpar ≠ 0)
    (v : (ℝ × ℝ) × ℝ) : electrostaticSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz φ₁ v =
      -(q * φ₁ / Tperp) * magnetizedMaxwellian n m Tperp Tpar v *
        (I * (kx * v.1.1 + (Tperp / Tpar : ℝ) * kz * v.2)) := by
  have h1 : deriv (fun u => magnetizedMaxwellian n m Tperp Tpar ((u, v.1.2), v.2)) v.1.1 =
      -(m / Tperp) * v.1.1 * magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian]
    rw [deriv_mul_const_field, deriv_maxwellianPlane_fst hperp]
    ring
  have h2 : deriv (fun u => magnetizedMaxwellian n m Tperp Tpar (v.1, u)) v.2 =
      -(m / Tpar) * v.2 * magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian]
    rw [deriv_const_mul_field, deriv_maxwellianLine hpar]
    ring
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have h3 : (Tperp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hperp
  have h4 : (Tpar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpar
  rw [electrostaticSource, h1, h2]
  push_cast
  field_simp
  ring

/-- The response of a bi-Maxwellian distribution to a growing electrostatic wave. The first term is
the response of particles that follow the potential across the magnetic field. The second term is an
integral along the helix. -/
lemma IsHelicalResponse.eq_electrostatic (hΩ : Ω ≠ 0) (hm : m ≠ 0) (hperp : Tperp ≠ 0)
    (hpar : Tpar ≠ 0) (hω : 0 < ω.im) (h : IsHelicalResponse Ω kx kz ω
      (electrostaticSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz φ₁) f₁)
    (v : (ℝ × ℝ) × ℝ) :
    f₁ v = -(q * φ₁ / Tperp) * magnetizedMaxwellian n m Tperp Tpar v *
      (1 + I * (ω + ((Tperp / Tpar : ℝ) - 1) * kz * v.2) *
        ∫ t in Iic (0 : ℝ), helicalPhase Ω kx kz ω v t) := by
  set A : ℝ := Tperp / Tpar with hA
  have hMh (t : ℝ) : magnetizedMaxwellian n m Tperp Tpar (helix Ω t v) =
      magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian, helix, maxwellianPlane_gyrate_eq]
  have hcf := continuous_magnetizedMaxwellian n m Tperp Tpar
  have hsrc : Continuous
      (electrostaticSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz φ₁) := by
    simp only [funext (electrostaticSource_magnetizedMaxwellian (q := q) (n := n) (kx := kx)
      (kz := kz) (φ₁ := φ₁) hm hperp hpar)]
    fun_prop
  rw [h.eq_integral hΩ hω (fun v => hsrc.comp (continuous_helix v)) v]
  -- The derivative of the phase factor accounts for a part of the source.
  have hPi : IntegrableOn (helicalPhase Ω kx kz ω v) (Iic 0) := by
    simpa using integrableOn_mul_helicalPhase (kx := kx) (kz := kz) (v := v) hΩ hω
      (h := fun _ => 1) continuous_const 0
  have hVi : IntegrableOn (fun t => helicalPhase Ω kx kz ω v t *
      (I * (kx * (helix Ω t v).1.1 + kz * v.2 - ω))) (Iic 0) := by
    have h1 := integrableOn_mul_helicalPhase (kx := kx) (kz := kz) (v := v) hΩ hω
      (h := fun w => I * (kx * w.1.1 + kz * v.2 - ω))
      ((by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => I * (kx * w.1.1 + kz * v.2 - ω)).comp
        (continuous_helix v)) 0
    simpa only [mul_comm] using h1
  have hlim : Tendsto (helicalPhase Ω kx kz ω v) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun t => (norm_helicalPhase v t).le) ?_
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hω)
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto
    (hasDerivAt_helicalPhase (kx := kx) (kz := kz) (ω := ω) hΩ v 0).continuousAt.continuousWithinAt
    (fun t _ => hasDerivAt_helicalPhase hΩ v t) hVi hlim
  rw [helicalPhase_zero, sub_zero] at h1
  have he (t : ℝ) : electrostaticSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz φ₁
      (helix Ω t v) * helicalPhase Ω kx kz ω v t =
        -(q * φ₁ / Tperp) * magnetizedMaxwellian n m Tperp Tpar v * (helicalPhase Ω kx kz ω v t *
          (I * (kx * (helix Ω t v).1.1 + kz * v.2 - ω)) +
            I * (ω + (A - 1) * kz * v.2) * helicalPhase Ω kx kz ω v t) := by
    rw [electrostaticSource_magnetizedMaxwellian hm hperp hpar, hMh]
    simp only [helix, ← hA]
    ring
  simp only [he]
  rw [integral_const_mul, integral_add hVi (hPi.const_mul _), h1, integral_const_mul]

/-- The density of the response of a bi-Maxwellian distribution to a growing electrostatic wave, as
a sum over the harmonics of the gyrofrequency with the weights `exp (-b) I_|j|(b)` and
`b = k_x² T_⊥ / (m Ω²)`. -/
lemma integral_electrostaticResponse (hΩ : Ω ≠ 0) (hm : 0 < m) (hperp : 0 < Tperp)
    (hpar : 0 < Tpar) (hω : 0 < ω.im) (h : IsHelicalResponse Ω kx kz ω
      (electrostaticSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz φ₁) f₁) :
    ∫ v, f₁ v = -(q * φ₁ / Tperp) * n * (1 - ∑' j : ℤ,
      (besselWeight (kx ^ 2 * Tperp / (m * Ω ^ 2)) j : ℂ) *
        parallelResonance m Tpar (Tperp / Tpar) kz ω (j * Ω)) := by
  set A : ℝ := Tperp / Tpar with hA
  set b : ℝ := kx ^ 2 * Tperp / (m * Ω ^ 2) with hb
  let F (v : ℝ × ℝ) (t : ℝ) : ℂ :=
    (maxwellianPlane n m Tperp v : ℂ) * exp (I * (kx * gyrationDisplacement Ω t v))
  let G (u : ℝ) : ℂ := (maxwellianLine m Tpar u : ℂ) * (ω + ((A - 1) * kz * u : ℝ))
  have hGc : Continuous G :=
    (continuous_ofReal.comp (continuous_maxwellianLine m Tpar)).mul (by fun_prop)
  have hmain := integral_helical_harmonics (Ω := Ω) (kz := kz) (F := F) (G := G)
    (D := fun v => ‖maxwellianPlane n m Tperp v‖) (c := fun j => n * (besselWeight b j : ℂ)) hω
    (by
      have h1 := continuous_maxwellianPlane n m Tperp
      unfold F gyrationDisplacement Function.uncurry
      fun_prop)
    (integrable_maxwellianPlane hm hperp n).norm
    (fun v t => by
      simp only [F]
      rw [norm_mul, norm_cexp_gyrationDisplacement, mul_one, norm_real])
    (integrable_maxwellianLine_mul_linear hm hpar ω _) hGc
    (by
      simp only [norm_mul, norm_real]
      exact (summable_besselWeight b).norm.mul_left _)
    (fun t => by
      simp only [F, integral_maxwellianPlane_mul_phase hm hperp hΩ, mul_assoc]
      simpa only [mul_assoc] using (hasSum_besselWeight_mul_cexp b (Ω * t)).mul_left (n : ℂ))
  have he (v : (ℝ × ℝ) × ℝ) : f₁ v = -(q * φ₁ / Tperp) *
      ((magnetizedMaxwellian n m Tperp Tpar v : ℂ) +
      I * ∫ t in Iic (0 : ℝ), F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t)) := by
    rw [h.eq_electrostatic hΩ hm.ne' hperp.ne' hpar.ne' hω v, mul_assoc, mul_add, mul_one,
      ← mul_assoc _ (I * _), ← integral_const_mul, ← integral_const_mul]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F, G, magnetizedMaxwellian, helicalPhase_eq_mul, ← hA]
    push_cast
    ring
  have hf0 : Integrable fun v => (magnetizedMaxwellian n m Tperp Tpar v : ℂ) :=
    (integrable_magnetizedMaxwellian hm hperp hpar n).ofReal
  simp only [he]
  rw [integral_const_mul, integral_add hf0 (hmain.1.const_mul I), integral_const_mul, hmain.2,
    integral_complex_ofReal, integral_magnetizedMaxwellian hm hperp hpar]
  simp only [G, integral_maxwellianLine_mul_resonance, mul_assoc (n : ℂ), mul_left_comm _ I]
  rw [tsum_mul_left, tsum_mul_left]
  linear_combination (-(q * φ₁ / Tperp) * n * ∑' j : ℤ, (besselWeight b j : ℂ) *
    parallelResonance m Tpar A kz ω (j * Ω)) * I_sq

/-- The density of the response of a Maxwellian distribution to a growing electrostatic wave. With
the thermal speed `v_T = √(2 T / m)`, with `ζⱼ = (ω - j Ω) / (k_z v_T)` and with the plasma
dispersion function `Z` it is `-(q φ₁ n / T) (1 + ζ₀ ∑ⱼ exp (-b) I_|j|(b) Z(ζⱼ))`, where
`b = k_x² v_T² / (2 Ω²) = k_x² T / (m Ω²)`. -/
lemma integral_electrostaticResponse_maxwellian (hΩ : Ω ≠ 0) (hm : 0 < m) (hT : 0 < T)
    (hkz : 0 < kz) (hω : 0 < ω.im) (h : IsHelicalResponse Ω kx kz ω
      (electrostaticSource q m (magnetizedMaxwellian n m T T) kx kz φ₁) f₁) :
    ∫ v, f₁ v = -(q * φ₁ / T) * n * (1 + ω / (kz * √(2 * T / m)) * ∑' j : ℤ,
      (besselWeight (kx ^ 2 * T / (m * Ω ^ 2)) j : ℂ) *
        plasmaDispersion ((ω - j * Ω) / (kz * √(2 * T / m)))) := by
  rw [integral_electrostaticResponse hΩ hm hT hT hω h, ← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
  congr 3
  funext j
  rw [parallelResonance_eq hm hT hkz hω, div_self hT.ne']
  push_cast
  ring

end Plasma
