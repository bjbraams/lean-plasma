/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
public import Alpha.Mathematics.SpecialFunctions.BesselWeight
public import Alpha.Plasma.Species.PlasmaFrequency
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# Electrostatic waves across a magnetic field in a Maxwellian plasma

The dielectric function of a hot magnetized plasma across the field.

## i. Overview

An electrostatic wave with the potential `φ₁ exp (i (k x - ω t))` propagates along the `x` axis,
across a uniform magnetic field along the `z` axis. The particles gyrate with the signed
gyrofrequency `Ω`. The linearized Vlasov equation is solved by integration along the unperturbed
orbits. For a Maxwellian distribution the integral over the velocities gives the factor
`exp (-b (1 - cos (Ω t)))` with `b = k² T / (m Ω²)`, where `T` is the temperature in units of
energy. Its Fourier series has the coefficients `exp (-b) I_|j|(b)`, with the modified Bessel
functions, and the dielectric function is

`1 + (1 - ∑ⱼ exp (-b) I_|j|(b) ω / (ω - j Ω)) / (k² λ_D²)`.

Its zeros are the Bernstein modes. The series converges absolutely if `ω` is not a multiple of `Ω`.
For `b → 0` the dielectric function tends to that of a cold plasma, `1 - ω_p² / (ω² - Ω²)`.

The velocity component along the magnetic field does not enter. Distribution functions are
integrated over it, and velocities `v` are pairs `(v_x, v_y)`.

## ii. Key results

- `Plasma.IsGyratingResponse` : The linearized Vlasov equation.
- `Plasma.IsGyratingResponse.eq_integral` : The solution as an integral along orbits.
- `Plasma.integral_gyratingResponse` : The density of the response as a sum over harmonics.
- `Plasma.poisson_gyratingResponse` : The dielectric function in Poisson's equation.
- `Plasma.bernsteinDielectric_eq_tsum` : The dielectric function with poles in `ω²`.
- `Plasma.tendsto_bernsteinDielectric_cold` : The limit of a cold plasma.

## iii. Table of contents

- A. Orbits
- B. The linearized Vlasov equation
- C. The density of the response
- D. The dielectric function
- E. The limit of a cold plasma

## iv. References

* I. B. Bernstein, Waves in a plasma in a magnetic field, Physical Review 109, 10 (1958).
  [ref: bernstein_1958]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Electromagnetism Filter MeasureTheory Set Topology

/-!

## A. Orbits

-/

/-- The velocity at time `t` of a particle with velocity `v` at time zero that gyrates with the
signed gyrofrequency `Ω`. -/
noncomputable def gyrate (Ω t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos (Ω * t) + v.2 * Real.sin (Ω * t),
    v.2 * Real.cos (Ω * t) - v.1 * Real.sin (Ω * t))

/-- The displacement along the `x` axis up to time `t` of a particle with velocity `v` at time
zero. -/
noncomputable def gyrationDisplacement (Ω t : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 * Real.sin (Ω * t) + v.2 * (1 - Real.cos (Ω * t))) / Ω

variable {Ω : ℝ}

/-- The gyration over two successive times. -/
lemma gyrate_gyrate (t t' : ℝ) (v : ℝ × ℝ) : gyrate Ω t' (gyrate Ω t v) = gyrate Ω (t + t') v := by
  simp only [gyrate, mul_add, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  constructor <;> ring

/-- The gyration does not change the speed. -/
lemma gyrate_sq_add_sq (t : ℝ) (v : ℝ × ℝ) :
    (gyrate Ω t v).1 ^ 2 + (gyrate Ω t v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [gyrate]
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * Real.sin_sq_add_cos_sq (Ω * t)

/-- At time zero the velocity has its initial value. -/
@[simp]
lemma gyrate_zero (v : ℝ × ℝ) : gyrate Ω 0 v = v := by
  simp [gyrate]

/-- The velocity is the time derivative of the displacement. -/
lemma hasDerivAt_gyrationDisplacement (hΩ : Ω ≠ 0) (t : ℝ) (v : ℝ × ℝ) :
    HasDerivAt (fun t => gyrationDisplacement Ω t v) (gyrate Ω t v).1 t := by
  have hl : HasDerivAt (fun t => Ω * t) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  refine (((hl.sin.const_mul v.1).fun_add ((hl.cos.const_sub 1).const_mul v.2)).div_const
    Ω).congr_deriv ?_
  simp only [gyrate]
  field_simp

/-!

## B. The linearized Vlasov equation

-/

/-- The Maxwellian distribution of the velocity components across the magnetic field, with
density `n`, mass `m` and temperature `T` in units of energy. -/
noncomputable def maxwellianPlane (n m T : ℝ) (v : ℝ × ℝ) : ℝ :=
  n * (m / (2 * Real.pi * T)) * Real.exp (-(m / (2 * T)) * (v.1 ^ 2 + v.2 ^ 2))

/-- The amplitude `f₁` of the distribution function satisfies the linearized Vlasov equation for
particles of charge `q` and mass `m` in the potential `φ₁ exp (i (k x - ω t))`. The derivative along
the gyration is the term with the magnetic field, and the equation is
`-i ω f₁ + i k v_x f₁ + (q / m) (v ⨯ B) ⬝ ∂f₁/∂v = (q / m) i k φ₁ ∂f₀/∂v_x`. -/
def IsGyratingResponse (q m : ℝ) (f₀ : ℝ × ℝ → ℝ) (Ω k : ℝ) (ω φ₁ : ℂ) (f₁ : ℝ × ℝ → ℂ) : Prop :=
  ∀ v : ℝ × ℝ, HasDerivAt (fun t : ℝ => f₁ (gyrate Ω t v))
    (I * (ω - k * v.1) * f₁ v + q / m * (I * k * φ₁) * (deriv (fun u => f₀ (u, v.2)) v.1 : ℝ)) 0

variable {q m n T k : ℝ} {ω φ₁ : ℂ} {f₁ : ℝ × ℝ → ℂ}

/-- The derivative of the Maxwellian with respect to the first velocity component is `-(m / T) v₁`
times the Maxwellian. -/
private lemma deriv_maxwellianPlane (hT : T ≠ 0) (v : ℝ × ℝ) :
    deriv (fun u => maxwellianPlane n m T (u, v.2)) v.1 =
      -(m / T) * v.1 * maxwellianPlane n m T v := by
  have h1 : HasDerivAt (fun u : ℝ => -(m / (2 * T)) * (u ^ 2 + v.2 ^ 2))
      (-(m / (2 * T)) * (2 * v.1)) v.1 := by
    simpa using ((hasDerivAt_pow 2 v.1).add_const (v.2 ^ 2)).const_mul (-(m / (2 * T)))
  have h2 := (h1.exp.const_mul (n * (m / (2 * Real.pi * T)))).deriv
  refine h2.trans ?_
  simp only [maxwellianPlane]
  field_simp

/-- The Maxwellian does not change under the gyration. -/
private lemma maxwellianPlane_gyrate (t : ℝ) (v : ℝ × ℝ) :
    maxwellianPlane n m T (gyrate Ω t v) = maxwellianPlane n m T v := by
  rw [maxwellianPlane, gyrate_sq_add_sq, maxwellianPlane]

/-- The phase factor of the wave along an orbit. -/
private noncomputable def orbitPhase (Ω k : ℝ) (ω : ℂ) (v : ℝ × ℝ) (t : ℝ) : ℂ :=
  exp (I * (k * gyrationDisplacement Ω t v - ω * t))

/-- The derivative of the wave phase along the orbit of a gyrating particle. -/
private lemma hasDerivAt_orbitPhase (hΩ : Ω ≠ 0) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (orbitPhase Ω k ω v)
      (orbitPhase Ω k ω v t * (I * (k * (gyrate Ω t v).1 - ω))) t := by
  have h1 := ((hasDerivAt_gyrationDisplacement hΩ t v).ofReal_comp.const_mul (k : ℂ)).fun_sub
    ((hasDerivAt_id t).ofReal_comp.const_mul ω)
  refine (h1.const_mul I).cexp.congr_deriv ?_
  simp [orbitPhase]

/-- The absolute value of the wave phase along an orbit is `exp (Im ω t)`. -/
private lemma norm_orbitPhase (v : ℝ × ℝ) (t : ℝ) :
    ‖orbitPhase Ω k ω v t‖ = Real.exp (ω.im * t) := by
  rw [orbitPhase, norm_exp]
  congr 1
  simp

/-- The wave phase along an orbit is integrable over the past if the wave grows. -/
private lemma integrableOn_orbitPhase (hω : 0 < ω.im) (v : ℝ × ℝ) :
    IntegrableOn (orbitPhase Ω k ω v) (Iic 0) := by
  have hc : Continuous (orbitPhase Ω k ω v) := by
    unfold orbitPhase gyrationDisplacement
    fun_prop
  refine Integrable.mono' (g := fun t => Real.exp (ω.im * t)) ?_ hc.aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_orbitPhase v t).le)
  exact integrableOn_exp_mul_Iic hω 0

/-- The response of a Maxwellian distribution to a growing wave. The solution of the linearized
Vlasov equation is the sum of the response `-(q φ₁ / T) f₀` in thermal equilibrium and an integral
along the orbit of the particle over earlier times. -/
lemma IsGyratingResponse.eq_integral (hΩ : Ω ≠ 0) (hm : m ≠ 0) (hT : T ≠ 0) (hω : 0 < ω.im)
    (h : IsGyratingResponse q m (maxwellianPlane n m T) Ω k ω φ₁ f₁) (v : ℝ × ℝ) :
    f₁ v = -(q * φ₁ / T) * maxwellianPlane n m T v * (1 + I * ω * ∫ t in Iic (0 : ℝ),
      exp (I * (k * gyrationDisplacement Ω t v - ω * t))) := by
  set F : ℂ := (maxwellianPlane n m T v : ℂ) with hF
  -- The equation along the whole orbit.
  have horbit (t : ℝ) : HasDerivAt (fun t : ℝ => f₁ (gyrate Ω t v))
      (I * (ω - k * (gyrate Ω t v).1) * f₁ (gyrate Ω t v) -
        q * φ₁ / T * (I * k * (gyrate Ω t v).1) * F) t := by
    have h1 := h (gyrate Ω t v)
    rw [deriv_maxwellianPlane hT, maxwellianPlane_gyrate] at h1
    simp only [gyrate_gyrate] at h1
    have h2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h1)
    simp only [add_sub_cancel] at h2
    refine h2.congr_deriv ?_
    have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
    push_cast
    rw [← hF]
    field_simp
    ring
  have hd (t : ℝ) : HasDerivAt (fun t => (f₁ (gyrate Ω t v) + q * φ₁ / T * F) *
      orbitPhase Ω k ω v t) (-(I * ω * (q * φ₁ / T * F)) * orbitPhase Ω k ω v t) t := by
    refine (((horbit t).add_const _).fun_mul (hasDerivAt_orbitPhase hΩ v t)).congr_deriv ?_
    ring
  -- The distribution function is bounded along the closed orbit.
  have hbdd : ∃ C, ∀ t, ‖f₁ (gyrate Ω t v) + q * φ₁ / T * F‖ ≤ C := by
    have hcont : Continuous fun t => f₁ (gyrate Ω t v) + q * φ₁ / T * F :=
      (continuous_iff_continuousAt.mpr fun t => (horbit t).continuousAt).add continuous_const
    have hper : Function.Periodic (fun t => f₁ (gyrate Ω t v) + q * φ₁ / T * F)
        (2 * Real.pi / Ω) := fun t => by
      have he : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by field_simp
      simp only [gyrate, he, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hb := hper.isBounded_of_continuous (by positivity) hcont
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩
  obtain ⟨C, hC⟩ := hbdd
  have hlim : Tendsto (fun t => (f₁ (gyrate Ω t v) + q * φ₁ / T * F) * orbitPhase Ω k ω v t)
      atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => C * Real.exp (ω.im * t)) atBot (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hω)).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun t => ?_) h1
    rw [norm_mul, norm_orbitPhase]
    exact mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le
  have hint := (integrableOn_orbitPhase (Ω := Ω) (k := k) hω v).const_mul
    (-(I * ω * (q * φ₁ / T * F)))
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun t _ => hd t) hint hlim
  have h0 : orbitPhase Ω k ω v 0 = 1 := by simp [orbitPhase, gyrationDisplacement]
  rw [integral_const_mul, gyrate_zero, h0, mul_one, sub_zero] at h1
  change f₁ v = -(q * φ₁ / T) * F * (1 + I * ω * ∫ t in Iic (0 : ℝ), orbitPhase Ω k ω v t)
  linear_combination -h1

/-!

## C. The density of the response

-/

/-- A Gaussian function with a phase factor is integrable. -/
private lemma integrable_cexp_mul_cexp_neg_mul_sq {β : ℂ} (hβ : 0 < β.re) (r : ℝ) :
    Integrable fun x : ℝ => exp (I * r * x) * exp (-β * (x : ℂ) ^ 2) := by
  refine ((integrable_cexp_neg_mul_sq hβ).bdd_mul (c := 1)
    (by fun_prop : Continuous fun x : ℝ => exp (I * r * x)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_))
  have he : I * r * x = ((r * x : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [he, norm_exp_ofReal_mul_I]

/-- The product of the Fourier transforms of the Maxwellian at the two wavenumbers
`k sin (Ω t) / Ω` and `k (1 - cos (Ω t)) / Ω`, which belong to the displacement in the gyration. -/
private lemma exp_neg_sq_mul_exp_neg_sq (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    Real.exp (-(k * Real.sin (Ω * t) / Ω) ^ 2 / (4 * (m / (2 * T)))) *
        Real.exp (-(k * (1 - Real.cos (Ω * t)) / Ω) ^ 2 / (4 * (m / (2 * T)))) =
      Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  linear_combination (-2 * k ^ 2) * Real.sin_sq_add_cos_sq (Ω * t)

/-- The integral over the velocities of a Maxwellian distribution and the phase factor of a wave.
The parameter is `b = k² T / (m Ω²)`. -/
private lemma integral_maxwellianPlane_mul_exp (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    Integrable (fun v : ℝ × ℝ => (maxwellianPlane n m T v : ℂ) *
        exp (I * (k * gyrationDisplacement Ω t v))) ∧
      ∫ v : ℝ × ℝ, (maxwellianPlane n m T v : ℂ) * exp (I * (k * gyrationDisplacement Ω t v)) =
        n * (Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℂ) := by
  set β : ℝ := m / (2 * T) with hβ
  have hβ0 : 0 < β := by positivity
  have hβre : 0 < (β : ℂ).re := by simpa using hβ0
  set a : ℝ := k * Real.sin (Ω * t) / Ω with ha
  set c : ℝ := k * (1 - Real.cos (Ω * t)) / Ω with hc
  have hprod : (fun v : ℝ × ℝ => (maxwellianPlane n m T v : ℂ) *
      exp (I * (k * gyrationDisplacement Ω t v))) = fun v =>
        (n * (m / (2 * Real.pi * T)) : ℂ) * ((exp (I * a * v.1) * exp (-β * (v.1 : ℂ) ^ 2)) *
          (exp (I * c * v.2) * exp (-β * (v.2 : ℂ) ^ 2))) := by
    funext v
    have hΩ' : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩ
    simp only [maxwellianPlane, gyrationDisplacement, ← hβ]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [ha, hc]
    push_cast
    field_simp
    ring
  have hi (r : ℝ) := integrable_cexp_mul_cexp_neg_mul_sq hβre r
  rw [hprod]
  refine ⟨((hi a).mul_prod (hi c)).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
      (fun x : ℝ => exp (I * a * x) * exp (-β * (x : ℂ) ^ 2))
      (fun x : ℝ => exp (I * c * x) * exp (-β * (x : ℂ) ^ 2)),
    fourierIntegral_gaussian hβre, fourierIntegral_gaussian hβre]
  have hsq : (Real.pi / β : ℂ) ^ (1 / 2 : ℂ) * (Real.pi / β : ℂ) ^ (1 / 2 : ℂ) = Real.pi / β := by
    have hne : (Real.pi / β : ℂ) ≠ 0 := by
      have : (Real.pi / β : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [← cpow_add _ _ hne]
    norm_num
  have hexp : exp (-(a : ℂ) ^ 2 / (4 * β)) * exp (-(c : ℂ) ^ 2 / (4 * β)) =
      (Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℂ) := by
    exact_mod_cast congrArg ofReal (exp_neg_sq_mul_exp_neg_sq hm hT hΩ k t)
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm : (n * (m / (2 * Real.pi * T)) : ℂ) * (Real.pi / β) = n := by
    rw [hβ]
    push_cast
    field_simp
  rw [← hexp]
  linear_combination (n * (m / (2 * Real.pi * T)) * (exp (-(a : ℂ) ^ 2 / (4 * β)) *
    exp (-(c : ℂ) ^ 2 / (4 * β)))) * hsq + (exp (-(a : ℂ) ^ 2 / (4 * β)) *
      exp (-(c : ℂ) ^ 2 / (4 * β))) * hnorm

/-- The expansion of the integral over earlier times in harmonics of the gyrofrequency. -/
private lemma integral_exp_mul_gyration (b Ω : ℝ) (hω : 0 < ω.im) :
    Summable (fun j : ℤ => (besselWeight b j : ℂ) / (ω - j * Ω)) ∧
      I * ω * ∫ t in Iic (0 : ℝ), exp (-(I * ω * t)) *
        (Real.exp (-(b * (1 - Real.cos (Ω * t)))) : ℂ) =
          -∑' j : ℤ, (besselWeight b j : ℂ) * (ω / (ω - j * Ω)) := by
  have hre (j : ℤ) : 0 < (I * (j * Ω - ω)).re := by simpa using hω
  have hne (j : ℤ) : (ω - j * Ω : ℂ) ≠ 0 := fun h => hω.ne' (by simpa using congrArg im h)
  have hterm (j : ℤ) (t : ℝ) : exp (-(I * ω * t)) * ((besselWeight b j : ℂ) *
      exp (j * (Ω * t : ℝ) * I)) = (besselWeight b j : ℂ) * exp (I * (j * Ω - ω) * t) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi (j : ℤ) : IntegrableOn (fun t : ℝ => (besselWeight b j : ℂ) *
      exp (I * (j * Ω - ω) * t)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (hre j) 0).const_mul _
  have hnorm (j : ℤ) : ∫ t in Iic (0 : ℝ), ‖(besselWeight b j : ℂ) * exp (I * (j * Ω - ω) * t)‖ =
      |besselWeight b j| * (ω.im)⁻¹ := by
    have h1 (t : ℝ) : ‖(besselWeight b j : ℂ) * exp (I * (j * Ω - ω) * t)‖ =
        |besselWeight b j| * Real.exp (ω.im * t) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp]
      congr 2
      simp
    simp only [h1]
    rw [integral_const_mul, integral_exp_mul_Iic hω]
    simp
  have hsum := hasSum_integral_of_summable_integral_norm hi (by
    simp only [hnorm]
    exact (summable_besselWeight b).abs.mul_right _)
  have hval (j : ℤ) : ∫ t in Iic (0 : ℝ), (besselWeight b j : ℂ) * exp (I * (j * Ω - ω) * t) =
      I * ((besselWeight b j : ℂ) / (ω - j * Ω)) := by
    rw [integral_const_mul, integral_exp_mul_complex_Iic (hre j)]
    have h1 : (I * (j * Ω - ω) : ℂ) = -(I * (ω - j * Ω)) := by ring
    have h2 := hne j
    rw [h1]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
    simp
  have hfun : ∫ t in Iic (0 : ℝ), ∑' j : ℤ, (besselWeight b j : ℂ) * exp (I * (j * Ω - ω) * t) =
      ∫ t in Iic (0 : ℝ), exp (-(I * ω * t)) *
        (Real.exp (-(b * (1 - Real.cos (Ω * t)))) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h := (hasSum_besselWeight_mul_cexp b (Ω * t)).mul_left (exp (-(I * ω * t)))
    simp only [hterm] at h
    exact h.tsum_eq
  simp only [hval] at hsum
  rw [hfun] at hsum
  have hs : Summable fun j : ℤ => (besselWeight b j : ℂ) / (ω - j * Ω) := by
    have h := hsum.summable.mul_left (-I)
    refine h.congr fun j => ?_
    linear_combination (-((besselWeight b j : ℂ) / (ω - j * Ω))) * I_sq
  refine ⟨hs, ?_⟩
  rw [← hsum.tsum_eq, tsum_mul_left, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  linear_combination (ω * ((besselWeight b j : ℂ) / (ω - j * Ω))) * I_sq

/-- The density of the response of a Maxwellian distribution as a sum over the harmonics of the
gyrofrequency, with `b = k² T / (m Ω²)`. -/
lemma integral_gyratingResponse (hΩ : Ω ≠ 0) (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (h : IsGyratingResponse q m (maxwellianPlane n m T) Ω k ω φ₁ f₁) :
    ∫ v, f₁ v = -(q * φ₁ / T) * n * (1 - ∑' j : ℤ,
      (besselWeight (k ^ 2 * T / (m * Ω ^ 2)) j : ℂ) * (ω / (ω - j * Ω))) := by
  have hsplit (v : ℝ × ℝ) (t : ℝ) : (maxwellianPlane n m T v : ℂ) *
      exp (I * (k * gyrationDisplacement Ω t v - ω * t)) =
        exp (-(I * ω * t)) * ((maxwellianPlane n m T v : ℂ) *
          exp (I * (k * gyrationDisplacement Ω t v))) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have h0 := integral_maxwellianPlane_mul_exp (n := n) hm hT hΩ k 0
  simp only [gyrationDisplacement, mul_zero, Real.sin_zero, Real.cos_zero, sub_self, add_zero,
    zero_div, ofReal_zero, Complex.exp_zero, mul_one, neg_zero, Real.exp_zero, ofReal_one] at h0
  -- The integral over velocities and times converges absolutely.
  have hint : Integrable (Function.uncurry fun (v : ℝ × ℝ) (t : ℝ) =>
      (maxwellianPlane n m T v : ℂ) * exp (I * (k * gyrationDisplacement Ω t v - ω * t)))
      (volume.prod (volume.restrict (Iic 0))) := by
    have h1 : Integrable (fun p : (ℝ × ℝ) × ℝ => ‖(maxwellianPlane n m T p.1 : ℂ)‖ *
        Real.exp (ω.im * p.2)) (volume.prod (volume.restrict (Iic 0))) :=
      h0.1.norm.mul_prod (integrableOn_exp_mul_Iic hω 0)
    have hc : Continuous (Function.uncurry fun (v : ℝ × ℝ) (t : ℝ) =>
        (maxwellianPlane n m T v : ℂ) * exp (I * (k * gyrationDisplacement Ω t v - ω * t))) := by
      unfold maxwellianPlane gyrationDisplacement Function.uncurry
      fun_prop
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Function.uncurry, norm_mul]
    exact (congrArg _ (norm_orbitPhase (Ω := Ω) (k := k) (ω := ω) p.1 p.2)).le
  have hswap := integral_integral_swap hint
  simp only [integral_const_mul] at hswap
  have hinner (t : ℝ) : ∫ v : ℝ × ℝ, (maxwellianPlane n m T v : ℂ) *
      exp (I * (k * gyrationDisplacement Ω t v - ω * t)) = n * (exp (-(I * ω * t)) *
        (Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℂ)) := by
    simp only [hsplit]
    rw [integral_const_mul, (integral_maxwellianPlane_mul_exp hm hT hΩ k t).2]
    ring
  simp only [hinner] at hswap
  rw [integral_const_mul] at hswap
  have hi2 : Integrable fun v : ℝ × ℝ => (maxwellianPlane n m T v : ℂ) * ∫ t in Iic (0 : ℝ),
      exp (I * (k * gyrationDisplacement Ω t v - ω * t)) := by
    refine hint.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    simp only [Function.uncurry, integral_const_mul]
  have hfun : (fun v => f₁ v) = fun v => -(q * φ₁ / T) * ((maxwellianPlane n m T v : ℂ) +
      I * ω * ((maxwellianPlane n m T v : ℂ) * ∫ t in Iic (0 : ℝ),
        exp (I * (k * gyrationDisplacement Ω t v - ω * t)))) := by
    funext v
    rw [h.eq_integral hΩ hm.ne' hT.ne' hω]
    ring
  rw [hfun, integral_const_mul, integral_add h0.1 (hi2.const_mul _), integral_const_mul, hswap,
    h0.2]
  have hharm := (integral_exp_mul_gyration (k ^ 2 * T / (m * Ω ^ 2)) Ω hω).2
  linear_combination (-(q * φ₁ / T) * n) * hharm

/-!

## D. The dielectric function

-/

/-- The dielectric function `1 + (1 - ∑ⱼ exp (-b) I_|j|(b) ω / (ω - j Ω)) / κ` for propagation
across the magnetic field, with `b = k² T / (m Ω²)` and `κ = k² λ_D²`. -/
noncomputable def bernsteinDielectric (κ b Ω : ℝ) (ω : ℂ) : ℂ :=
  1 + (1 - ∑' j : ℤ, (besselWeight b j : ℂ) * (ω / (ω - j * Ω))) / κ

/-- Poisson's equation for the response of a Maxwellian plasma in a magnetic field. The difference
of `ε₀ k² φ₁` and the charge density of the response is `ε₀ k² φ₁` times the dielectric function. A
wave without external charges requires a zero of the dielectric function. -/
lemma poisson_gyratingResponse (𝓕 : FreeSpace) (s : ChargedParticle) (kB : BoltzmannConstant)
    {T : Temperature} {B : ℝ} (hB : B ≠ 0) (hq : s.charge ≠ 0) (hn : 0 < n) (hk : k ≠ 0)
    (hT : 0 < (T : ℝ)) (hω : 0 < ω.im)
    (h : IsGyratingResponse s.charge s.mass (maxwellianPlane n s.mass (kB * T))
      (s.gyrofrequency B) k ω φ₁ f₁) :
    𝓕.ε₀ * k ^ 2 * φ₁ - s.charge * ∫ v, f₁ v =
      𝓕.ε₀ * k ^ 2 * φ₁ * bernsteinDielectric (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2)
        (k ^ 2 * (kB * T) / (s.mass * s.gyrofrequency B ^ 2)) (s.gyrofrequency B) ω := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hε := 𝓕.ε₀_pos
  have hΩ : s.gyrofrequency B ≠ 0 := by
    rw [ChargedParticle.gyrofrequency]
    exact div_ne_zero (mul_ne_zero hq hB) s.mass_ne_zero
  have hl : k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2 =
      k ^ 2 * (𝓕.ε₀ * (kB * T)) / (n * s.charge ^ 2) := by
    rw [ChargedParticle.debyeLength, Real.sq_sqrt (by positivity)]
    ring
  rw [integral_gyratingResponse hΩ s.mass_pos hkT hω h, bernsteinDielectric, hl]
  generalize (∑' j : ℤ, _ : ℂ) = σ
  have h1 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have h2 : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have h3 : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have h4 : (s.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have h5 : (((kB : ℝ) * T : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hkT.ne'
  push_cast at h5 ⊢
  field_simp
  ring

/-- The dielectric coefficient of the pair of harmonics `j` and `-j`. -/
noncomputable def harmonicCoeff (Ω : ℝ) (ω : ℂ) (j : ℤ) : ℂ :=
  (j * Ω) ^ 2 / (ω ^ 2 - (j * Ω) ^ 2)

/-- The coefficient of the harmonic `j` as the mean of the resonant terms for `j` and `-j`, less
one. -/
private lemma harmonicCoeff_eq {j : ℤ} (h1 : ω ≠ j * Ω) (h2 : ω ≠ -(j * Ω)) :
    harmonicCoeff Ω ω j = (ω / (ω - j * Ω) + ω / (ω + j * Ω)) / 2 - 1 := by
  have h1' : ω - j * Ω ≠ 0 := sub_ne_zero.mpr h1
  have h2' : ω + j * Ω ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  have h3 : ω ^ 2 - (j * Ω) ^ 2 = (ω - j * Ω) * (ω + j * Ω) := by ring
  rw [harmonicCoeff, h3]
  field_simp
  ring

/-- The resonant terms `ω / (ω - j Ω)` are bounded uniformly in `j`. -/
private lemma exists_norm_le_resonance (hΩ : Ω ≠ 0) (ω : ℂ) :
    ∃ C, ∀ j : ℤ, ‖ω / (ω - j * Ω)‖ ≤ C := by
  have h1 : Tendsto (fun j : ℤ => ‖(j : ℂ) * Ω‖) cofinite atTop := by
    have h2 : Tendsto (fun j : ℤ => ‖j‖) cofinite atTop := by
      rw [← Filter.cocompact_eq_cofinite]
      exact tendsto_norm_cocompact_atTop
    refine (h2.atTop_mul_const (norm_pos_iff.mpr (ofReal_ne_zero.mpr hΩ))).congr fun j => ?_
    rw [norm_mul, norm_intCast, Int.norm_eq_abs]
  have h2 : Tendsto (fun j : ℤ => ‖ω / (ω - j * Ω)‖) cofinite (𝓝 0) := by
    have h3 : Tendsto (fun j : ℤ => ‖(ω - j * Ω : ℂ)‖) cofinite atTop := by
      refine tendsto_atTop_mono (fun j => ?_) (tendsto_atTop_add_const_right _ (-‖ω‖) h1)
      have := norm_sub_norm_le ((j : ℂ) * Ω) ω
      rw [norm_sub_rev] at this
      linarith
    simpa only [norm_div] using h3.const_div_atTop ‖ω‖
  obtain ⟨C, hC⟩ := h2.bddAbove_range_of_cofinite
  exact ⟨C, fun j => hC ⟨j, rfl⟩⟩

/-- The coefficients of the harmonics are bounded uniformly in `j` if the frequency is not a
multiple of the gyrofrequency. -/
private lemma exists_norm_le_harmonicCoeff (hΩ : Ω ≠ 0) (hω : ∀ j : ℤ, ω ≠ j * Ω) :
    ∃ C, ∀ j, ‖harmonicCoeff Ω ω j‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_resonance hΩ ω
  refine ⟨C + 1, fun j => ?_⟩
  have h2 := hC (-j)
  push_cast at h2
  rw [neg_mul, sub_neg_eq_add] at h2
  rw [harmonicCoeff_eq (hω j) (by simpa using hω (-j))]
  calc _ ≤ ‖(ω / (ω - j * Ω) + ω / (ω + j * Ω)) / 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (C + C) / 2 + 1 := by
        rw [norm_div, norm_one, Complex.norm_two]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (hC j) h2)
    _ = C + 1 := by ring

/-- The series of the dielectric function converges absolutely if the frequency is not a multiple
of the gyrofrequency. -/
lemma summable_besselWeight_mul_resonance (hΩ : Ω ≠ 0) (b : ℝ) (ω : ℂ) :
    Summable fun j : ℤ => ‖(besselWeight b j : ℂ) * (ω / (ω - j * Ω))‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_resonance hΩ ω
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_besselWeight b).abs.mul_right C)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)

/-- The dielectric function with poles in `ω²` at the squares of the harmonics. The harmonic zero
does not contribute. -/
lemma bernsteinDielectric_eq_tsum (hΩ : Ω ≠ 0) (κ b : ℝ) (hω : ∀ j : ℤ, ω ≠ j * Ω) :
    bernsteinDielectric κ b Ω ω =
      1 - (∑' j : ℤ, (besselWeight b j : ℂ) * harmonicCoeff Ω ω j) / κ := by
  have h1 := (summable_besselWeight_mul_resonance hΩ b ω).of_norm.hasSum
  have h2 := (Equiv.neg ℤ).hasSum_iff.mpr h1
  have h3 : HasSum (fun j : ℤ => (besselWeight b j : ℂ)) 1 := by
    simpa using hasSum_ofReal.mpr (hasSum_besselWeight b)
  have h4 := ((h1.add h2).div_const 2).sub h3
  have h5 : HasSum (fun j : ℤ => (besselWeight b j : ℂ) * harmonicCoeff Ω ω j)
      ((∑' j : ℤ, (besselWeight b j : ℂ) * (ω / (ω - j * Ω))) - 1) := by
    convert! h4 using 1
    · funext j
      simp only [Function.comp_apply, Equiv.neg_apply, besselWeight_neg, Int.cast_neg, neg_mul,
        sub_neg_eq_add]
      rw [harmonicCoeff_eq (hω j) (by simpa using hω (-j))]
      ring
    · ring
  rw [bernsteinDielectric, h5.tsum_eq]
  ring

/-!

## E. The limit of a cold plasma

-/

/-- For `b → 0` the dielectric function tends to that of a cold plasma with the square `P` of the
plasma frequency, if the frequency is not a multiple of the gyrofrequency. -/
lemma tendsto_bernsteinDielectric_zero (hΩ : Ω ≠ 0) (P : ℝ) (hω : ∀ j : ℤ, ω ≠ j * Ω) :
    Tendsto (fun b : ℝ => bernsteinDielectric (b * Ω ^ 2 / P) b Ω ω) (𝓝[>] 0)
      (𝓝 (1 - P / (ω ^ 2 - Ω ^ 2))) := by
  obtain ⟨C, hC⟩ := exists_norm_le_harmonicCoeff hΩ hω
  have h := tendsto_tsum_besselWeight_div hC (by simp [harmonicCoeff])
  have h1 := (h.const_mul (P / Ω ^ 2 : ℂ)).const_sub 1
  have hΩ' : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩ
  refine (h1.congr fun b => ?_).trans (le_of_eq ?_)
  · rw [bernsteinDielectric_eq_tsum hΩ _ _ hω, ← tsum_mul_left, ← tsum_div_const]
    refine congrArg _ (tsum_congr fun j => ?_)
    push_cast
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [harmonicCoeff, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_sq]
    congr 2
    field_simp
    ring

/-- For wavelengths that are long in comparison with the gyroradius and the Debye length the
dielectric function of a Maxwellian plasma tends to that of a cold plasma,
`1 - ω_p² / (ω² - Ω²)`. -/
lemma tendsto_bernsteinDielectric_cold (𝓕 : FreeSpace) (s : ChargedParticle)
    (kB : BoltzmannConstant)
    {T : Temperature} {B : ℝ} (hB : B ≠ 0) (hq : s.charge ≠ 0) (hn : 0 < n) (hT : 0 < (T : ℝ))
    (hω : ∀ j : ℤ, ω ≠ j * s.gyrofrequency B) :
    Tendsto (fun k : ℝ => bernsteinDielectric (k ^ 2 * s.debyeLength 𝓕 kB T n ^ 2)
        (k ^ 2 * (kB * T) / (s.mass * s.gyrofrequency B ^ 2)) (s.gyrofrequency B) ω) (𝓝[≠] 0)
      (𝓝 (1 - (s.plasmaFrequency 𝓕 n ^ 2 : ℝ) / (ω ^ 2 - (s.gyrofrequency B) ^ 2))) := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hε := 𝓕.ε₀_pos
  have hm := s.mass_pos
  have hΩ : s.gyrofrequency B ≠ 0 := by
    rw [ChargedParticle.gyrofrequency]
    exact div_ne_zero (mul_ne_zero hq hB) s.mass_ne_zero
  have hb : Tendsto (fun k : ℝ => k ^ 2 * (kB * T) / (s.mass * s.gyrofrequency B ^ 2)) (𝓝[≠] 0)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun k : ℝ =>
          k ^ 2 * ((kB : ℝ) * T) / (s.mass * s.gyrofrequency B ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
      exact mem_Ioi.mpr (by positivity)
  refine ((tendsto_bernsteinDielectric_zero hΩ (s.plasmaFrequency 𝓕 n ^ 2) hω).comp hb).congr
    fun k => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [ChargedParticle.debyeLength, ChargedParticle.plasmaFrequency, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

end Plasma
