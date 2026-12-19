/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselWeightTransverse
public import Alpha.Plasma.Waves.HelicalOrbitResponse
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The current induced by a transverse wave in a hot magnetized plasma

The current that a transverse electric field drives perpendicular to the wavevector.

## i. Overview

A wave `exp (i (k_x x + k_z z - ω t))` propagates at an arbitrary angle to a uniform magnetic field
along the `z` axis. Its electric field `E₁` is along the `y` axis, perpendicular to the wavevector
and to the uniform field. By Faraday's law the wave has the magnetic field
`(-k_z E₁ / ω, 0, k_x E₁ / ω)`. The unperturbed distribution function is a bi-Maxwellian. This is
the polarization of a compression of the magnetic field in which charge separation is neglected.

The source of the linearized Vlasov equation is

`(q E₁ / (T_⊥ ω)) f₀ v_y (ω + (T_⊥ / T_∥ - 1) k_z v_z)`.

The integration along the helices gives the current along the electric field as a series over the
harmonics of the gyrofrequency. The weights are the Fourier coefficients `Y_j(b)` of

`(cos θ + b (1 - cos θ)²) exp (-b (1 - cos θ))`, with `b = k_x² T_⊥ / (m Ω²)`.

## ii. Key results

- `Plasma.inductiveSource` : The source with the electric and the magnetic force of the wave.
- `Plasma.integral_maxwellianPlane_mul_correlation` : The correlation of the transverse velocity
  components at two times.
- `Plasma.integral_inductiveResponse` : The current as a series over the harmonics.
- `Plasma.ampere_inductiveResponse` : The dispersion function in Ampère's law.

## iii. Table of contents

- A. The source of the linearized equation
- B. The velocity correlation
- C. The current
- D. The dispersion function

## iv. References

* T. H. Stix, Waves in Plasmas, on the susceptibilities of a hot plasma in a magnetic field.
  [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Electromagnetism Filter MeasureTheory Set Topology

variable {Ω kx kz q m n T Tperp Tpar : ℝ} {ω E₁ : ℂ} {f₁ : (ℝ × ℝ) × ℝ → ℂ}

/-!

## A. The source of the linearized equation

-/

/-- The source `-(q / m) (E + v ⨯ B) ⬝ ∂f₀/∂v` of the linearized kinetic equation for particles of
charge `q` and mass `m` in a wave with the electric field `E₁` along the `y` axis and the magnetic
field `(-k_z E₁ / ω, 0, k_x E₁ / ω)`. -/
noncomputable def inductiveSource (q m : ℝ) (f₀ : (ℝ × ℝ) × ℝ → ℝ) (kx kz : ℝ) (ω E₁ : ℂ)
    (v : (ℝ × ℝ) × ℝ) : ℂ :=
  -(q / m) * (v.1.2 * (kx * E₁ / ω) * (deriv (fun u => f₀ ((u, v.1.2), v.2)) v.1.1 : ℝ) +
    (E₁ + v.2 * (-(kz * E₁ / ω)) - v.1.1 * (kx * E₁ / ω)) *
      (deriv (fun u => f₀ ((v.1.1, u), v.2)) v.1.2 : ℝ) -
    v.1.2 * (-(kz * E₁ / ω)) * (deriv (fun u => f₀ (v.1, u)) v.2 : ℝ))

/-- The source of a transverse wave in a bi-Maxwellian distribution. -/
lemma inductiveSource_magnetizedMaxwellian (hm : m ≠ 0) (hperp : Tperp ≠ 0) (hpar : Tpar ≠ 0)
    (hω : ω ≠ 0) (v : (ℝ × ℝ) × ℝ) :
    inductiveSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz ω E₁ v =
      q * E₁ / (Tperp * ω) * magnetizedMaxwellian n m Tperp Tpar v * v.1.2 *
        (ω + ((Tperp / Tpar : ℝ) - 1) * kz * v.2) := by
  have h1 : deriv (fun u => magnetizedMaxwellian n m Tperp Tpar ((u, v.1.2), v.2)) v.1.1 =
      -(m / Tperp) * v.1.1 * magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian]
    rw [deriv_mul_const_field, deriv_maxwellianPlane_fst hperp]
    ring
  have h2 : deriv (fun u => magnetizedMaxwellian n m Tperp Tpar ((v.1.1, u), v.2)) v.1.2 =
      -(m / Tperp) * v.1.2 * magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian]
    rw [deriv_mul_const_field, deriv_maxwellianPlane_snd hperp]
    ring
  have h3 : deriv (fun u => magnetizedMaxwellian n m Tperp Tpar (v.1, u)) v.2 =
      -(m / Tpar) * v.2 * magnetizedMaxwellian n m Tperp Tpar v := by
    simp only [magnetizedMaxwellian]
    rw [deriv_const_mul_field, deriv_maxwellianLine hpar]
    ring
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have h4 : (Tperp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hperp
  have h5 : (Tpar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpar
  rw [inductiveSource, h1, h2, h3]
  push_cast
  field_simp
  ring

/-!

## B. The velocity correlation

-/

/-- The integral over the plane of a Gaussian function with the phase factor `exp (i (a x + c y))`
and the weight `C y² - D x y`, which is a product of one-dimensional Gaussian integrals. -/
private lemma integral_sq_sub_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a c : ℝ) (C D : ℂ) :
    ∫ v : ℝ × ℝ, (C * ((exp (I * a * v.1) * (Real.exp (-β * v.1 ^ 2) : ℂ)) *
        ((v.2 : ℂ) ^ 2 * (exp (I * c * v.2) * (Real.exp (-β * v.2 ^ 2) : ℂ)))) -
        D * ((v.1 * (exp (I * a * v.1) * (Real.exp (-β * v.1 ^ 2) : ℂ))) *
          (v.2 * (exp (I * c * v.2) * (Real.exp (-β * v.2 ^ 2) : ℂ))))) =
      (C / (2 * β) - c * (c * C - a * D) / (4 * β ^ 2)) *
        ((√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) *
          (√(Real.pi / β) * Real.exp (-c ^ 2 / (4 * β))) : ℝ) : ℂ) := by
  let g (r x : ℝ) : ℂ := exp (I * r * x) * (Real.exp (-β * x ^ 2) : ℂ)
  have i1 : Integrable fun v : ℝ × ℝ => g a v.1 * ((v.2 : ℂ) ^ 2 * g c v.2) :=
    (integrable_cexp_mul_gaussian hβ a).mul_prod (integrable_sq_mul_cexp_mul_gaussian hβ c)
  have i2 : Integrable fun v : ℝ × ℝ => (v.1 * g a v.1) * (v.2 * g c v.2) :=
    (integrable_mul_cexp_mul_gaussian hβ a).mul_prod (integrable_mul_cexp_mul_gaussian hβ c)
  have p1 : ∫ v : ℝ × ℝ, g a v.1 * ((v.2 : ℂ) ^ 2 * g c v.2) = _ :=
    integral_prod_mul (μ := volume) (ν := volume) (g a) (fun x : ℝ => (x : ℂ) ^ 2 * g c x)
  have p2 : ∫ v : ℝ × ℝ, (v.1 * g a v.1) * (v.2 * g c v.2) = _ :=
    integral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => x * g a x)
      (fun x : ℝ => x * g c x)
  refine (integral_sub (i1.const_mul C) (i2.const_mul D)).trans ?_
  rw [integral_const_mul, integral_const_mul, p1, p2]
  simp only [g]
  rw [integral_cexp_mul_gaussian hβ, integral_sq_mul_cexp_mul_gaussian hβ,
    integral_mul_cexp_mul_gaussian hβ, integral_mul_cexp_mul_gaussian hβ, ofReal_mul (_ * _)]
  have hβC : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  generalize ((√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) : ℂ) = J₁
  generalize ((√(Real.pi / β) * Real.exp (-c ^ 2 / (4 * β)) : ℝ) : ℂ) = J₂
  field_simp
  linear_combination (-4 * a * c * D * J₁ * J₂) * I_sq

/-- The correlation of the velocity components along the `y` axis at the times zero and `t` in a
Maxwellian distribution, with the phase factor of a wave and with `b = k² T / (m Ω²)`. -/
lemma integral_maxwellianPlane_mul_correlation (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    ∫ v : ℝ × ℝ, (maxwellianPlane n m T v : ℂ) * (v.2 * (gyrate Ω t v).2 : ℝ) *
        exp (I * (k * gyrationDisplacement Ω t v)) =
      n * (T / m) * (((Real.cos (Ω * t) + k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)) ^ 2) *
        Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℝ) : ℂ) := by
  have hβ : 0 < m / (2 * T) := by positivity
  set a : ℝ := k * Real.sin (Ω * t) / Ω with ha
  set c : ℝ := k * (1 - Real.cos (Ω * t)) / Ω with hc
  have he (v : ℝ × ℝ) : (maxwellianPlane n m T v : ℂ) * (v.2 * (gyrate Ω t v).2 : ℝ) *
      exp (I * (k * gyrationDisplacement Ω t v)) = (n * (m / (2 * Real.pi * T)) : ℂ) *
        ((Real.cos (Ω * t) : ℂ) * ((exp (I * a * v.1) *
            (Real.exp (-(m / (2 * T)) * v.1 ^ 2) : ℂ)) *
          ((v.2 : ℂ) ^ 2 * (exp (I * c * v.2) * (Real.exp (-(m / (2 * T)) * v.2 ^ 2) : ℂ)))) -
          (Real.sin (Ω * t) : ℂ) * ((v.1 * (exp (I * a * v.1) *
            (Real.exp (-(m / (2 * T)) * v.1 ^ 2) : ℂ))) *
            (v.2 * (exp (I * c * v.2) * (Real.exp (-(m / (2 * T)) * v.2 ^ 2) : ℂ))))) := by
    rw [maxwellianPlane_eq_mul, cexp_gyrationDisplacement hΩ, ← ha, ← hc, gyrate]
    push_cast
    ring
  simp only [he]
  rw [integral_const_mul, integral_sq_sub_mul_cexp_mul_gaussian hβ,
    gaussian_mul_gaussian_gyration hm hT hΩ k t]
  -- The geometry of the gyration.
  have hgeo : c * Real.cos (Ω * t) - a * Real.sin (Ω * t) = -c := by
    rw [ha, hc]
    field_simp
    linear_combination (-k) * Real.sin_sq_add_cos_sq (Ω * t)
  have hb : k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)) ^ 2 = c ^ 2 * (T / m) := by
    rw [hc]
    field_simp
  rw [hb]
  norm_cast
  rw [hgeo]
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-!

## C. The current

-/

/-- The moments of a Maxwellian distribution that bound the velocity correlation exist. -/
private lemma integrable_correlation_bound (hm : 0 < m) (hT : 0 < T) (n : ℝ) :
    Integrable fun v : ℝ × ℝ => |maxwellianPlane n m T v| * (|v.2| * (|v.1| + |v.2|)) := by
  have hβ : 0 < m / (2 * T) := by positivity
  have h1 := integrable_one_add_abs_pow_mul_exp_neg_mul_sq hβ 2
  refine ((h1.mul_prod h1).const_mul |n * (m / (2 * Real.pi * T))|).mono' ?_
    (Eventually.of_forall fun v => ?_)
  · have h2 := continuous_maxwellianPlane n m T
    exact (by fun_prop : Continuous fun v : ℝ × ℝ =>
      |maxwellianPlane n m T v| * (|v.2| * (|v.1| + |v.2|))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), maxwellianPlane_eq_mul, abs_mul,
      abs_of_pos (by positivity : 0 < Real.exp (-(m / (2 * T)) * v.1 ^ 2) *
        Real.exp (-(m / (2 * T)) * v.2 ^ 2)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 : |v.2| * (|v.1| + |v.2|) ≤ (1 + |v.1|) ^ 2 * (1 + |v.2|) ^ 2 := by
      have hx := abs_nonneg v.1
      have hy := abs_nonneg v.2
      have h4 : |v.2| * (|v.1| + |v.2|) ≤ (1 + |v.1|) * (1 + |v.2|) ^ 2 := by
        nlinarith [mul_nonneg hx hy, mul_nonneg hx (mul_nonneg hy hy)]
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith
    calc _ ≤ Real.exp (-(m / (2 * T)) * v.1 ^ 2) * Real.exp (-(m / (2 * T)) * v.2 ^ 2) *
          ((1 + |v.1|) ^ 2 * (1 + |v.2|) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

/-- The product of the velocity components along the `y` axis at the times zero and `t` has a bound
that does not depend on the time. -/
private lemma abs_mul_gyrate_snd_le (Ω t : ℝ) (v : ℝ × ℝ) :
    |v.2 * (gyrate Ω t v).2| ≤ |v.2| * (|v.1| + |v.2|) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [gyrate]
  calc _ ≤ |v.2 * Real.cos (Ω * t)| + |v.1 * Real.sin (Ω * t)| := abs_sub _ _
    _ ≤ |v.2| * 1 + |v.1| * 1 := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = _ := by ring

/-- The source of a transverse wave in a bi-Maxwellian distribution is continuous. -/
private lemma continuous_inductiveSource (hm : m ≠ 0) (hperp : Tperp ≠ 0) (hpar : Tpar ≠ 0)
    (hω : ω ≠ 0) :
    Continuous (inductiveSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz ω E₁) := by
  have hcf := continuous_magnetizedMaxwellian n m Tperp Tpar
  simp only [funext (inductiveSource_magnetizedMaxwellian (q := q) (n := n) (kx := kx)
    (kz := kz) (E₁ := E₁) hm hperp hpar hω)]
  fun_prop

/-- The current along the electric field in the response of a bi-Maxwellian distribution to a
growing transverse wave, divided by the charge. It is a sum over the harmonics of the gyrofrequency
with the weights `Y_j(b)` and `b = k_x² T_⊥ / (m Ω²)`. -/
lemma integral_inductiveResponse (hΩ : Ω ≠ 0) (hm : 0 < m) (hperp : 0 < Tperp) (hpar : 0 < Tpar)
    (hω : 0 < ω.im) (h : IsHelicalResponse Ω kx kz ω
      (inductiveSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz ω E₁) f₁) :
    ∫ v, v.1.2 * f₁ v = I * (n * q * E₁ / (m * ω)) * ∑' j : ℤ,
      (besselWeightTransverse (kx ^ 2 * Tperp / (m * Ω ^ 2)) j : ℂ) *
        parallelResonance m Tpar (Tperp / Tpar) kz ω (j * Ω) := by
  have hω0 : ω ≠ 0 := fun h0 => hω.ne' (by rw [h0, zero_im])
  set A : ℝ := Tperp / Tpar with hA
  set b : ℝ := kx ^ 2 * Tperp / (m * Ω ^ 2) with hb
  let F (v : ℝ × ℝ) (t : ℝ) : ℂ := (maxwellianPlane n m Tperp v : ℂ) *
    (v.2 * (gyrate Ω t v).2 : ℝ) * exp (I * (kx * gyrationDisplacement Ω t v))
  let G (u : ℝ) : ℂ := (maxwellianLine m Tpar u : ℂ) * (ω + ((A - 1) * kz * u : ℝ))
  have hGc : Continuous G :=
    (continuous_ofReal.comp (continuous_maxwellianLine m Tpar)).mul (by fun_prop)
  have hmain := integral_helical_harmonics (Ω := Ω) (kz := kz) (F := F) (G := G)
    (D := fun v => |maxwellianPlane n m Tperp v| * (|v.2| * (|v.1| + |v.2|)))
    (c := fun j => n * (Tperp / m) * (besselWeightTransverse b j : ℂ)) hω
    (by
      have h1 := continuous_maxwellianPlane n m Tperp
      unfold F gyrationDisplacement gyrate Function.uncurry
      fun_prop)
    (integrable_correlation_bound hm hperp n)
    (fun v t => by
      simp only [F]
      rw [norm_mul, norm_cexp_gyrationDisplacement, mul_one, norm_mul, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_mul_gyrate_snd_le Ω t v) (abs_nonneg _))
    (integrable_maxwellianLine_mul_linear hm hpar ω _) hGc
    (by
      simp only [norm_mul, norm_real]
      exact (summable_besselWeightTransverse b).norm.mul_left _)
    (fun t => by
      simp only [F, integral_maxwellianPlane_mul_correlation hm hperp hΩ]
      simpa only [mul_assoc] using (hasSum_besselWeightTransverse_mul_cexp b (Ω * t)).mul_left
        (n * (Tperp / m) : ℂ))
  have hsrc := continuous_inductiveSource (q := q) (n := n) (kx := kx) (kz := kz) (E₁ := E₁)
    hm.ne' hperp.ne' hpar.ne' hω0
  have he (v : (ℝ × ℝ) × ℝ) : v.1.2 * f₁ v = q * E₁ / (Tperp * ω) *
      ∫ t in Iic (0 : ℝ), F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t) := by
    rw [h.eq_integral hΩ hω (fun v => hsrc.comp (continuous_helix v)) v, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [inductiveSource_magnetizedMaxwellian hm.ne' hperp.ne' hpar.ne' hω0]
    simp only [F, G, magnetizedMaxwellian, helicalPhase_eq_mul, helix, maxwellianPlane_gyrate_eq,
      ← hA]
    push_cast
    ring
  simp only [he]
  rw [integral_const_mul, hmain.2, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [G, integral_maxwellianLine_mul_resonance]
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (Tperp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hperp.ne'
  field_simp

/-!

## D. The dispersion function

-/

/-- The function `k² + (μ₀ n q² / m) ∑ⱼ Y_j(b) R_j` in Ampère's law for a transverse wave in a
bi-Maxwellian plasma, without the displacement current. -/
noncomputable def inductiveDispersion (𝓕 : FreeSpace) (q m n Tperp Tpar Ω kx kz : ℝ) (ω : ℂ) : ℂ :=
  kx ^ 2 + kz ^ 2 + 𝓕.μ₀ * n * q ^ 2 / m * ∑' j : ℤ,
    (besselWeightTransverse (kx ^ 2 * Tperp / (m * Ω ^ 2)) j : ℂ) *
      parallelResonance m Tpar (Tperp / Tpar) kz ω (j * Ω)

/-- Ampère's law and Faraday's law require `k² E₁ = i ω μ₀ J` for the current density `J` along the
electric field `E₁` of a transverse wave, if the displacement current is neglected. With the current
of a bi-Maxwellian distribution the difference of the two sides is `E₁` times the dispersion
function. -/
lemma ampere_inductiveResponse (𝓕 : FreeSpace) (hΩ : Ω ≠ 0) (hm : 0 < m) (hperp : 0 < Tperp)
    (hpar : 0 < Tpar) (hω : 0 < ω.im) (h : IsHelicalResponse Ω kx kz ω
      (inductiveSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz ω E₁) f₁) :
    (kx ^ 2 + kz ^ 2) * E₁ - I * ω * 𝓕.μ₀ * (q * ∫ v, v.1.2 * f₁ v) =
      inductiveDispersion 𝓕 q m n Tperp Tpar Ω kx kz ω * E₁ := by
  have hω0 : ω ≠ 0 := fun h0 => hω.ne' (by rw [h0, zero_im])
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  rw [integral_inductiveResponse hΩ hm hperp hpar hω h, inductiveDispersion]
  generalize (∑' j : ℤ, _ : ℂ) = σ
  field_simp
  linear_combination (-(𝓕.μ₀ * q ^ 2 * n * σ * E₁) : ℂ) * I_sq

end Plasma
