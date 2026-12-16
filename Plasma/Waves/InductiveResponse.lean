/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import ForMathlib.BesselWeightTransverse
public import Plasma.Waves.HelicalOrbitResponse
import ForMathlib.GaussianFourierMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The current induced by a transverse wave in a hot magnetized plasma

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

/-- The correlation of the velocity components along the `y` axis at the times zero and `t` in a
Maxwellian distribution, with the phase factor of a wave and with `b = k² T / (m Ω²)`. -/
lemma integral_maxwellianPlane_mul_correlation (hm : 0 < m) (hT : 0 < T) (hΩ : Ω ≠ 0) (k t : ℝ) :
    ∫ v : ℝ × ℝ, (maxwellianPlane n m T v : ℂ) * (v.2 * (gyrate Ω t v).2 : ℝ) *
        exp (I * (k * gyrationDisplacement Ω t v)) =
      n * (T / m) * (((Real.cos (Ω * t) + k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)) ^ 2) *
        Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℝ) : ℂ) := by
  have hβ : 0 < m / (2 * T) := by positivity
  set β := m / (2 * T) with hβd
  set a : ℝ := k * Real.sin (Ω * t) / Ω with ha
  set c : ℝ := k * (1 - Real.cos (Ω * t)) / Ω with hc
  let g (r x : ℝ) : ℂ := exp (I * r * x) * (Real.exp (-β * x ^ 2) : ℂ)
  have he (v : ℝ × ℝ) : (maxwellianPlane n m T v : ℂ) * (v.2 * (gyrate Ω t v).2 : ℝ) *
      exp (I * (k * gyrationDisplacement Ω t v)) = (n * (m / (2 * Real.pi * T)) : ℂ) *
        (Real.cos (Ω * t) * (g a v.1 * ((v.2 : ℂ) ^ 2 * g c v.2)) -
          Real.sin (Ω * t) * ((v.1 * g a v.1) * (v.2 * g c v.2))) := by
    simp only [g]
    rw [maxwellianPlane_eq_mul, cexp_gyrationDisplacement hΩ, ← ha, ← hc, ← hβd, gyrate]
    push_cast
    ring
  simp only [he]
  have i1 : Integrable fun v : ℝ × ℝ => g a v.1 * ((v.2 : ℂ) ^ 2 * g c v.2) :=
    (integrable_cexp_mul_gaussian hβ a).mul_prod (integrable_sq_mul_cexp_mul_gaussian hβ c)
  have i2 : Integrable fun v : ℝ × ℝ => (v.1 * g a v.1) * (v.2 * g c v.2) :=
    (integrable_mul_cexp_mul_gaussian hβ a).mul_prod (integrable_mul_cexp_mul_gaussian hβ c)
  have p1 : ∫ v : ℝ × ℝ, g a v.1 * ((v.2 : ℂ) ^ 2 * g c v.2) = _ :=
    integral_prod_mul (μ := volume) (ν := volume) (g a) (fun x : ℝ => (x : ℂ) ^ 2 * g c x)
  have p2 : ∫ v : ℝ × ℝ, (v.1 * g a v.1) * (v.2 * g c v.2) = _ :=
    integral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => x * g a x)
      (fun x : ℝ => x * g c x)
  rw [integral_const_mul, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, p1, p2]
  simp only [g]
  rw [integral_cexp_mul_gaussian hβ, integral_sq_mul_cexp_mul_gaussian hβ,
    integral_mul_cexp_mul_gaussian hβ, integral_mul_cexp_mul_gaussian hβ]
  have hgg := congrArg ((↑) : ℝ → ℂ) (gaussian_mul_gaussian_gyration hm hT hΩ k t)
  rw [← hβd, ← ha, ← hc, ofReal_mul] at hgg
  -- The geometry of the gyration.
  have hgeo : c * Real.cos (Ω * t) - a * Real.sin (Ω * t) = -c := by
    rw [ha, hc]
    field_simp
    linear_combination (-k) * Real.sin_sq_add_cos_sq (Ω * t)
  have hb : c ^ 2 * (T / m) = k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)) ^ 2 := by
    rw [hc]
    field_simp
  have hgeo' := congrArg ((↑) : ℝ → ℂ) hgeo
  have hb' := congrArg ((↑) : ℝ → ℂ) hb
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hβC : (β : ℂ) = m / (2 * T) := by rw [hβd]; push_cast; rfl
  have hn : (n * (m / (2 * Real.pi * T)) : ℂ) * (2 * Real.pi * T / m) = n := by field_simp
  rw [ofReal_mul (_ + _)]
  rw [ofReal_add, ← hb']
  have hEE := hgg
  rw [ofReal_mul (2 * Real.pi * T / m)] at hEE
  generalize ((Real.exp (-(k ^ 2 * T / (m * Ω ^ 2) * (1 - Real.cos (Ω * t)))) : ℝ) : ℂ) = X
    at hEE ⊢
  generalize ((√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) : ℂ) = J₁ at hEE ⊢
  generalize ((√(Real.pi / β) * Real.exp (-c ^ 2 / (4 * β)) : ℝ) : ℂ) = J₂ at hEE ⊢
  push_cast at hgeo' hEE ⊢
  generalize Complex.cos (Ω * t) = C at hgeo' ⊢
  generalize Complex.sin (Ω * t) = D at hgeo' ⊢
  have hβ1 : (1 / (2 * β) : ℂ) = T / m := by rw [hβC]; field_simp
  have hβ2 : (c ^ 2 / (4 * β ^ 2) : ℂ) = c ^ 2 * (T / m) ^ 2 := by rw [hβC]; field_simp; ring
  have hβ3 (r : ℂ) : I * r / (2 * β) = I * r * (T / m) := by rw [hβC]; field_simp
  rw [hβ1, hβ2, hβ3, hβ3]
  calc _ = (n * (m / (2 * Real.pi * T)) : ℂ) * (J₁ * J₂) * ((T / m) * C -
        (T / m) ^ 2 * c * (c * C - a * D)) := by
        linear_combination (-(n * (m / (2 * Real.pi * T)) : ℂ) * D * a * c * (T / m) ^ 2 *
          J₁ * J₂) * I_sq
    _ = (n * (m / (2 * Real.pi * T)) * (2 * Real.pi * T / m) : ℂ) * X * ((T / m) * C +
        (T / m) ^ 2 * c ^ 2) := by
        rw [hgeo', hEE]
        ring
    _ = _ := by
        rw [hn]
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

/-- The linear factor in the source is integrable with the Maxwellian distribution of the velocity
along the magnetic field. -/
lemma integrable_maxwellianLine_mul_linear (hm : 0 < m) (hT : 0 < T) (ω : ℂ) (a : ℝ) :
    Integrable fun u : ℝ => (maxwellianLine m T u : ℂ) * (ω + (a * u : ℝ)) := by
  refine integrable_maxwellianLine_mul hm hT (by fun_prop) (C := ‖ω‖ + |a|) (N := 1) fun u => ?_
  rw [pow_one]
  have h1 : ‖((a * u : ℝ) : ℂ)‖ = |a| * |u| := by rw [norm_real, Real.norm_eq_abs, abs_mul]
  have h2 := norm_add_le ω ((a * u : ℝ) : ℂ)
  nlinarith [norm_nonneg ω, abs_nonneg a, abs_nonneg u, mul_nonneg (norm_nonneg ω) (abs_nonneg u)]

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
      have h1 : I * (kx * gyrationDisplacement Ω t v) =
          ((kx * gyrationDisplacement Ω t v : ℝ) : ℂ) * I := by push_cast; ring
      simp only [F]
      rw [h1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        (abs_nonneg _)
      simp only [gyrate]
      calc _ ≤ |v.2 * Real.cos (Ω * t)| + |v.1 * Real.sin (Ω * t)| := abs_sub _ _
        _ ≤ |v.2| * 1 + |v.1| * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = _ := by ring)
    (integrable_maxwellianLine_mul_linear hm hpar ω _) hGc
    (by
      simp only [norm_mul, norm_real]
      exact (summable_besselWeightTransverse b).norm.mul_left _)
    (fun t => by
      simp only [F, integral_maxwellianPlane_mul_correlation hm hperp hΩ]
      simpa only [mul_assoc] using (hasSum_besselWeightTransverse_mul_cexp b (Ω * t)).mul_left
        (n * (Tperp / m) : ℂ))
  have hsrc : Continuous
      (inductiveSource q m (magnetizedMaxwellian n m Tperp Tpar) kx kz ω E₁) := by
    have hcf : Continuous (magnetizedMaxwellian n m Tperp Tpar) :=
      ((continuous_maxwellianPlane n m Tperp).comp continuous_fst).mul
        ((continuous_maxwellianLine m Tpar).comp continuous_snd)
    simp only [funext (inductiveSource_magnetizedMaxwellian (q := q) (n := n) (kx := kx)
      (kz := kz) (E₁ := E₁) hm.ne' hperp.ne' hpar.ne' hω0)]
    fun_prop
  have hgc (v : (ℝ × ℝ) × ℝ) : Continuous fun t => helix Ω t v := by
    unfold helix gyrate
    fun_prop
  have he (v : (ℝ × ℝ) × ℝ) : v.1.2 * f₁ v = q * E₁ / (Tperp * ω) *
      ∫ t in Iic (0 : ℝ), F v.1 t * G v.2 * exp (I * ((kz * v.2 : ℝ) - ω) * t) := by
    rw [h.eq_integral hΩ hω (fun v => hsrc.comp (hgc v)) v, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [inductiveSource_magnetizedMaxwellian hm.ne' hperp.ne' hpar.ne' hω0]
    simp only [F, G, magnetizedMaxwellian, helicalPhase, helix, maxwellianPlane_gyrate_eq]
    have h1 : exp (I * (kx * gyrationDisplacement Ω t v.1 + kz * v.2 * t - ω * t)) =
        exp (I * (kx * gyrationDisplacement Ω t v.1)) * exp (I * ((kz * v.2 : ℝ) - ω) * t) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, ← hA]
    push_cast
    ring
  simp only [he]
  rw [integral_const_mul, hmain.2, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hR : ∫ u, G u * (I / (ω - (j * Ω + kz * u : ℝ))) =
      I * parallelResonance m Tpar A kz ω (j * Ω) := by
    rw [parallelResonance, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [G]
    rw [show (ω - (j * Ω + kz * u : ℝ) : ℂ) = ω - (j * Ω : ℝ) - kz * u by push_cast; ring]
    push_cast
    ring
  rw [hR]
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
