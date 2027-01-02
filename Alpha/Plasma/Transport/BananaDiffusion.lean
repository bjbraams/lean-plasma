/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Transport.BananaRegime
public import Alpha.Plasma.Transport.BounceAveragedResponse
public import Alpha.Plasma.Transport.CircularTrappedFraction
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
/-!

# Diffusion in the banana regime

The particle flux of a torus at low collision frequency.

## i. Overview

In an axisymmetric torus the radial velocity of a guiding center is the derivative of
`X = I m v ξ / (q B)` along its orbit, where `I = R B_tor` and the radial coordinate is the poloidal
flux `ψ`. Here `ξ` is the cosine of the pitch angle, `v` the speed, and `m` and `q` are the mass and
the charge. A gradient `F'(v)` of the distribution function at constant energy gives the first-order
distribution `-X F' + σ g(λ)`, in which `g` follows from the bounce-averaged kinetic equation with
pitch-angle scattering. The particle flux through the surface is the average over the surface of
the friction,

`Γ = (I m / q) ⟨∫ 2 π v² (v ν / B) ∫ ξ f₁ dξ dv⟩`.

The result is

`Γ = -(I m / q)² (⟨B⁻²⟩ - (1 - f_t) / ⟨B²⟩) ∫ (4 π / 3) v⁴ ν F' dv`,

with the effective fraction `f_t` of trapped particles. For a Maxwellian with a density gradient and
a constant deflection frequency this is a diffusion. At large aspect ratio, `ε → 0`, for circular
surfaces the radial diffusion coefficient is `c / 2` times the estimate `q_s² ρ² ν / ε^(3/2)` of a
random walk, with the safety factor `q_s` and the thermal gyroradius `ρ`. The constant `c` is the
limit of `f_t / √ε`, with `1.43 ≤ c ≤ 1.47`.

The collision operator is that of the Lorentz model, which does not conserve the momentum of the
species. It describes the collisions of light particles with much heavier ones.

## ii. Key results

- `Plasma.bananaFlux` : The particle flux of a solution of the averaged equation.
- `Plasma.bananaFlux_eq` : Its value.
- `Plasma.maxwellian_eq_maxwellianSpeed` : The Maxwellian as a function of the speed.
- `Plasma.bananaFlux_maxwellian` : The diffusion of a Maxwellian.
- `Plasma.tendsto_bananaFluxDiffusivity_div_randomWalk` : The comparison with the estimate of a
  random walk.

## iii. Table of contents

- A. The particle flux
- B. A Maxwellian with a density gradient
- C. Large aspect ratio

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, on transport in the
  banana regime. [ref: helander_sigmar_2002]
* A. A. Galeev and R. Z. Sagdeev, Transport phenomena in a collisionless plasma in a toroidal
  magnetic system. [ref: galeev_sagdeev_1968]
-/

@[expose] public section

namespace Plasma

open Filter MeasureTheory Set Topology

variable {α : Type*} [MeasurableSpace α] {σ : Measure α} [IsProbabilityMeasure σ] {B : α → ℝ}
  {Bmin Bmax I m q : ℝ} {ν F' : ℝ → ℝ} {g : ℝ → ℝ → ℝ}

/-!

## A. The particle flux

-/

/-- The particle flux through a magnetic surface. The function `F' v` is the derivative of the
Maxwellian with respect to the poloidal flux at constant energy, `ν v` is the deflection frequency,
and `g v` is the part of the first-order distribution of the passing particles of the speed `v`
that does not vary on the surface. -/
noncomputable def bananaFlux (σ : Measure α) (B : α → ℝ) (Bmax I m q : ℝ) (ν F' : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) : ℝ :=
  I * m / q * ∫ v in Ioi (0 : ℝ), 2 * Real.pi * v ^ 2 * (v * ν v *
    ∫ x, passingMoment Bmax (-(I * m * v / q) * F' v) (B x) (g v) / B x ∂σ)

/-- The geometric factor `⟨B⁻²⟩ - (1 - f_t) / ⟨B²⟩` of the flux. -/
noncomputable def bananaGeometry (σ : Measure α) (B : α → ℝ) (Bmax : ℝ) : ℝ :=
  (∫ x, (B x ^ 2)⁻¹ ∂σ) - (1 - effectiveTrappedFraction σ B Bmax) / ∫ x, B x ^ 2 ∂σ

/-- The particle flux in the banana regime, if the averaged kinetic equation holds at every
speed. -/
lemma bananaFlux_eq (h : IsSurfaceFieldStrength B Bmin Bmax) (hν : ∀ v, 0 < v → ν v ≠ 0)
    (hg : ∀ v, 0 < v →
      IsBounceAveragedSolution σ B Bmax (ν v) (-(I * m * v / q) * F' v) 0 (g v)) :
    bananaFlux σ B Bmax I m q ν F' g = -(I * m / q) ^ 2 * bananaGeometry σ B Bmax *
      ∫ v in Ioi (0 : ℝ), 4 * Real.pi / 3 * v ^ 4 * ν v * F' v := by
  have he : ∫ v in Ioi (0 : ℝ), 2 * Real.pi * v ^ 2 * (v * ν v *
      ∫ x, passingMoment Bmax (-(I * m * v / q) * F' v) (B x) (g v) / B x ∂σ) =
        ∫ v in Ioi (0 : ℝ), -(I * m / q) * bananaGeometry σ B Bmax *
          (4 * Real.pi / 3 * v ^ 4 * ν v * F' v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
    have h1 (x : α) := (hg v hv).passingMoment_eq h (hν v hv) (h.field_pos x)
    simp only [h1, zero_div, sub_zero]
    rw [h.average_pitchMoment_div, bananaGeometry]
    ring
  rw [bananaFlux, he, integral_const_mul]
  ring

/-!

## B. A Maxwellian with a density gradient

-/

/-- The Maxwellian distribution as a function of the speed, with the density `n`, the mass `m` and
the temperature `T` in units of energy. -/
noncomputable def maxwellianSpeed (n m T v : ℝ) : ℝ :=
  n * √(m / (2 * Real.pi * T)) ^ 3 * Real.exp (-(m / (2 * T)) * v ^ 2)

open KineticTheory in
/-- The Maxwellian with the mean velocity `u` is this function of the speed relative to `u`. -/
lemma maxwellian_eq_maxwellianSpeed {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) (n : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    VelocityDistribution.maxwellian m kB T n u v = maxwellianSpeed n m (kB * T) ‖v - u‖ := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hπ := Real.pi_pos
  have hsq := thermalSpeed_sq hm kB T
  have hx : 0 ≤ (√Real.pi * thermalSpeed m kB T)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (thermalSpeed_nonneg m kB T))
  have h1 : m / (2 * Real.pi * (kB * T)) = (√Real.pi * thermalSpeed m kB T)⁻¹ ^ 2 := by
    rw [inv_pow, mul_pow, Real.sq_sqrt hπ.le, hsq]
    field_simp
  rw [VelocityDistribution.maxwellian_apply, maxwellianSpeed, h1, Real.sqrt_sq hx, hsq, inv_pow,
    ← div_eq_mul_inv]
  congr 2
  field_simp

/-- The fourth moment of a Gaussian function on the half line. -/
lemma integral_pow_four_mul_gaussian {β : ℝ} (hβ : 0 < β) :
    ∫ v in Ioi (0 : ℝ), v ^ 4 * Real.exp (-β * v ^ 2) = 3 / (8 * β ^ 2) * √(Real.pi / β) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := β) two_pos (by norm_num) hβ
  have hG : Real.Gamma ((4 + 1) / 2 : ℝ) = 3 / 4 * √Real.pi := by
    have h1 := Real.Gamma_add_one (s := 3 / 2) (by norm_num)
    have h2 := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
    rw [Real.Gamma_one_half_eq] at h2
    norm_num at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hβ2 : β ^ (-(4 + 1) / 2 : ℝ) = (β ^ 2)⁻¹ * (√β)⁻¹ := by
    rw [show (-(4 + 1) / 2 : ℝ) = -(2 : ℕ) + -(1 / 2) by norm_num, Real.rpow_add hβ,
      Real.rpow_neg hβ.le, Real.rpow_neg hβ.le, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have he : ∫ v in Ioi (0 : ℝ), v ^ 4 * Real.exp (-β * v ^ 2) =
      ∫ v in Ioi (0 : ℝ), v ^ (4 : ℝ) * Real.exp (-β * v ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    norm_cast
  rw [he, h, hG, hβ2, Real.sqrt_div Real.pi_pos.le]
  have := Real.sqrt_pos.mpr hβ
  field_simp
  ring

/-- The integral `∫ (4 π / 3) v⁴ F dv` of a Maxwellian, which is the mean value of `n v² / 3`. -/
lemma integral_maxwellianSpeed (n : ℝ) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    ∫ v in Ioi (0 : ℝ), 4 * Real.pi / 3 * v ^ 4 * maxwellianSpeed n m T v = n * T / m := by
  have hβ : 0 < m / (2 * T) := by positivity
  have he (v : ℝ) : 4 * Real.pi / 3 * v ^ 4 * maxwellianSpeed n m T v =
      4 * Real.pi / 3 * n * √(m / (2 * Real.pi * T)) ^ 3 *
        (v ^ 4 * Real.exp (-(m / (2 * T)) * v ^ 2)) := by
    rw [maxwellianSpeed]
    ring
  simp only [he]
  rw [integral_const_mul, integral_pow_four_mul_gaussian hβ]
  have h1 : √(m / (2 * Real.pi * T)) * √(Real.pi / (m / (2 * T))) = 1 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
    congr 1
    field_simp
  have h2 : √(m / (2 * Real.pi * T)) ^ 2 = m / (2 * Real.pi * T) := Real.sq_sqrt (by positivity)
  have hπ := Real.pi_pos
  calc _ = 4 * Real.pi / 3 * n * √(m / (2 * Real.pi * T)) ^ 2 * (3 / (8 * (m / (2 * T)) ^ 2)) *
        (√(m / (2 * Real.pi * T)) * √(Real.pi / (m / (2 * T)))) := by ring
    _ = _ := by
      rw [h1, h2]
      field_simp
      ring

/-- The diffusion coefficient of the banana regime in the poloidal flux as the radial coordinate,
for a constant deflection frequency `ν`. -/
noncomputable def bananaFluxDiffusivity (σ : Measure α) (B : α → ℝ) (Bmax I m q T ν : ℝ) : ℝ :=
  (I * m / q) ^ 2 * (ν * T / m) * bananaGeometry σ B Bmax

/-- A Maxwellian with the density gradient `n'` and a uniform temperature has the diffusive flux
`Γ = -D n'`. -/
lemma bananaFlux_maxwellian (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) {T : ℝ}
    (hT : 0 < T) {ν₀ : ℝ} (hν : ν₀ ≠ 0) (n' : ℝ) (hg : ∀ v, 0 < v →
      IsBounceAveragedSolution σ B Bmax ν₀ (-(I * m * v / q) * maxwellianSpeed n' m T v) 0 (g v)) :
    bananaFlux σ B Bmax I m q (fun _ => ν₀) (maxwellianSpeed n' m T) g =
      -bananaFluxDiffusivity σ B Bmax I m q T ν₀ * n' := by
  have h1 : ∫ v in Ioi (0 : ℝ), 4 * Real.pi / 3 * v ^ 4 * ν₀ * maxwellianSpeed n' m T v =
      ν₀ * (n' * T / m) := by
    rw [← integral_maxwellianSpeed n' hm hT, ← integral_const_mul]
    congr 1
    funext v
    ring
  rw [bananaFlux_eq h (fun _ _ => hν) hg, h1, bananaFluxDiffusivity]
  ring

/-!

## C. Large aspect ratio

-/

/-- The field strength `B₀ / (1 + ε cos θ)` on a circular magnetic surface. -/
lemma isSurfaceFieldStrength_circular {B₀ ε : ℝ} (hB : 0 < B₀) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    IsSurfaceFieldStrength (fun θ : ℝ => B₀ / (1 + ε * Real.cos θ)) (B₀ / (1 + ε))
      (B₀ / (1 - ε)) := by
  have hc1 (θ : ℝ) : 1 - ε ≤ 1 + ε * Real.cos θ := by
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0]
  have hc2 (θ : ℝ) : 1 + ε * Real.cos θ ≤ 1 + ε := by
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) h0]
  refine ⟨by fun_prop, by positivity, fun θ => ?_, IsGreatest.isLUB ⟨⟨Real.pi, ?_⟩, ?_⟩⟩
  · exact div_le_div_of_nonneg_left hB.le (by linarith [hc1 θ]) (hc2 θ)
  · simp [← sub_eq_add_neg]
  · rintro _ ⟨θ, rfl⟩
    exact div_le_div_of_nonneg_left hB.le (by linarith) (hc1 θ)

/-- The averages of `B²` and `B⁻²` on a circular surface differ from those of a uniform field by
terms of the order `ε`. -/
private lemma average_circular_mem {B₀ ε : ℝ} (hB : 0 < B₀) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    |B₀ ^ 2 * (∫ θ, ((B₀ / (1 + ε * Real.cos θ)) ^ 2)⁻¹ ∂circularSurfaceMeasure ε) - 1| ≤ 3 * ε ∧
      |B₀ ^ 2 / (∫ θ, (B₀ / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε) - 1| ≤ 3 * ε := by
  have hP := isProbabilityMeasure_circularSurfaceMeasure h0 h1.le
  have h := isSurfaceFieldStrength_circular hB h0 h1
  have i1 := h.integrable_sq (σ := circularSurfaceMeasure ε)
  have i2 := h.integrable_inv_sq (σ := circularSurfaceMeasure ε)
  have hpos := h.average_sq_pos (σ := circularSurfaceMeasure ε)
  have hB2 : 0 < B₀ ^ 2 := by positivity
  have he1 : 0 < 1 - ε := by linarith
  have l1 := integral_mono (μ := circularSurfaceMeasure ε) (integrable_const _) i1
    fun θ => pow_le_pow_left₀ h.pos.le (h.lower θ) 2
  have l2 := integral_mono (μ := circularSurfaceMeasure ε) i1 (integrable_const _)
    fun θ => pow_le_pow_left₀ (h.field_pos θ).le (h.upper θ) 2
  have l3 := integral_mono (μ := circularSurfaceMeasure ε) i2 (integrable_const _)
    fun θ => inv_anti₀ (pow_pos h.pos 2) (pow_le_pow_left₀ h.pos.le (h.lower θ) 2)
  have l4 := integral_mono (μ := circularSurfaceMeasure ε) (integrable_const _) i2
    fun θ => inv_anti₀ (pow_pos (h.field_pos θ) 2)
      (pow_le_pow_left₀ (h.field_pos θ).le (h.upper θ) 2)
  simp only [integral_const, probReal_univ, one_smul] at l1 l2 l3 l4
  set a := ∫ θ, ((B₀ / (1 + ε * Real.cos θ)) ^ 2)⁻¹ ∂circularSurfaceMeasure ε
  set b := ∫ θ, (B₀ / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε
  have e1 : B₀ ^ 2 * ((B₀ / (1 + ε)) ^ 2)⁻¹ = (1 + ε) ^ 2 := by field_simp
  have e2 : B₀ ^ 2 * ((B₀ / (1 - ε)) ^ 2)⁻¹ = (1 - ε) ^ 2 := by field_simp
  have u1 := mul_le_mul_of_nonneg_left l3 hB2.le
  have u2 := mul_le_mul_of_nonneg_left l4 hB2.le
  rw [e1] at u1
  rw [e2] at u2
  have u3 : B₀ ^ 2 / b ≤ (1 + ε) ^ 2 := by
    rw [← e1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) l1) hB2.le
  have u4 : (1 - ε) ^ 2 ≤ B₀ ^ 2 / b := by
    rw [← e2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos l2) hB2.le
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- At large aspect ratio the geometric factor of circular surfaces is `c √ε / B₀²`, with the
coefficient `c` of the effective trapped fraction. -/
lemma tendsto_bananaGeometry_circular {B₀ : ℝ} (hB : 0 < B₀) :
    Tendsto (fun ε => B₀ ^ 2 * bananaGeometry (circularSurfaceMeasure ε)
      (fun θ => B₀ / (1 + ε * Real.cos θ)) (B₀ / (1 - ε)) / √ε) (𝓝[>] 0)
      (𝓝 trappedFractionCoefficient) := by
  set f : ℝ → ℝ := fun ε => effectiveTrappedFraction (circularSurfaceMeasure ε)
    (fun θ => B₀ / (1 + ε * Real.cos θ)) (B₀ / (1 - ε)) with hf
  set a : ℝ → ℝ := fun ε => B₀ ^ 2 *
    (∫ θ, ((B₀ / (1 + ε * Real.cos θ)) ^ 2)⁻¹ ∂circularSurfaceMeasure ε) with ha
  set b : ℝ → ℝ := fun ε => B₀ ^ 2 /
    (∫ θ, (B₀ / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε) with hb
  have h1 : Tendsto (fun ε => f ε / √ε) (𝓝[>] 0) (𝓝 trappedFractionCoefficient) :=
    tendsto_effectiveTrappedFraction_circular hB
  have hs : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h2 := h1.mul hs
    rw [mul_zero] at h2
    refine h2.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hε).ne'
  have hsmall {c : ℝ → ℝ} (hc : ∀ ε : ℝ, 0 < ε → ε < 1 → |c ε - 1| ≤ 3 * ε) :
      Tendsto (fun ε => (c ε - 1) / √ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => 3 * √ε) (𝓝[>] 0) (𝓝 0) := by simpa using hs.const_mul 3
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have h3 := Real.sqrt_pos.mpr hε.1
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h3.le, div_le_iff₀ h3, mul_assoc,
      Real.mul_self_sqrt hε.1.le]
    exact hc ε hε.1 hε.2
  have ha0 := hsmall fun ε h0 h1 => (average_circular_mem hB h0.le h1).1
  have hb0 := hsmall fun ε h0 h1 => (average_circular_mem hB h0.le h1).2
  have hlim := (h1.add ha0).sub ((hf0.const_sub 1).mul hb0)
  simp only [add_zero, mul_zero, sub_zero] at hlim
  refine hlim.congr fun ε => ?_
  simp only [bananaGeometry, hf]
  ring

/-- The diffusion coefficient for circular surfaces of large aspect ratio. The radial coordinate is
the minor radius `r`, with `dψ/dr = ε R₀ B₀ / q_s` for the safety factor `q_s`, and the square of
the thermal gyroradius is `2 m T / (q B₀)²`. The coefficient depends on all parameters like the
estimate of a random walk. The ratio tends to `c / 2`, where `c` is the coefficient of `√ε` in the
effective trapped fraction. -/
lemma tendsto_bananaFluxDiffusivity_div_randomWalk {B₀ R₀ qs T ν₀ : ℝ} (hB : 0 < B₀)
    (hR : 0 < R₀) (hqs : qs ≠ 0) (hm : 0 < m) (hq : q ≠ 0) (hT : 0 < T) (hν : 0 < ν₀) :
    Tendsto (fun ε => bananaFluxDiffusivity (circularSurfaceMeasure ε)
        (fun θ => B₀ / (1 + ε * Real.cos θ)) (B₀ / (1 - ε)) (R₀ * B₀) m q T ν₀ /
          (ε * R₀ * B₀ / qs) ^ 2 /
      randomWalkDiffusivity (√ε) (bananaWidth ε qs √(2 * m * T / (q * B₀) ^ 2))
        (detrappingTime ε ν₀)⁻¹) (𝓝[>] 0) (𝓝 (trappedFractionCoefficient / 2)) := by
  refine ((tendsto_bananaGeometry_circular hB).div_const 2).congr'
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_)
  have hs := Real.sqrt_pos.mpr hε
  have hs2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  dsimp only
  rw [bananaDiffusivity_eq hε, Real.sq_sqrt (by positivity), bananaFluxDiffusivity]
  generalize bananaGeometry (circularSurfaceMeasure ε) (fun θ => B₀ / (1 + ε * Real.cos θ))
    (B₀ / (1 - ε)) = G
  field_simp
  rw [hs2]

end Plasma
