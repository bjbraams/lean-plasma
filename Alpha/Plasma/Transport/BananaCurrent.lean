/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Transport.BananaDiffusion
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The parallel current in the banana regime

The current of passing particles that gradients and an electric field drive.

## i. Overview

The bounce-averaged kinetic equation determines the current along the magnetic field that gradients
and an electric field drive in an axisymmetric torus. This module treats a light species with the
charge `q`, the mass `m`, the density `n` and the temperature `T`, for example electrons. The
particles collide with heavy particles at rest with the deflection frequency `ν₂(v)` and with each
other with the frequency `ν₁(v)`. The collisions with each other are described by

`C₁(f₁) = ν₁ L(f₁) + ν₁ (m v ξ / T) U F`,

where `L` is the operator of pitch-angle scattering and `F` the Maxwellian. The second term restores
the momentum, and the velocity `U` follows from the condition that the collisions of the particles
with each other conserve the parallel momentum.

The thermodynamic forces are `A₁ = p' / p + q Φ' / T` and `A₂ = T' / T`, where the prime is the
derivative with respect to the poloidal flux, and the average `⟨E B⟩` of the parallel electric
field. With the mean value `{h}` of a function of the speed with the weight `v² F`, with
`ν = ν₁ + ν₂` and the effective trapped fraction `f`, the current is

`⟨J B⟩ = σ ⟨E B⟩ - f I p L₁ A₁ - f I p L₂ A₂`, with
`L₁ = 1 + (1 - f) {ν₁ / ν} {ν₁} / D`, `L₂ = (1 - f) {ν₁ / ν} {ν₁ y} / D` and
`σ = (1 - f) (n q² / m) ({1 / ν} + (1 - f) {ν₁ / ν}² / D)`,

where `D = {ν₁} - (1 - f) {ν₁² / ν}` and `y = m v² / (2 T) - 5 / 2`. The quantity `D` is positive,
so that the system has one solution. Without collisions of the particles with each other the
bootstrap current is `-f I p A₁`, as in the fluid model of `Plasma.IsElectronMomentumBalance`.

The model neglects the diffusion in energy and the parallel flow of the heavy particles.

## ii. Key results

- `Plasma.IsSurfaceFieldStrength.effectiveTrappedFraction_mem` : The effective trapped fraction is
  between zero and one.
- `Plasma.IsBananaSystem` : The averaged equations with the restoring of momentum.
- `Plasma.IsBananaSystem.current_eq` : The current in terms of the forces.
- `Plasma.exists_isBananaSystem`, `Plasma.IsBananaSystem.unique` : Existence and uniqueness.
- `Plasma.IsBananaSystem.current_eq_of_lorentz` : The limit of collisions with heavy particles only.

## iii. Table of contents

- A. Bounds for the effective trapped fraction
- B. Averages over the speed
- C. The system of averaged equations
- D. The parallel current

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, on the bootstrap
  current. [ref: helander_sigmar_2002]
* S. P. Hirshman and D. J. Sigmar, Neoclassical transport of impurities in tokamak plasmas.
  [ref: hirshman_sigmar_1981]
-/

@[expose] public section

namespace Plasma

open Filter MeasureTheory Set Topology

variable {α : Type*} [MeasurableSpace α] {σ : Measure α} [IsProbabilityMeasure σ] {B : α → ℝ}
  {Bmin Bmax : ℝ}

/-!

## A. Bounds for the effective trapped fraction

-/

/-- A uniform field strength. -/
lemma isSurfaceFieldStrength_const {b : ℝ} (hb : 0 < b) :
    IsSurfaceFieldStrength (fun _ : Unit => b) b b :=
  ⟨measurable_const, hb, fun _ => le_rfl, by simp [Set.range_const]⟩

/-- An integral over the passing particles at a point with the field strength `b`. -/
private lemma integral_div_sqrt_le {b : ℝ} (hb : 0 < b) (hbm : b ≤ Bmax)
    (hi : IntervalIntegrable (fun l => l / √(1 - l * b)) volume 0 (1 / Bmax)) :
    ∫ l in (0 : ℝ)..1 / Bmax, l / √(1 - l * b) ≤ 4 / 3 / b ^ 2 := by
  have hB : 0 < Bmax := hb.trans_le hbm
  have hc : 0 < 1 / Bmax := by positivity
  have hpos (l : ℝ) (hl : l ∈ Ioo 0 (1 / Bmax)) : 0 < 1 - l * b := by
    have h1 := passing_pos hl
    nlinarith [hl.1]
  have hd (l : ℝ) (hl : l ∈ Ioo 0 (1 / Bmax)) :
      HasDerivAt (fun l => -(2 / (3 * b ^ 2)) * (√(1 - l * b) * (2 + l * b)))
        (l / √(1 - l * b)) l := by
    have h1 : HasDerivAt (fun l => 1 - l * b) (-(1 * b)) l :=
      ((hasDerivAt_id l).mul_const b).const_sub 1
    have h2 : HasDerivAt (fun l => 2 + l * b) (1 * b) l :=
      ((hasDerivAt_id l).mul_const b).const_add 2
    refine (((h1.sqrt (hpos l hl).ne').fun_mul h2).const_mul _).congr_deriv ?_
    have h3 := Real.sqrt_pos.mpr (hpos l hl)
    have h4 := Real.sq_sqrt (hpos l hl).le
    generalize √(1 - l * b) = r at h3 h4 ⊢
    field_simp
    linear_combination (-2) * h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le (by fun_prop) hd hi]
  have h1 : 0 ≤ 2 / (3 * b ^ 2) * (√(1 - 1 / Bmax * b) * (2 + 1 / Bmax * b)) := by positivity
  have h2 : -(2 / (3 * b ^ 2)) * (√(1 - 0 * b) * (2 + 0 * b)) = -(4 / 3 / b ^ 2) := by
    rw [zero_mul, sub_zero, Real.sqrt_one]
    field_simp
    ring
  rw [h2]
  linarith

/-- The function `λ / √(1 - λ B_max)` is integrable over the passing region. -/
private lemma integrableOn_div_sqrt_max (hB : 0 < Bmax) :
    IntegrableOn (fun l => l / √(1 - l * Bmax)) (Ioo 0 (1 / Bmax)) := by
  have h1 := ((isSurfaceFieldStrength_const hB).intervalIntegrable_inv_average
    (σ := Measure.dirac ())).continuousOn_mul (g := fun l => l) continuousOn_id
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at h1
  refine h1.congr_fun (fun l _ => ?_) measurableSet_Ioo
  simp [div_eq_mul_inv]

/-- For passing particles `λ / √(1 - λ B)` is largest at the maximum of the field strength. -/
private lemma IsSurfaceFieldStrength.div_sqrt_le (h : IsSurfaceFieldStrength B Bmin Bmax) {l : ℝ}
    (hl : l ∈ Ioo 0 (1 / Bmax)) (x : α) : l / √(1 - l * B x) ≤ l / √(1 - l * Bmax) :=
  div_le_div_of_nonneg_left hl.1.le (Real.sqrt_pos.mpr (passing_pos hl))
    (Real.sqrt_le_sqrt (h.one_sub_le hl.1.le x))

/-- The weight `(B² / N)²` is at most its value at the maximum of the field strength. -/
private lemma IsSurfaceFieldStrength.weight_le (h : IsSurfaceFieldStrength B Bmin Bmax) {N : ℝ}
    (hN : 0 < N) (x : α) : (B x ^ 2 / N) ^ 2 ≤ (Bmax ^ 2 / N) ^ 2 := by
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (h.field_pos x).le (h.upper x) 2) hN.le

/-- The weighted function `(B² / N)² λ / √(1 - λ B)` is integrable over the product of the passing
region and the surface. -/
private lemma IsSurfaceFieldStrength.integrable_weight_mul_div_sqrt
    (h : IsSurfaceFieldStrength B Bmin Bmax) {N : ℝ} (hN : 0 < N) :
    Integrable (Function.uncurry fun l x => (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x)))
      ((volume.restrict (Ioo 0 (1 / Bmax))).prod σ) := by
  have hmeasB := h.measurable
  have h1 : Integrable (fun z : ℝ × α => (Bmax ^ 2 / N) ^ 2 * (z.1 / √(1 - z.1 * Bmax)))
      ((volume.restrict (Ioo 0 (1 / Bmax))).prod σ) :=
    (Integrable.comp_fst (ν := σ) (integrableOn_div_sqrt_max (h.max_pos (σ := σ)))).const_mul _
  refine h1.mono' ?_ ?_
  · have : Measurable fun z : ℝ × α =>
        (B z.2 ^ 2 / N) ^ 2 * (z.1 / √(1 - z.1 * B z.2)) := by fun_prop
    exact this.aestronglyMeasurable
  · have h2 : ∀ᵐ z ∂((volume.restrict (Ioo 0 (1 / Bmax))).prod σ), z.1 ∈ Ioo 0 (1 / Bmax) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h2] with z hz
    have hz0 : 0 ≤ z.1 := hz.1.le
    rw [Function.uncurry, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (h.weight_le hN z.2) (h.div_sqrt_le hz z.2) (by positivity) (by positivity)

/-- The inequality of Cauchy and Schwarz with the weight `B² / ⟨B²⟩`. It bounds
`1 / ⟨√(1 - λ B)⟩` by the average of `(B² / ⟨B²⟩)² / √(1 - λ B)`. -/
private lemma IsSurfaceFieldStrength.div_average_sqrt_le
    (h : IsSurfaceFieldStrength B Bmin Bmax) {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    l / ∫ x, √(1 - l * B x) ∂σ ≤
      ∫ x, (B x ^ 2 / ∫ x, B x ^ 2 ∂σ) ^ 2 * (l / √(1 - l * B x)) ∂σ := by
  have hB2 := h.average_sq_pos (σ := σ)
  have hmeasB := h.measurable
  have hl0 : 0 ≤ l := hl.1.le
  set N := ∫ x, B x ^ 2 ∂σ with hN
  set M := ∫ x, √(1 - l * B x) ∂σ with hM
  have hM0 : 0 < M := h.average_pos hl
  have i1 : Integrable (fun x => (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x))) σ := by
    refine IsSurfaceFieldStrength.integrable_of_le _ (by fun_prop)
      (C := (Bmax ^ 2 / N) ^ 2 * (l / √(1 - l * Bmax))) fun x => ?_
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (h.weight_le hB2 x) (h.div_sqrt_le hl x) (by positivity) (by positivity)
  have i2 : Integrable (fun x => 2 * l / M / N * B x ^ 2 - l / M ^ 2 * √(1 - l * B x)) σ :=
    (h.integrable_sq.const_mul _).sub ((h.integrable_sqrt hl0).const_mul _)
  have h1 := integral_mono i2 i1 fun x => ?_
  · rw [integral_sub (h.integrable_sq.const_mul _) ((h.integrable_sqrt hl0).const_mul _),
      integral_const_mul, integral_const_mul, ← hN, ← hM] at h1
    refine le_trans (le_of_eq ?_) h1
    field_simp
    ring
  · have h2 : 0 < √(1 - l * B x) :=
      Real.sqrt_pos.mpr ((passing_pos hl).trans_le (h.one_sub_le hl0 x))
    dsimp only
    rw [← sub_nonneg]
    have h3 : (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x)) -
        (2 * l / M / N * B x ^ 2 - l / M ^ 2 * √(1 - l * B x)) =
          l / √(1 - l * B x) * (B x ^ 2 / N - √(1 - l * B x) / M) ^ 2 := by
      generalize √(1 - l * B x) = r at h2 ⊢
      field_simp
      ring
    rw [h3]
    positivity

/-- The integral of the weighted function `(B² / N)² λ / √(1 - λ B)` over the passing region. -/
private lemma IsSurfaceFieldStrength.setIntegral_weight_mul_div_sqrt_le
    (h : IsSurfaceFieldStrength B Bmin Bmax) {N : ℝ} (hN : 0 < N) (x : α) :
    ∫ l in Ioo (0 : ℝ) (1 / Bmax), (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x)) ≤
      4 / 3 / N ^ 2 * B x ^ 2 := by
  have hBx := h.field_pos x
  have hB : 0 < Bmax := hBx.trans_le (h.upper x)
  have hc : 0 ≤ 1 / Bmax := by positivity
  have hi : IntervalIntegrable (fun l => l / √(1 - l * B x)) volume 0 (1 / Bmax) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc]
    refine Integrable.mono' (integrableOn_div_sqrt_max hB) ?_ ?_
    · exact (by fun_prop : Measurable fun l => l / √(1 - l * B x)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      rw [Real.norm_of_nonneg (div_nonneg hl.1.le (Real.sqrt_nonneg _))]
      exact h.div_sqrt_le hl x
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
  refine (mul_le_mul_of_nonneg_left (integral_div_sqrt_le hBx (h.upper x) hi)
    (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The integral in the effective fraction of passing particles is at most its value for a uniform
field with the same average of `B²`. -/
private lemma IsSurfaceFieldStrength.integral_div_average_sqrt_le
    (h : IsSurfaceFieldStrength B Bmin Bmax) :
    ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ ≤ 4 / 3 / ∫ x, B x ^ 2 ∂σ := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 ≤ 1 / Bmax := by positivity
  have hB2 := h.average_sq_pos (σ := σ)
  have hprod := h.integrable_weight_mul_div_sqrt (σ := σ) hB2
  set N := ∫ x, B x ^ 2 ∂σ with hN
  have hQi : IntegrableOn (fun l => l / ∫ x, √(1 - l * B x) ∂σ) (Ioo 0 (1 / Bmax)) := by
    have h2 := (h.intervalIntegrable_inv_average (σ := σ)).continuousOn_mul
      (g := fun l => l) continuousOn_id
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hc] at h2
  rw [intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo]
  calc ∫ l in Ioo (0 : ℝ) (1 / Bmax), l / ∫ x, √(1 - l * B x) ∂σ
      ≤ ∫ l in Ioo (0 : ℝ) (1 / Bmax), ∫ x, (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x)) ∂σ :=
        setIntegral_mono_on hQi hprod.integral_prod_left measurableSet_Ioo
          fun l hl => h.div_average_sqrt_le hl
    _ = ∫ x, (∫ l in Ioo (0 : ℝ) (1 / Bmax),
          (B x ^ 2 / N) ^ 2 * (l / √(1 - l * B x))) ∂σ :=
        integral_integral_swap hprod
    _ ≤ ∫ x, 4 / 3 / N ^ 2 * B x ^ 2 ∂σ :=
        integral_mono hprod.integral_prod_right (h.integrable_sq.const_mul _)
          (h.setIntegral_weight_mul_div_sqrt_le hB2)
    _ = 4 / 3 / N := by
        rw [integral_const_mul, ← hN]
        field_simp

/-- The effective fraction of trapped particles is between zero and one for every variation of the
field strength. The lower bound is a consequence of the inequality of Cauchy and Schwarz. -/
lemma IsSurfaceFieldStrength.effectiveTrappedFraction_mem
    (h : IsSurfaceFieldStrength B Bmin Bmax) : effectiveTrappedFraction σ B Bmax ∈ Icc 0 1 := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  have hB2 := h.average_sq_pos (σ := σ)
  have hQ := h.integral_div_average_sqrt_le (σ := σ)
  have hQ0 : 0 ≤ ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ :=
    intervalIntegral.integral_nonneg hc.le fun l hl =>
      div_nonneg hl.1 (integral_nonneg fun x => Real.sqrt_nonneg _)
  rw [effectiveTrappedFraction]
  set N := ∫ x, B x ^ 2 ∂σ
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 3 / 4 * N)
    have h2 : 3 / 4 * N * (4 / 3 / N) = 1 := by field_simp
    linarith
  · linarith [mul_nonneg (by positivity : 0 ≤ 3 / 4 * N) hQ0]

/-!

## B. Averages over the speed

-/

variable {n m T q I : ℝ}

/-- The weight `(4 π / 3) (m / T) v⁴ F / n` for averages over the speed, with the Maxwellian
`F`. -/
noncomputable def speedWeight (m T v : ℝ) : ℝ :=
  4 * Real.pi / 3 * v ^ 4 * maxwellianSpeed 1 m T v * (m / T)

/-- The average `{h}` over the speed with the weight `v² F` in the velocity space. -/
noncomputable def speedMeasure (m T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun v => ENNReal.ofReal (speedWeight m T v)

/-- The weight is nonnegative. -/
lemma speedWeight_nonneg (hm : 0 < m) (hT : 0 < T) (v : ℝ) : 0 ≤ speedWeight m T v := by
  rw [speedWeight, maxwellianSpeed]
  positivity

/-- The weight is a measurable function. -/
lemma measurable_speedWeight (m T : ℝ) : Measurable (speedWeight m T) := by
  unfold speedWeight maxwellianSpeed
  fun_prop

/-- The average over the speed as an integral. -/
lemma integral_speedMeasure (hm : 0 < m) (hT : 0 < T) (f : ℝ → ℝ) :
    ∫ v, f v ∂speedMeasure m T = ∫ v in Ioi (0 : ℝ), speedWeight m T v * f v := by
  rw [speedMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_speedWeight m T).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (speedWeight_nonneg hm hT _), smul_eq_mul]

/-- Even moments of a Gaussian function are integrable. -/
private lemma integrable_pow_mul_gaussian {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Integrable fun v : ℝ => v ^ k * Real.exp (-β * v ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hβ (s := k) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)
  simpa only [Real.rpow_natCast] using h

/-- The speed has positive values for the average. -/
lemma ae_speedMeasure_pos (m T : ℝ) : ∀ᵐ v ∂speedMeasure m T, 0 < v :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The average over the speed is normalized. -/
lemma isProbabilityMeasure_speedMeasure (hm : 0 < m) (hT : 0 < T) :
    IsProbabilityMeasure (speedMeasure m T) := by
  have hβ : 0 < m / (2 * T) := by positivity
  have hi : Integrable (speedWeight m T) (volume.restrict (Ioi 0)) := by
    refine (((integrable_pow_mul_gaussian hβ 4).const_mul
      (4 * Real.pi / 3 * √(m / (2 * Real.pi * T)) ^ 3 * (m / T))).congr
        (.of_forall fun v => ?_)).integrableOn
    simp only [speedWeight, maxwellianSpeed]
    ring
  constructor
  rw [speedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun v => speedWeight_nonneg hm hT v)]
  simp only [speedWeight]
  rw [integral_mul_const, integral_maxwellianSpeed 1 hm hT]
  have : 1 * T / m * (m / T) = 1 := by field_simp
  rw [this, ENNReal.ofReal_one]

/-- The square of the speed has an average. -/
lemma integrable_sq_speedMeasure (hm : 0 < m) (hT : 0 < T) :
    Integrable (fun v => v ^ 2) (speedMeasure m T) := by
  have hβ : 0 < m / (2 * T) := by positivity
  rw [speedMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_speedWeight m T).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (speedWeight_nonneg hm hT _), smul_eq_mul]
  refine (((integrable_pow_mul_gaussian hβ 6).const_mul
    (4 * Real.pi / 3 * √(m / (2 * Real.pi * T)) ^ 3 * (m / T))).congr
      (.of_forall fun v => ?_)).integrableOn
  simp only [speedWeight, maxwellianSpeed]
  ring

/-- The deviation `m v² / (2 T) - 5 / 2` of the energy in units of the temperature from its
average. -/
noncomputable def energyDeviation (m T v : ℝ) : ℝ := m * v ^ 2 / (2 * T) - 5 / 2

/-- The sixth moment of a Gaussian function on the half line in terms of the fourth moment. -/
private lemma integral_pow_six_mul_gaussian {β : ℝ} (hβ : 0 < β) :
    ∫ v in Ioi (0 : ℝ), v ^ 6 * Real.exp (-β * v ^ 2) =
      5 / (2 * β) * ∫ v in Ioi (0 : ℝ), v ^ 4 * Real.exp (-β * v ^ 2) := by
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => v ^ 5 * Real.exp (-β * v ^ 2))
      (5 * (v ^ 4 * Real.exp (-β * v ^ 2)) - 2 * β * (v ^ 6 * Real.exp (-β * v ^ 2))) v := by
    have h1 := (hasDerivAt_pow 5 v).fun_mul (((hasDerivAt_pow 2 v).const_mul (-β)).exp)
    refine h1.congr_deriv ?_
    norm_num
    ring
  have i4 := integrable_pow_mul_gaussian hβ 4
  have i5 := integrable_pow_mul_gaussian hβ 5
  have i6 := integrable_pow_mul_gaussian hβ 6
  have i := (i4.const_mul 5).sub (i6.const_mul (2 * β))
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun v _ => hd v) i.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun v _ => hd v) i.integrableOn
      i5.integrableOn)
  rw [integral_sub (i4.const_mul 5).integrableOn (i6.const_mul (2 * β)).integrableOn,
    integral_const_mul, integral_const_mul] at h1
  have h2 : (0 : ℝ) ^ 5 * Real.exp (-β * 0 ^ 2) = 0 := by simp
  rw [h2, sub_zero] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- The average of the deviation of the energy is zero. -/
lemma integral_energyDeviation (hm : 0 < m) (hT : 0 < T) :
    ∫ v, energyDeviation m T v ∂speedMeasure m T = 0 := by
  have hβ : 0 < m / (2 * T) := by positivity
  rw [integral_speedMeasure hm hT]
  set c := 4 * Real.pi / 3 * √(m / (2 * Real.pi * T)) ^ 3 * (m / T)
  have he (v : ℝ) : speedWeight m T v * energyDeviation m T v =
      c * (m / (2 * T)) * (v ^ 6 * Real.exp (-(m / (2 * T)) * v ^ 2)) -
        c * (5 / 2) * (v ^ 4 * Real.exp (-(m / (2 * T)) * v ^ 2)) := by
    simp only [speedWeight, maxwellianSpeed, energyDeviation, c]
    ring
  simp only [he]
  rw [integral_sub ((integrable_pow_mul_gaussian hβ 6).const_mul _).integrableOn
    ((integrable_pow_mul_gaussian hβ 4).const_mul _).integrableOn, integral_const_mul,
    integral_const_mul, integral_pow_six_mul_gaussian hβ]
  field_simp
  ring

/-!

## C. The system of averaged equations

-/

variable {ν₁ ν₂ : ℝ → ℝ} {A₁ A₂ E W : ℝ} {g : ℝ → ℝ → ℝ}

/-- The collision frequencies `ν₁` of the particles with each other and `ν₂` with heavy particles
are positive and have the averages that the parallel current contains. -/
structure IsCollisionFrequency (m T : ℝ) (ν₁ ν₂ : ℝ → ℝ) : Prop where
  /-- The frequency `ν₁` is measurable. -/
  measurable₁ : Measurable ν₁
  /-- The frequency `ν₂` is measurable. -/
  measurable₂ : Measurable ν₂
  /-- The frequency `ν₁` is not negative. -/
  nonneg₁ : ∀ v, 0 < v → 0 ≤ ν₁ v
  /-- The frequency `ν₂` is positive. -/
  pos₂ : ∀ v, 0 < v → 0 < ν₂ v
  /-- The frequency `ν₁` is integrable over the Maxwellian distribution of speeds. -/
  integrable : Integrable ν₁ (speedMeasure m T)
  /-- The function `ν₁ v²` is integrable over the Maxwellian distribution of speeds. -/
  integrable_mul_sq : Integrable (fun v => ν₁ v * v ^ 2) (speedMeasure m T)
  /-- The function `1 / (ν₁ + ν₂)` is integrable over the Maxwellian distribution of speeds. -/
  integrable_inv : Integrable (fun v => (ν₁ v + ν₂ v)⁻¹) (speedMeasure m T)

/-- The coefficient of `ξ / B` in the first-order distribution function that the gradients
`A₁ = p' / p + q Φ' / T` and `A₂ = T' / T` cause, for the density `n`, the mass `m`, the charge `q`,
the temperature `T` and `I = R B_tor`. -/
noncomputable def gradientDrive (I n m q T A₁ A₂ v : ℝ) : ℝ :=
  -(I * m * v / q) * ((A₁ + A₂ * energyDeviation m T v) * maxwellianSpeed n m T v)

/-- The average of the sources proportional to `ξ`. These are the force of the electric field with
the average `E = ⟨E B⟩` and the term that restores the momentum in the collisions of the particles
with each other, with the average `W = ⟨U B⟩`. -/
noncomputable def parallelDrive (n m q T E W : ℝ) (ν₁ : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * maxwellianSpeed n m T v / T * (q * E + m * ν₁ v * W)

/-- The average over a magnetic surface of `B ∫ v ξ h f₁ d³v` for a function `h` of the speed. -/
noncomputable def parallelMoment (σ : Measure α) (B : α → ℝ) (Bmax : ℝ) (K h : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), 2 * Real.pi * v ^ 2 * (v * h v *
    ∫ x, B x * passingMoment Bmax (K v) (B x) (g v) ∂σ)

/-- The system of bounce-averaged equations. At every speed the function `g v` of the passing
particles satisfies the averaged kinetic equation with the deflection frequency `ν₁ + ν₂`. The
collisions of the particles with each other conserve the parallel momentum, which determines the
velocity `W = ⟨U B⟩`. -/
structure IsBananaSystem (σ : Measure α) (B : α → ℝ) (Bmax I n m q T : ℝ) (ν₁ ν₂ : ℝ → ℝ)
    (A₁ A₂ E W : ℝ) (g : ℝ → ℝ → ℝ) : Prop where
  /-- At every speed the passing particles satisfy the bounce-averaged kinetic equation. -/
  kinetic : ∀ v, 0 < v → IsBounceAveragedSolution σ B Bmax (ν₁ v + ν₂ v)
    (gradientDrive I n m q T A₁ A₂ v) (parallelDrive n m q T E W ν₁ v) (g v)
  /-- The collisions of the particles with each other conserve the parallel momentum. -/
  momentum : parallelMoment σ B Bmax (gradientDrive I n m q T A₁ A₂) ν₁ g =
    n * (∫ v, ν₁ v ∂speedMeasure m T) * W

/-- The parallel current `⟨J B⟩`. -/
noncomputable def parallelCurrent (σ : Measure α) (B : α → ℝ) (Bmax I n m q T A₁ A₂ : ℝ)
    (g : ℝ → ℝ → ℝ) : ℝ :=
  q * parallelMoment σ B Bmax (gradientDrive I n m q T A₁ A₂) (fun _ => 1) g

namespace IsCollisionFrequency

variable (hν : IsCollisionFrequency m T ν₁ ν₂)
include hν

/-- The total collision frequency is positive. -/
lemma add_pos {v : ℝ} (hv : 0 < v) : 0 < ν₁ v + ν₂ v :=
  add_pos_of_nonneg_of_pos (hν.nonneg₁ v hv) (hν.pos₂ v hv)

/-- The fraction of the collisions of the particles with each other has an average. -/
lemma integrable_ratio (hm : 0 < m) (hT : 0 < T) :
    Integrable (fun v => ν₁ v / (ν₁ v + ν₂ v)) (speedMeasure m T) := by
  have := isProbabilityMeasure_speedMeasure hm hT
  have h1 := hν.measurable₁
  have h2 := hν.measurable₂
  refine (integrable_const (1 : ℝ)).mono' (h1.div (h1.add h2)).aestronglyMeasurable ?_
  filter_upwards [ae_speedMeasure_pos m T] with v hv
  have h3 := hν.add_pos hv
  rw [Real.norm_of_nonneg (div_nonneg (hν.nonneg₁ v hv) h3.le), div_le_one h3]
  linarith [hν.pos₂ v hv]

/-- The product of the collision frequency with this fraction is at most the frequency. -/
lemma mul_ratio_mem {v : ℝ} (hv : 0 < v) :
    0 ≤ ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ∧ ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ≤ ν₁ v := by
  have h1 := hν.nonneg₁ v hv
  have h2 := hν.pos₂ v hv
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (hν.add_pos hv)]
  nlinarith

/-- The product of the collision frequency with this fraction has an average. -/
lemma integrable_mul_ratio :
    Integrable (fun v => ν₁ v * ν₁ v / (ν₁ v + ν₂ v)) (speedMeasure m T) := by
  have h1 := hν.measurable₁
  have h2 := hν.measurable₂
  refine hν.integrable.mono' ((h1.mul h1).div (h1.add h2)).aestronglyMeasurable ?_
  filter_upwards [ae_speedMeasure_pos m T] with v hv
  rw [Real.norm_of_nonneg (hν.mul_ratio_mem hv).1]
  exact (hν.mul_ratio_mem hv).2

/-- The collision frequency has an average with the deviation of the energy. -/
lemma integrable_mul_energyDeviation :
    Integrable (fun v => ν₁ v * energyDeviation m T v) (speedMeasure m T) := by
  refine ((hν.integrable_mul_sq.const_mul (m / (2 * T))).sub
    (hν.integrable.const_mul (5 / 2))).congr (.of_forall fun v => ?_)
  simp only [Pi.sub_apply, energyDeviation]
  ring

end IsCollisionFrequency

/-- A parallel moment of the solutions of the averaged kinetic equations in terms of the forces and
the restoring velocity. -/
lemma parallelMoment_eq (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T)
    (hq : q ≠ 0) (hν : ∀ v, 0 < v → ν₁ v + ν₂ v ≠ 0)
    (hg : ∀ v, 0 < v → IsBounceAveragedSolution σ B Bmax (ν₁ v + ν₂ v)
      (gradientDrive I n m q T A₁ A₂ v) (parallelDrive n m q T E W ν₁ v) (g v)) {w : ℝ → ℝ}
    (i1 : Integrable w (speedMeasure m T))
    (i2 : Integrable (fun v => w v * energyDeviation m T v) (speedMeasure m T))
    (i3 : Integrable (fun v => w v / (ν₁ v + ν₂ v)) (speedMeasure m T))
    (i4 : Integrable (fun v => w v * ν₁ v / (ν₁ v + ν₂ v)) (speedMeasure m T)) :
    parallelMoment σ B Bmax (gradientDrive I n m q T A₁ A₂) w g =
      n * (-(effectiveTrappedFraction σ B Bmax * (I * T / q)) *
          (A₁ * (∫ v, w v ∂speedMeasure m T) +
            A₂ * ∫ v, w v * energyDeviation m T v ∂speedMeasure m T) +
        (1 - effectiveTrappedFraction σ B Bmax) *
          (q / m * E * (∫ v, w v / (ν₁ v + ν₂ v) ∂speedMeasure m T) +
            W * ∫ v, w v * ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T)) := by
  set f := effectiveTrappedFraction σ B Bmax with hf
  have he : parallelMoment σ B Bmax (gradientDrive I n m q T A₁ A₂) w g =
      ∫ v, n * (-(f * (I * T / q)) * (A₁ * w v + A₂ * (w v * energyDeviation m T v)) +
        (1 - f) * (q / m * E * (w v / (ν₁ v + ν₂ v)) + W * (w v * ν₁ v / (ν₁ v + ν₂ v))))
          ∂speedMeasure m T := by
    rw [integral_speedMeasure hm hT, parallelMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
    have h1 (x : α) := (hg v hv).passingMoment_eq h (hν v hv) (h.field_pos x)
    have h2 := hν v hv
    simp only [h1]
    rw [h.average_mul_pitchMoment, ← hf]
    simp only [gradientDrive, parallelDrive, speedWeight, maxwellianSpeed]
    generalize √(m / (2 * Real.pi * T)) ^ 3 = c
    generalize Real.exp (-(m / (2 * T)) * v ^ 2) = e
    generalize energyDeviation m T v = y
    field_simp
    ring
  rw [he, integral_const_mul, integral_add
    (by exact ((i1.const_mul A₁).add (i2.const_mul A₂)).const_mul _)
    (by exact ((i3.const_mul (q / m * E)).add (i4.const_mul W)).const_mul _), integral_const_mul,
    integral_const_mul, integral_add (i1.const_mul A₁) (i2.const_mul A₂),
    integral_add (i3.const_mul _) (i4.const_mul W), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-!

## D. The parallel current

-/

/-- The determinant `D = {ν₁} - (1 - f) {ν₁² / ν}` of the equation for the restoring velocity. -/
noncomputable def restoringDeterminant (m T f : ℝ) (ν₁ ν₂ : ℝ → ℝ) : ℝ :=
  (∫ v, ν₁ v ∂speedMeasure m T) -
    (1 - f) * ∫ v, ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T

/-- The determinant is positive if the particles collide with each other. -/
lemma restoringDeterminant_pos (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T) {f : ℝ} (h0 : 0 ≤ f) :
    0 < restoringDeterminant m T f ν₁ ν₂ := by
  have hle : ∫ v, ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T ≤
      ∫ v, ν₁ v ∂speedMeasure m T := by
    refine integral_mono_ae hν.integrable_mul_ratio hν.integrable ?_
    filter_upwards [ae_speedMeasure_pos m T] with v hv
    exact (hν.mul_ratio_mem hv).2
  have hnn : 0 ≤ ∫ v, ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_speedMeasure_pos m T] with v hv
    exact (hν.mul_ratio_mem hv).1
  have hlt : ∫ v, ν₁ v * ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T <
      ∫ v, ν₁ v ∂speedMeasure m T := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h2 : ∫ v, (ν₁ v - ν₁ v * ν₁ v / (ν₁ v + ν₂ v)) ∂speedMeasure m T = 0 := by
      rw [integral_sub hν.integrable hν.integrable_mul_ratio, heq, sub_self]
    rw [integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_speedMeasure_pos m T] with v hv
      exact sub_nonneg.mpr (hν.mul_ratio_mem hv).2)
      (by exact hν.integrable.sub hν.integrable_mul_ratio)] at h2
    have h3 : ∫ v, ν₁ v ∂speedMeasure m T = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2, ae_speedMeasure_pos m T] with v hv hv0
      have h4 := hν.add_pos hv0
      have h5 := hν.pos₂ v hv0
      simp only [Pi.zero_apply] at hv ⊢
      field_simp at hv
      have h6 : ν₁ v * ν₂ v = 0 := by linarith
      exact (mul_eq_zero.mp h6).resolve_right h5.ne'
    exact hpos.ne' h3
  rw [restoringDeterminant]
  nlinarith [mul_nonneg h0 hnn]

namespace IsBananaSystem

/-- The equation for the restoring velocity. -/
lemma restoring_eq (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T) (hq : q ≠ 0)
    (hn : n ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g) :
    restoringDeterminant m T (effectiveTrappedFraction σ B Bmax) ν₁ ν₂ * W =
      -(effectiveTrappedFraction σ B Bmax * (I * T / q)) *
          (A₁ * (∫ v, ν₁ v ∂speedMeasure m T) +
            A₂ * ∫ v, ν₁ v * energyDeviation m T v ∂speedMeasure m T) +
        (1 - effectiveTrappedFraction σ B Bmax) *
          (q / m * E * ∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) := by
  have h1 := hs.momentum
  rw [parallelMoment_eq h hm hT hq (fun v hv => (hν.add_pos hv).ne') hs.kinetic hν.integrable
    hν.integrable_mul_energyDeviation (hν.integrable_ratio hm hT) hν.integrable_mul_ratio,
    mul_assoc n] at h1
  have h2 := mul_left_cancel₀ hn h1
  rw [restoringDeterminant]
  linear_combination -h2

/-- The parallel current in terms of the forces and the restoring velocity. -/
lemma current_eq_restoring (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T)
    (hq : q ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g) :
    parallelCurrent σ B Bmax I n m q T A₁ A₂ g =
      -(effectiveTrappedFraction σ B Bmax * I * (n * T)) * A₁ +
        (1 - effectiveTrappedFraction σ B Bmax) * (n * q) *
          (q / m * E * (∫ v, (ν₁ v + ν₂ v)⁻¹ ∂speedMeasure m T) +
            W * ∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) := by
  have hP := isProbabilityMeasure_speedMeasure hm hT
  have i2 : Integrable (fun v => 1 * energyDeviation m T v) (speedMeasure m T) := by
    refine (((integrable_sq_speedMeasure hm hT).const_mul (m / (2 * T))).sub
      (integrable_const (5 / 2))).congr (.of_forall fun v => ?_)
    simp only [Pi.sub_apply, energyDeviation]
    ring
  rw [parallelCurrent, parallelMoment_eq h hm hT hq (fun v hv => (hν.add_pos hv).ne') hs.kinetic
    (integrable_const 1) i2 (by simpa only [one_div] using hν.integrable_inv)
    (by simpa only [one_mul] using hν.integrable_ratio hm hT)]
  simp only [one_mul, one_div, integral_energyDeviation hm hT, integral_const, probReal_univ,
    one_smul, mul_zero, add_zero, mul_one]
  field_simp

/-- The parallel current is the sum of a conductive part and of the responses to the gradients of
the pressure and of the temperature. -/
lemma current_eq (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T) (hq : q ≠ 0)
    (hn : n ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T)
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g) {f D R : ℝ}
    (hf : f = effectiveTrappedFraction σ B Bmax) (hD : D = restoringDeterminant m T f ν₁ ν₂)
    (hR : R = ∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) :
    parallelCurrent σ B Bmax I n m q T A₁ A₂ g =
      (1 - f) * (n * q ^ 2 / m) *
          ((∫ v, (ν₁ v + ν₂ v)⁻¹ ∂speedMeasure m T) + (1 - f) * R ^ 2 / D) * E -
        f * I * (n * T) * (1 + (1 - f) * R * (∫ v, ν₁ v ∂speedMeasure m T) / D) * A₁ -
        f * I * (n * T) *
          ((1 - f) * R * (∫ v, ν₁ v * energyDeviation m T v ∂speedMeasure m T) / D) * A₂ := by
  have hmem := h.effectiveTrappedFraction_mem (σ := σ)
  have h1 := hs.restoring_eq h hm hT hq hn hν
  have hD0 : D ≠ 0 := by
    rw [hD, hf]
    exact (restoringDeterminant_pos hν hpos hmem.1).ne'
  rw [hs.current_eq_restoring h hm hT hq hν]
  rw [← hf, ← hD, ← hR] at h1
  rw [← hf, ← hR]
  have hW := (eq_div_iff hD0).mpr ((mul_comm W D).trans h1)
  rw [hW]
  field_simp
  ring

/-- Without collisions of the particles with each other the current is the sum of the conductive
current of the passing particles and of the bootstrap current `-f I p A₁`. The gradient of the
temperature contributes only as a part of the gradient of the pressure. -/
lemma current_eq_of_lorentz (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T)
    (hq : q ≠ 0) (hν : IsCollisionFrequency m T (fun _ => 0) ν₂)
    (hs : IsBananaSystem σ B Bmax I n m q T (fun _ => 0) ν₂ A₁ A₂ E W g) :
    parallelCurrent σ B Bmax I n m q T A₁ A₂ g =
      (1 - effectiveTrappedFraction σ B Bmax) * (n * q ^ 2 / m) *
          (∫ v, (ν₂ v)⁻¹ ∂speedMeasure m T) * E -
        effectiveTrappedFraction σ B Bmax * I * (n * T) * A₁ := by
  rw [hs.current_eq_restoring h hm hT hq hν]
  simp only [zero_add, zero_div, integral_zero, mul_zero, add_zero]
  ring

/-- The restoring velocity and the distribution of the passing particles are unique. -/
lemma unique (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T) (hq : q ≠ 0)
    (hn : n ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T) {W' : ℝ} {g' : ℝ → ℝ → ℝ}
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g)
    (hs' : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W' g') :
    W = W' ∧ ∀ v, 0 < v → ∀ l ∈ Ioo 0 (1 / Bmax), g v l = g' v l := by
  have hmem := h.effectiveTrappedFraction_mem (σ := σ)
  have hD := restoringDeterminant_pos hν hpos hmem.1
  have hW : W = W' := mul_left_cancel₀ hD.ne'
    ((hs.restoring_eq h hm hT hq hn hν).trans (hs'.restoring_eq h hm hT hq hn hν).symm)
  subst hW
  refine ⟨rfl, fun v hv l hl => ?_⟩
  have hne := (hν.add_pos hv).ne'
  rw [(h.isBounceAveragedSolution_iff hne).mp (hs.kinetic v hv) l hl,
    (h.isBounceAveragedSolution_iff hne).mp (hs'.kinetic v hv) l hl]

end IsBananaSystem

/-- The system of averaged equations has a solution for all values of the forces. -/
lemma exists_isBananaSystem (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T)
    (hq : q ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T) (I n A₁ A₂ E : ℝ) :
    ∃ W g, IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g := by
  have hmem := h.effectiveTrappedFraction_mem (σ := σ)
  have hD := (restoringDeterminant_pos hν hpos hmem.1).ne'
  set f := effectiveTrappedFraction σ B Bmax with hf
  obtain ⟨W, hW⟩ : ∃ W, restoringDeterminant m T f ν₁ ν₂ * W =
      -(f * (I * T / q)) * (A₁ * (∫ v, ν₁ v ∂speedMeasure m T) +
        A₂ * ∫ v, ν₁ v * energyDeviation m T v ∂speedMeasure m T) +
          (1 - f) * (q / m * E * ∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) :=
    ⟨_, mul_div_cancel₀ _ hD⟩
  have hg (v : ℝ) (hv : 0 < v) : IsBounceAveragedSolution σ B Bmax (ν₁ v + ν₂ v)
      (gradientDrive I n m q T A₁ A₂ v) (parallelDrive n m q T E W ν₁ v)
      (passingResponse σ B Bmax (gradientDrive I n m q T A₁ A₂ v -
        parallelDrive n m q T E W ν₁ v / (ν₁ v + ν₂ v))) :=
    (h.isBounceAveragedSolution_iff (hν.add_pos hv).ne').mpr fun _ _ => rfl
  refine ⟨W, fun v => passingResponse σ B Bmax (gradientDrive I n m q T A₁ A₂ v -
    parallelDrive n m q T E W ν₁ v / (ν₁ v + ν₂ v)), hg, ?_⟩
  rw [parallelMoment_eq h hm hT hq (fun v hv => (hν.add_pos hv).ne') hg hν.integrable
    hν.integrable_mul_energyDeviation (hν.integrable_ratio hm hT) hν.integrable_mul_ratio,
    ← hf, mul_assoc n]
  rw [restoringDeterminant] at hW
  congr 1
  linear_combination -hW

end Plasma
