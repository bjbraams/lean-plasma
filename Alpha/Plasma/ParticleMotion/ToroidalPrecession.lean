/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.ParticleMotion.BananaOrbit
public import Alpha.SpaceAndTime.Space.CrossProductIdentities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!

# Toroidal precession of trapped particles

The slow toroidal motion of trapped particles in a tokamak.

## i. Overview

A tokamak has circular flux surfaces with the minor radius `r`, the major radius `R₀`, the safety
factor `qs(r)` and the magnetic shear `s = r qs' / qs`. At large aspect ratio a field line is the
set of points with a constant value of `α = ζ - qs(r) θ`, where `θ` is the poloidal and `ζ` the
toroidal angle. In the local orthonormal basis `(e_r, e_θ, e_ζ)` the gradients to leading order are

`∇α = e_ζ / R₀ - (qs / r) e_θ - qs' θ e_r`, `∇B = (B₀ / R₀) (- cos θ e_r + sin θ e_θ)`.

A trapped particle with the charge `q`, the kinetic energy `E` and the magnetic moment `μ` has the
gradient and curvature drift `(μ B + m u²) B ⨯ ∇B / (q B³)` with `μ B + m u² = 2 E - μ B`, and in
the radial electric field `-φ'(r) e_r` the electric drift `E ⨯ B / B²`. With the field in the
toroidal direction these give

`dα/dt = (2 E - μ B) qs / (q B₀ R₀ r) (cos θ + s θ sin θ) - qs φ' / (r B₀)`.

The average over a bounce, with the weight `1 / |u|`, is the toroidal precession frequency. The
angle `θ` returns to its initial value after a bounce, so this is the rate at which the particle
moves in the toroidal direction. The average of the geometric factor is

`G(k, s) = 2 E(k) / K(k) - 1 + 4 s (E(k) / K(k) - 1 + k)`

with the complete elliptic integrals `K` and `E` and the trapping parameter `k`. The precession
frequency is

`ω = μ qs / (q R₀ r) G(k, s) - qs φ' / (r B₀)`

up to a relative error of the order of the inverse aspect ratio `ε`. Deeply trapped particles have
`G = 1`. At the boundary between trapped and passing particles `G = -1` for every value of the
shear, so the direction of the magnetic precession is reversed there. The electric precession is the
same for all particles.

The shift of the flux surfaces and the toroidal angle that a particle gains by its motion along the
field in an orbit of finite width are not included. The second effect is of the same order as the
terms of the order `ε`.

## ii. Key results

- `Plasma.completeEllipticE` : The complete elliptic integral of the second kind.
- `Plasma.integral_sqrt_pendulum`, `Plasma.integral_mul_sin_pendulum` : Integrals over a bounce.
- `Plasma.inner_drift_fieldLineLabel` : The drift of the field-line label.
- `Plasma.abs_toroidalPrecession_sub_le` : The precession frequency.
- `Plasma.tendsto_precessionFactor_zero`, `Plasma.tendsto_precessionFactor_one` : The limits of
  deeply trapped and barely trapped particles.
- `Plasma.exists_precessionFactor_eq_zero` : The reversal of the precession.

## iii. Table of contents

- A. Integrals over a bounce
- B. The precession factor
- C. The drift of the field-line label
- D. The precession frequency

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.SimplePendulum

open MeasureTheory Set Filter Topology Real

/-!

## A. Integrals over a bounce

-/

/-- The complete elliptic integral of the second kind as a function of the parameter `k`, which is
the square of the modulus. -/
noncomputable def completeEllipticE (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, √(1 - k * Real.sin φ ^ 2)

/-- The value at zero is `π / 2`. -/
lemma completeEllipticE_zero : completeEllipticE 0 = Real.pi / 2 := by
  simp [completeEllipticE]

/-- The complete elliptic integral of the second kind is continuous. -/
lemma continuous_completeEllipticE : Continuous completeEllipticE :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun k φ => √(1 - k * Real.sin φ ^ 2)) (by fun_prop) _ _

/-- For `0 < k < 1` the integral of `√(k - sin² (θ / 2))` over the angles of a trapped particle is
`4 (E(k) - (1 - k) K(k))`. -/
lemma integral_sqrt_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in Ioc (-Real.pi) Real.pi, √(k - Real.sin (θ / 2) ^ 2) =
      4 * (completeEllipticE k - (1 - k) * completeEllipticK k) := by
  have hπ := Real.pi_pos
  have hpos (φ : ℝ) : 0 < 1 - k * Real.sin φ ^ 2 := completeEllipticK_radicand_pos hk1 φ
  have h1 (x : ℝ) : √x = x * (√x)⁻¹ := by
    rcases le_or_gt x 0 with h | h
    · rw [Real.sqrt_eq_zero'.mpr h, inv_zero, mul_zero]
    · have := (Real.sqrt_pos.mpr h).ne'
      field_simp
      exact Real.sq_sqrt h.le
  have h2 := integral_mul_inv_sqrt_pendulum hk0 hk1 fun x => k - x
  simp only [← h1] at h2
  have hc : Continuous fun φ => (√(1 - k * Real.sin φ ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun φ => (Real.sqrt_pos.mpr (hpos φ)).ne'
  have hs : Continuous fun φ => √(1 - k * Real.sin φ ^ 2) := by fun_prop
  have heven (g : ℝ → ℝ) (hg : Continuous g) (he : ∀ φ, g (-φ) = g φ) :
      ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), g φ =
        2 * ∫ φ in (0 : ℝ)..Real.pi / 2, g φ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
        (hg.intervalIntegrable _ _), two_mul]
    congr 1
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp [he]
  have hE := heven _ hs fun φ => by simp
  have hK := heven _ hc fun φ => by simp
  have h3 : ∫ φ in (0 : ℝ)..Real.pi / 2, (√(1 - k * Real.sin φ ^ 2))⁻¹ = completeEllipticK k := by
    rw [completeEllipticK_def]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [Real.rpow_neg (hpos φ).le, ← Real.sqrt_eq_rpow]
  rw [h3] at hK
  rw [← completeEllipticE] at hE
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (hg.integrableOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)).mono_set Ioo_subset_Icc_self
  rw [h2]
  have h4 (φ : ℝ) : (k - k * Real.sin φ ^ 2) * (√(1 - k * Real.sin φ ^ 2))⁻¹ =
      √(1 - k * Real.sin φ ^ 2) - (1 - k) * (√(1 - k * Real.sin φ ^ 2))⁻¹ := by
    nth_rewrite 2 [h1]
    ring
  simp only [h4]
  rw [integral_sub (hi hs) ((hi hc).const_mul _), integral_const_mul, hE, hK]
  ring

/-- The integral of `cos θ / √(k - sin² (θ / 2))` over the angles of a trapped particle. -/
lemma integral_cos_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in Ioc (-Real.pi) Real.pi, Real.cos θ * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
      4 * (2 * completeEllipticE k - completeEllipticK k) := by
  have h1 (θ : ℝ) : Real.cos θ * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
      (1 - 2 * k) * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ + 2 * √(k - Real.sin (θ / 2) ^ 2) := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have h3 (x : ℝ) : √x = x * (√x)⁻¹ := by
      rcases le_or_gt x 0 with h | h
      · rw [Real.sqrt_eq_zero'.mpr h, inv_zero, mul_zero]
      · have := (Real.sqrt_pos.mpr h).ne'
        field_simp
        exact Real.sq_sqrt h.le
    nth_rewrite 3 [h3]
    rw [h2]
    ring
  simp only [h1]
  rw [integral_add ((integrableOn_pendulumIntegral hk0 hk1.ne).const_mul _)
    ((by fun_prop : Continuous fun θ => 2 * √(k - Real.sin (θ / 2) ^ 2)).integrableOn_Ioc),
    integral_const_mul, integral_const_mul, integral_sqrt_pendulum hk0 hk1, ← pendulumIntegral,
    pendulumIntegral_of_lt_one hk0 hk1]
  ring

/-- A bounded continuous weight gives an integrable function over the angles of a trapped
particle. -/
private lemma integrableOn_mul_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntegrableOn (fun θ => g θ * (√(k - Real.sin (θ / 2) ^ 2))⁻¹) (Ioc (-Real.pi) Real.pi) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-Real.pi) Real.pi)
    hg.continuousOn
  exact (integrableOn_pendulumIntegral hk0 hk1.ne).bdd_mul (c := C) hg.aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun θ hθ => hC θ (Ioc_subset_Icc_self hθ)))

/-- The integral of `θ sin θ / √(k - sin² (θ / 2))` over the angles of a trapped particle is
`16 (E(k) - (1 - k) K(k))`. This follows from an integration by parts, where the boundary terms are
zero at the turning points. -/
lemma integral_mul_sin_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in Ioc (-Real.pi) Real.pi, θ * Real.sin θ * (√(k - Real.sin (θ / 2) ^ 2))⁻¹ =
      16 * (completeEllipticE k - (1 - k) * completeEllipticK k) := by
  have hπ := Real.pi_pos
  have hi := integrableOn_mul_pendulum hk0 hk1 (by fun_prop : Continuous fun θ => θ * Real.sin θ)
  have hs : Continuous fun θ => √(k - Real.sin (θ / 2) ^ 2) := by fun_prop
  -- the angles of the turning points
  set T : Set ℝ := {2 * Real.arcsin √k, -(2 * Real.arcsin √k)} with hT
  have hturn : ∀ θ ∈ Ioo (-Real.pi) Real.pi \ T, k - Real.sin (θ / 2) ^ 2 ≠ 0 := by
    rintro θ ⟨hθ, hθT⟩ h
    have h1 : Real.sin (θ / 2) ^ 2 = √k ^ 2 := by rw [Real.sq_sqrt hk0.le]; linarith
    have h2 : Real.arcsin (Real.sin (θ / 2)) = θ / 2 :=
      Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])
    refine hθT ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h3 | h3
    · left
      rw [← h3, h2]
      ring
    · right
      rw [mem_singleton_iff, ← mul_neg, ← Real.arcsin_neg, ← h3, h2]
      ring
  have hd : ∀ θ ∈ Ioo (-Real.pi) Real.pi \ T,
      HasDerivAt (fun θ => θ * √(k - Real.sin (θ / 2) ^ 2))
        (√(k - Real.sin (θ / 2) ^ 2) -
          1 / 4 * (θ * Real.sin θ * (√(k - Real.sin (θ / 2) ^ 2))⁻¹)) θ := by
    intro θ hθ
    have h0 := hturn θ hθ
    have h1 : HasDerivAt (fun θ => k - Real.sin (θ / 2) ^ 2) (-(Real.sin θ / 2)) θ := by
      have h4 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ :=
        HasDerivAt.div_const (hasDerivAt_id θ) 2
      have h2 := ((h4.sin).pow 2).const_sub k
      refine h2.congr_deriv ?_
      have h3 := Real.sin_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h3
      rw [h3]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_div, neg_inj]
      ring
    refine (HasDerivAt.fun_mul (hasDerivAt_id' θ) (h1.sqrt h0)).congr_deriv ?_
    ring
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun θ => θ * √(k - Real.sin (θ / 2) ^ 2)) _
    (by linarith : -Real.pi ≤ Real.pi) (((finite_singleton _).insert _).countable : T.Countable)
    (continuous_id'.mul hs).continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hs.integrableOn_Ioc.sub (hi.const_mul _)))
  have hend : √(k - 1) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  rw [intervalIntegral.integral_of_le (by linarith), integral_sub hs.integrableOn_Ioc
    (hi.const_mul _), integral_const_mul, integral_sqrt_pendulum hk0 hk1] at h
  simp only [neg_div, Real.sin_neg, Real.sin_pi_div_two, neg_sq, one_pow, hend, mul_zero,
    sub_zero] at h
  linarith

/-!

## B. The precession factor

-/

/-- The average of `cos θ + s θ sin θ` over a bounce for the trapping parameter `k` and the magnetic
shear `s`. -/
noncomputable def precessionFactor (k s : ℝ) : ℝ :=
  2 * (completeEllipticE k / completeEllipticK k) - 1 +
    4 * s * (completeEllipticE k / completeEllipticK k - (1 - k))

/-- The precession factor is the average of `cos θ + s θ sin θ` with the weight
`1 / √(k - sin² (θ / 2))`. -/
lemma integral_precession_pendulum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (s : ℝ) :
    ∫ θ in Ioc (-Real.pi) Real.pi, (Real.cos θ + s * (θ * Real.sin θ)) *
        (√(k - Real.sin (θ / 2) ^ 2))⁻¹ = precessionFactor k s * pendulumIntegral k := by
  have hK := completeEllipticK_pos hk1
  simp only [add_mul, mul_assoc s]
  rw [integral_add (integrableOn_mul_pendulum hk0 hk1 Real.continuous_cos)
    ((integrableOn_mul_pendulum hk0 hk1 (by fun_prop)).const_mul _), integral_const_mul,
    integral_cos_pendulum hk0 hk1, integral_mul_sin_pendulum hk0 hk1,
    pendulumIntegral_of_lt_one hk0 hk1, precessionFactor]
  field_simp
  ring

/-- The precession factor of deeply trapped particles is one. -/
lemma tendsto_precessionFactor_zero (s : ℝ) :
    Tendsto (fun k => precessionFactor k s) (𝓝 0) (𝓝 1) := by
  have hπ := Real.pi_pos
  have h1 : Tendsto (fun k => completeEllipticE k / completeEllipticK k) (𝓝 0) (𝓝 1) := by
    have h := (continuous_completeEllipticE.tendsto 0).div
      (continuousAt_completeEllipticK one_pos).tendsto (completeEllipticK_pos one_pos).ne'
    rwa [completeEllipticE_zero, completeEllipticK_zero, div_self (by positivity)] at h
  have h2 : Tendsto (fun k : ℝ => 1 - k) (𝓝 0) (𝓝 1) := by
    have h : Continuous fun k : ℝ => 1 - k := by fun_prop
    simpa using h.tendsto 0
  have h3 := ((h1.const_mul 2).sub_const 1).add ((h1.sub h2).const_mul (4 * s))
  norm_num at h3
  exact h3

/-- The complete elliptic integral of the first kind has no upper bound near `k = 1`. -/
private lemma tendsto_completeEllipticK_one : Tendsto completeEllipticK (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun k : ℝ => 4 * Real.log (4 / √(1 - k))) (𝓝[<] 1) atTop := by
    refine (Real.tendsto_log_atTop.comp ?_).const_mul_atTop (by norm_num)
    have h2 : Tendsto (fun k : ℝ => √(1 - k)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Continuous fun k : ℝ => √(1 - k) := by fun_prop
        simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact Real.sqrt_pos.mpr (by linarith [mem_Iio.mp hk])
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)
  have h3 := (tendsto_pendulumIntegral_sub_log_left.add_atTop h1).atTop_div_const
    (by norm_num : (0 : ℝ) < 4)
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
  rw [pendulumIntegral_of_lt_one hk.1 hk.2]
  ring

/-- The precession factor of barely trapped particles is `-1` for every value of the shear. -/
lemma tendsto_precessionFactor_one (s : ℝ) :
    Tendsto (fun k => precessionFactor k s) (𝓝[<] 1) (𝓝 (-1)) := by
  have h1 : Tendsto (fun k => completeEllipticE k / completeEllipticK k) (𝓝[<] 1) (𝓝 0) :=
    ((continuous_completeEllipticE.tendsto 1).mono_left nhdsWithin_le_nhds).div_atTop
      tendsto_completeEllipticK_one
  have h2 : Tendsto (fun k : ℝ => 1 - k) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous fun k : ℝ => 1 - k := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 := ((h1.const_mul 2).sub_const 1).add ((h1.sub h2).const_mul (4 * s))
  norm_num at h3
  exact h3

/-- For every value of the shear there are trapped particles without magnetic precession. -/
lemma exists_precessionFactor_eq_zero (s : ℝ) :
    ∃ k ∈ Ioo (0 : ℝ) 1, precessionFactor k s = 0 := by
  have hc : ContinuousOn (fun k => precessionFactor k s) (Ioo 0 1) := by
    have h1 : ContinuousOn (fun k => completeEllipticE k / completeEllipticK k) (Ioo 0 1) :=
      continuous_completeEllipticE.continuousOn.div
        (continuousOn_completeEllipticK.mono fun _ h => h.2) fun _ h =>
          (completeEllipticK_pos h.2).ne'
    unfold precessionFactor
    fun_prop
  obtain ⟨k₁, h1, h1'⟩ := (((tendsto_precessionFactor_zero s).mono_left
    nhdsWithin_le_nhds).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)) |>.and
      (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨k₂, h2, h2'⟩ := ((tendsto_precessionFactor_one s).eventually
    (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)) |>.and (Ioo_mem_nhdsLT one_pos)).exists
  exact isPreconnected_Ioo.intermediate_value h2' h1' hc ⟨h2.le, h1.le⟩

/-!

## C. The drift of the field-line label

-/

/-- The rate of change of the field-line label `ζ - qs θ` by the magnetic and the electric drift at
the poloidal angle `θ`. The perpendicular and parallel energies enter in the combination
`W = μ B + m u²`, and `φ'` is the radial derivative of the electrostatic potential. -/
noncomputable def fieldLineLabelDrift (q B₀ R₀ r qs s φ' W θ : ℝ) : ℝ :=
  W * qs / (q * B₀ * R₀ * r) * (Real.cos θ + s * (θ * Real.sin θ)) - qs * φ' / (r * B₀)

open Space Matrix InnerProductSpace in
/-- The scalar product of the drift velocity with the gradient of the field-line label. The
components are those in the local basis `(e_r, e_θ, e_ζ)`. The magnetic field is `B₀ e_ζ`, its
gradient is `(B₀ / R₀) (- cos θ, sin θ, 0)`, the electric field is `-φ' e_r`, and the gradient of
the label is `(- qs' θ, - qs / r, 1 / R₀)` with `qs' = s qs / r`. -/
lemma inner_drift_fieldLineLabel {q B₀ R₀ r qs s φ' W θ : ℝ} (hB : B₀ ≠ 0) :
    ⟪(W / (q * B₀ ^ 3)) • (!₂[(0 : ℝ), 0, B₀] ⨯ₑ₃
          !₂[-(B₀ / R₀ * Real.cos θ), B₀ / R₀ * Real.sin θ, 0]) +
        (1 / B₀ ^ 2) • (!₂[-φ', (0 : ℝ), 0] ⨯ₑ₃ !₂[(0 : ℝ), 0, B₀]),
      !₂[-(s * qs / r * θ), -(qs / r), 1 / R₀]⟫_ℝ =
      fieldLineLabelDrift q B₀ R₀ r qs s φ' W θ := by
  simp only [inner_eq_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero,
    cross_apply_one, cross_apply_two, fieldLineLabelDrift, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-!

## D. The precession frequency

-/

/-- The toroidal precession frequency: the average of the drift of the field-line label over a
bounce, with the weight `1 / |u|`. The sum of the perpendicular energy and twice the parallel energy
is `2 E - μ B`. -/
noncomputable def toroidalPrecession (m q μ B₀ R₀ r L qs s φ' E : ℝ) : ℝ :=
  (∫ l in Icc (-(Real.pi * L)) (Real.pi * L),
      fieldLineLabelDrift q B₀ R₀ r qs s φ' (2 * E - μ * largeAspectField B₀ (r / R₀) L l) (l / L) *
        (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ (r / R₀) L) 0) E l)⁻¹) /
    ∫ l in Icc (-(Real.pi * L)) (Real.pi * L),
      (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ (r / R₀) L) 0) E l)⁻¹

/-- The average over a bounce as an average over the poloidal angle. -/
private lemma bounce_average_eq {m μ B₀ ε L E : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀)
    (hε : 0 < ε) (hL : 0 < L) (g : ℝ → ℝ) :
    (∫ l in Icc (-(Real.pi * L)) (Real.pi * L), g (l / L) *
        (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) E l)⁻¹) /
      ∫ l in Icc (-(Real.pi * L)) (Real.pi * L),
        (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) E l)⁻¹ =
    (∫ θ in Ioc (-Real.pi) Real.pi,
        g θ * (√(bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2))⁻¹) /
      pendulumIntegral (bananaParameter μ B₀ ε E) := by
  have hπ := Real.pi_pos
  have hc : (√(4 * ε * μ * B₀ / m))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 (g : ℝ → ℝ) : ∫ l in Icc (-(Real.pi * L)) (Real.pi * L), g (l / L) *
        (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) E l)⁻¹ =
      (√(4 * ε * μ * B₀ / m))⁻¹ * (L * ∫ θ in Ioc (-Real.pi) Real.pi,
        g θ * (√(bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2))⁻¹) := by
    simp only [parallelSpeed_largeAspect hm hμ hB hε, mul_inv, mul_left_comm (g _)]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_comp_div
        (fun θ => g θ * (√(bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2))⁻¹) hL.ne',
      neg_div, mul_div_cancel_right₀ _ hL.ne', intervalIntegral.integral_of_le (by linarith),
      smul_eq_mul]
  have h2 := h1 fun _ => 1
  simp only [one_mul] at h2
  rw [h1, h2, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hL.ne', pendulumIntegral]

/-- The drift of the field-line label at the position `l` along the field line. The energy
`2 E - μ B` is `μ B₀` up to a relative correction of the order `ε`. -/
private lemma fieldLineLabelDrift_bounce_eq {μ B₀ ε E : ℝ} (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (q R₀ r L qs s φ' l : ℝ) :
    fieldLineLabelDrift q B₀ R₀ r qs s φ' (2 * E - μ * largeAspectField B₀ ε L l) (l / L) =
      μ * qs / (q * R₀ * r) *
          (1 + ε * (4 * bananaParameter μ B₀ ε E - 2 + Real.cos (l / L))) *
            (Real.cos (l / L) + s * (l / L * Real.sin (l / L))) - qs * φ' / (r * B₀) := by
  have h1 : 2 * E - μ * largeAspectField B₀ ε L l =
      μ * B₀ * (1 + ε * (4 * bananaParameter μ B₀ ε E - 2 + Real.cos (l / L))) := by
    rw [largeAspectField, bananaParameter]
    field_simp
    ring
  rw [fieldLineLabelDrift, h1]
  congr 2
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  field_simp

/-- The correction to the averaged drift has at most the relative order `ε`. -/
private lemma norm_integral_drift_correction_le {k ε : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hε0 : 0 < ε)
    (C s : ℝ) :
    ‖∫ θ in Ioc (-Real.pi) Real.pi, C * ε * ((4 * k - 2 + Real.cos θ) *
        (Real.cos θ + s * (θ * Real.sin θ))) * (√(k - Real.sin (θ / 2) ^ 2))⁻¹‖ ≤
      3 * ε * |C| * (1 + Real.pi * |s|) * pendulumIntegral k := by
  have hS0 (θ : ℝ) : 0 ≤ (√(k - Real.sin (θ / 2) ^ 2))⁻¹ := by positivity
  rw [pendulumIntegral, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_pendulumIntegral hk0 hk1.ne).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have h1 : |4 * k - 2 + Real.cos θ| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have h2 : |Real.cos θ + s * (θ * Real.sin θ)| ≤ 1 + Real.pi * |s| := by
    have h3 : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    calc |Real.cos θ + s * (θ * Real.sin θ)| ≤ |Real.cos θ| + |s| * (|θ| * |Real.sin θ|) := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 + |s| * (Real.pi * 1) := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = 1 + Real.pi * |s| := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hε0,
    abs_of_nonneg (hS0 θ)]
  refine mul_le_mul_of_nonneg_right ?_ (hS0 θ)
  calc |C| * ε * (|4 * k - 2 + Real.cos θ| * |Real.cos θ + s * (θ * Real.sin θ)|)
      ≤ |C| * ε * (3 * (1 + Real.pi * |s|)) := by gcongr
    _ = _ := by ring

/-- **Toroidal precession of trapped particles.** The precession frequency is
`μ qs / (q R₀ r) G(k, s) - qs φ' / (r B₀)` up to an error of the relative order `ε = r / R₀`. -/
lemma abs_toroidalPrecession_sub_le {m q μ B₀ R₀ r L qs s φ' E : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hB : 0 < B₀) (hr : 0 < r) (hR : 0 < R₀) (hL : 0 < L)
    (hk0 : 0 < bananaParameter μ B₀ (r / R₀) E) (hk1 : bananaParameter μ B₀ (r / R₀) E < 1) :
    |toroidalPrecession m q μ B₀ R₀ r L qs s φ' E -
        (μ * qs / (q * R₀ * r) * precessionFactor (bananaParameter μ B₀ (r / R₀) E) s -
          qs * φ' / (r * B₀))| ≤
      3 * (r / R₀) * |μ * qs / (q * R₀ * r)| * (1 + Real.pi * |s|) := by
  have hπ := Real.pi_pos
  set ε := r / R₀ with hε
  have hε0 : 0 < ε := div_pos hr hR
  set k := bananaParameter μ B₀ ε E with hk
  set P := pendulumIntegral k with hP
  have hP0 : 0 < P := by
    rw [hP, pendulumIntegral_of_lt_one hk0 hk1]
    exact mul_pos (by norm_num) (completeEllipticK_pos hk1)
  set C := μ * qs / (q * R₀ * r) with hC
  -- the energy that enters the drift
  set w : ℝ → ℝ := fun θ => 1 + ε * (4 * k - 2 + Real.cos θ) with hw
  rw [toroidalPrecession, ← hε]
  simp only [fieldLineLabelDrift_bounce_eq hμ hB hε0, ← hk, ← hC]
  rw [bounce_average_eq hm hμ hB hε0 hL fun θ =>
    C * w θ * (Real.cos θ + s * (θ * Real.sin θ)) - qs * φ' / (r * B₀), ← hk, ← hP]
  set S : ℝ → ℝ := fun θ => (√(k - Real.sin (θ / 2) ^ 2))⁻¹ with hS
  have hSi : IntegrableOn S (Ioc (-Real.pi) Real.pi) := integrableOn_pendulumIntegral hk0 hk1.ne
  have hGi : IntegrableOn (fun θ => (Real.cos θ + s * (θ * Real.sin θ)) * S θ)
      (Ioc (-Real.pi) Real.pi) := integrableOn_mul_pendulum hk0 hk1 (by fun_prop)
  set e : ℝ → ℝ := fun θ => C * ε * ((4 * k - 2 + Real.cos θ) *
    (Real.cos θ + s * (θ * Real.sin θ))) * S θ with he
  have hei : IntegrableOn e (Ioc (-Real.pi) Real.pi) :=
    integrableOn_mul_pendulum hk0 hk1 (by fun_prop)
  have hsplit : ∫ θ in Ioc (-Real.pi) Real.pi,
      (C * w θ * (Real.cos θ + s * (θ * Real.sin θ)) - qs * φ' / (r * B₀)) * S θ =
      C * (precessionFactor k s * P) - qs * φ' / (r * B₀) * P +
        ∫ θ in Ioc (-Real.pi) Real.pi, e θ := by
    have h1 (θ : ℝ) : (C * w θ * (Real.cos θ + s * (θ * Real.sin θ)) - qs * φ' / (r * B₀)) * S θ =
        C * ((Real.cos θ + s * (θ * Real.sin θ)) * S θ) - qs * φ' / (r * B₀) * S θ + e θ := by
      simp only [hw, he]
      ring
    simp only [h1]
    have h2 : IntegrableOn (fun θ => C * ((Real.cos θ + s * (θ * Real.sin θ)) * S θ) -
        qs * φ' / (r * B₀) * S θ) (Ioc (-Real.pi) Real.pi) :=
      (hGi.const_mul _).sub (hSi.const_mul _)
    rw [integral_add h2 hei, integral_sub (hGi.const_mul _) (hSi.const_mul _), integral_const_mul,
      integral_const_mul, integral_precession_pendulum hk0 hk1]
    rfl
  rw [hsplit, show (C * (precessionFactor k s * P) - qs * φ' / (r * B₀) * P +
      ∫ θ in Ioc (-Real.pi) Real.pi, e θ) / P - (C * precessionFactor k s - qs * φ' / (r * B₀)) =
        (∫ θ in Ioc (-Real.pi) Real.pi, e θ) / P by field_simp; ring,
    abs_div, abs_of_pos hP0, div_le_iff₀ hP0, ← Real.norm_eq_abs]
  exact norm_integral_drift_correction_le hk0 hk1 hε0 C s

end Plasma
