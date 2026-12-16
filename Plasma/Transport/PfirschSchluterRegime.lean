/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!

# The collisional regime of neoclassical transport

Diffusion in a torus when the mean free path is short.

## i. Overview

In a tokamak with circular surfaces, safety factor `q` and major radius `R`, the perturbation `g` of
the distribution function at the speed `v` by a density gradient depends on the poloidal angle `θ`
and the pitch-angle cosine `ξ = u / v`. In units of `κ f₀`, with the relative density gradient `κ`,
it obeys

`k ξ ∂g/∂θ + w(ξ) sin θ = ν C g`, `C g = (1 / 2) ∂/∂ξ ((1 - ξ²) ∂g/∂ξ)`,

where `k = v / (q R)`, the radial drift has the amplitude `w(ξ) = v² (1 + ξ²) / (2 Ω R)`, and `ν` is
the rate of pitch-angle scattering. If the collision frequency is large compared to `k` then the
solution is an expansion in powers of `ν`,

`g = ν a + b + c / ν + ...`.

The equations in the first three orders are `C a = 0`, `k ξ ∂a/∂θ = C b` and
`k ξ ∂b/∂θ + w sin θ = C c`. The operator `C` conserves the number of particles, so that the average
of each left-hand side over `ξ` is zero. The first equation shows that `a` does not depend on `ξ`.
The second gives `b = - k ξ a' + b₀`, the parallel flow driven by the pressure gradient along the
field. The third gives the balance of the parallel flow and the radial drift,

`k² a'' = 3 W sin θ`, `W = 2 v² / (3 Ω R)`,

where `W` is the average of `w` over `ξ`. The average of the radial flux over the surface is then
`- ν (2 / 3) q² ρ²` with the gyroradius `ρ = v / Ω`. In the same model the classical diffusion
coefficient is `ν ρ² / 3`. The ratio of both is `2 q²`, the same as in the fluid description of the
Pfirsch–Schlüter diffusion.

## ii. Key results

- `Plasma.pitchAngleFlux_eq_zero` : The regular solutions of `∂ ((1 - ξ²) ∂a) = 0`.
- `Plasma.IsCollisionalExpansion` : The equations of the first three orders.
- `Plasma.IsCollisionalExpansion.leading_eq` : The leading term.
- `Plasma.IsCollisionalExpansion.flux_eq` : The radial flux.
- `Plasma.collisional_div_classical` : The ratio `2 q²`.

## iii. Table of contents

- A. Pitch-angle scattering
- B. The expansion
- C. The radial flux

## iv. References

* F. L. Hinton and R. D. Hazeltine, Theory of plasma transport in toroidal confinement systems.
  [ref: hinton_hazeltine_1976]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. Pitch-angle scattering

-/

/-- The function `h` of the pitch-angle cosine `ξ` is the result of the operator
`(1 / 2) ∂/∂ξ ((1 - ξ²) ∂/∂ξ)` applied to a function with the derivative `g'`. -/
def IsPitchAngleScattering (g' h : ℝ → ℝ) : Prop :=
  ∀ ξ, HasDerivAt (fun ξ => (1 - ξ ^ 2) / 2 * g' ξ) (h ξ) ξ

/-- The source of the pitch-angle scattering has the integral zero, which is the conservation of
particles. -/
private lemma IsPitchAngleScattering.integral_eq_zero_of_continuousOn {g' S : ℝ → ℝ}
    (h : IsPitchAngleScattering g' S) (hS : ContinuousOn S (Icc (-1) 1)) :
    ∫ ξ in (-1 : ℝ)..1, S ξ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => h ξ)]
  · norm_num
  · refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le (by norm_num)]

/-- Pitch-angle scattering conserves the number of particles. -/
lemma IsPitchAngleScattering.integral_eq_zero {g' h : ℝ → ℝ} (hg : IsPitchAngleScattering g' h)
    (hh : Continuous h) : ∫ ξ in (-1 : ℝ)..1, h ξ = 0 :=
  hg.integral_eq_zero_of_continuousOn hh.continuousOn

/-- If the result of pitch-angle scattering is `s ξ`, then the derivative is `- s` for each `ξ`
between `-1` and `1`. For `s = 0` the function does not depend on `ξ`. -/
lemma pitchAngleFlux_eq_zero {g' : ℝ → ℝ} {s : ℝ}
    (hg : IsPitchAngleScattering g' fun ξ => s * ξ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    g' ξ = -s := by
  have hd (x : ℝ) : HasDerivAt (fun ξ => (1 - ξ ^ 2) / 2 * g' ξ + s * ((1 - ξ ^ 2) / 2)) 0 x := by
    have h1 : HasDerivAt (fun ξ : ℝ => s * ((1 - ξ ^ 2) / 2)) (s * (-(2 * x) / 2)) x := by
      simpa using ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).div_const 2).const_mul s
    refine ((hg x).fun_add h1).congr_deriv ?_
    ring
  have h1 := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) ξ 1
  have h2 : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  have h3 : (1 - ξ ^ 2) * (g' ξ + s) = 0 := by
    norm_num at h1
    linarith
  linarith [(mul_eq_zero.mp h3).resolve_left h2.ne']

/-!

## B. The expansion

-/

/-- The amplitude of the radial drift at the speed `v` and the pitch-angle cosine `ξ`. -/
noncomputable def radialDriftAmplitude (v Ω R ξ : ℝ) : ℝ := v ^ 2 * (1 + ξ ^ 2) / (2 * Ω * R)

/-- The average of the amplitude of the radial drift over the pitch angle is
`2 v² / (3 Ω R)`. -/
lemma average_radialDriftAmplitude (v Ω R : ℝ) :
    1 / 2 * ∫ ξ in (-1 : ℝ)..1, radialDriftAmplitude v Ω R ξ = 2 * v ^ 2 / (3 * Ω * R) := by
  have h1 (ξ : ℝ) : radialDriftAmplitude v Ω R ξ =
      v ^ 2 / (2 * Ω * R) * (1 + ξ ^ 2) := by rw [radialDriftAmplitude]; ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_pow]
  norm_num
  ring

/-- The equations for the first three terms of the expansion `g = ν a + b + c / ν` of the
perturbation, as functions of the poloidal angle `θ` and the pitch-angle cosine `ξ`. The derivatives
with respect to `θ` and `ξ` have the indices `θ` and `ξ`, and `k = v / (q R)`. -/
structure IsCollisionalExpansion (v Ω R k : ℝ) (a aθ aξ b bθ bξ cξ : ℝ → ℝ → ℝ) : Prop where
  /-- The leading term has the period `2 π`. -/
  periodic : ∀ θ ξ, a (θ + 2 * Real.pi) ξ = a θ ξ
  /-- The derivative of `a` with respect to `θ`. -/
  deriv_a_angle : ∀ θ ξ, HasDerivAt (fun θ => a θ ξ) (aθ θ ξ) θ
  /-- The derivative of `a` with respect to `ξ`. -/
  deriv_a_pitch : ∀ θ ξ, HasDerivAt (a θ) (aξ θ ξ) ξ
  /-- The derivative of `b` with respect to `θ`. -/
  deriv_b_angle : ∀ θ ξ, HasDerivAt (fun θ => b θ ξ) (bθ θ ξ) θ
  /-- The derivative of `b` with respect to `ξ`. -/
  deriv_b_pitch : ∀ θ ξ, HasDerivAt (b θ) (bξ θ ξ) ξ
  /-- The equation in the leading order. -/
  leading : ∀ θ, IsPitchAngleScattering (aξ θ) fun _ => 0
  /-- The equation in the next order. -/
  first : ∀ θ, IsPitchAngleScattering (bξ θ) fun ξ => k * ξ * aθ θ ξ
  /-- The equation that contains the radial drift. -/
  second : ∀ θ, IsPitchAngleScattering (cξ θ)
    fun ξ => k * ξ * bθ θ ξ + radialDriftAmplitude v Ω R ξ * Real.sin θ

variable {v Ω R k : ℝ} {a aθ aξ b bθ bξ cξ : ℝ → ℝ → ℝ}

/-- A function with the derivative `s` between `-1` and `1` is `s ξ` up to a constant on the closed
interval. -/
private lemma eq_linear_of_deriv {f f' : ℝ → ℝ} {s : ℝ} (hf : ∀ ξ, HasDerivAt f (f' ξ) ξ)
    (h : ∀ ξ ∈ Ioo (-1 : ℝ) 1, f' ξ = s) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    f ξ = f 0 + s * ξ := by
  have hd (x : ℝ) : HasDerivAt (fun ξ => f ξ - s * ξ) (f' x - s) x := by
    simpa using (hf x).fun_sub ((hasDerivAt_id' x).const_mul s)
  have h1 : EqOn (fun ξ => f ξ - s * ξ) (fun _ => f 0 - s * 0) (Ioo (-1) 1) := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv, h y hy, sub_self]; rfl) hx (by norm_num)
  have hc : Continuous fun ξ => f ξ - s * ξ :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h2 := h1.closure hc continuous_const
  rw [closure_Ioo (by norm_num)] at h2
  have h3 := h2 hξ
  simp only [mul_zero, sub_zero] at h3
  linarith

/-- The leading term does not depend on the pitch angle. -/
lemma IsCollisionalExpansion.leading_isotropic (h : IsCollisionalExpansion v Ω R k a aθ aξ b bθ
    bξ cξ) (θ : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) : a θ ξ = a θ 0 := by
  have h1 := eq_linear_of_deriv (h.deriv_a_pitch θ) (s := 0) (fun x hx => by
    have h2 : IsPitchAngleScattering (aξ θ) fun ξ => 0 * ξ := by simpa using h.leading θ
    rw [pitchAngleFlux_eq_zero h2 hx, neg_zero]) hξ
  simpa using h1

/-- The derivative of the leading term along the surface does not depend on the pitch angle. -/
private lemma IsCollisionalExpansion.angle_isotropic (h : IsCollisionalExpansion v Ω R k a aθ aξ b
    bθ bξ cξ) (θ : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) : aθ θ ξ = aθ θ 0 := by
  refine (h.deriv_a_angle θ ξ).unique ?_
  rw [show (fun θ => a θ ξ) = fun θ => a θ 0 from funext fun θ => h.leading_isotropic θ hξ]
  exact h.deriv_a_angle θ 0

/-- The second term is a parallel flow that is proportional to the gradient of the leading term
along the field. -/
lemma IsCollisionalExpansion.flow_eq (h : IsCollisionalExpansion v Ω R k a aθ aξ b bθ bξ cξ)
    (θ : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) : b θ ξ = b θ 0 - k * aθ θ 0 * ξ := by
  have hbξ : ∀ x ∈ Ioo (-1 : ℝ) 1, bξ θ x = -(k * aθ θ 0) := by
    intro x hx
    have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun ξ => (1 - ξ ^ 2) / 2 * bξ θ ξ +
        k * aθ θ 0 * ((1 - ξ ^ 2) / 2)) 0 y := by
      have h1 : HasDerivAt (fun ξ : ℝ => k * aθ θ 0 * ((1 - ξ ^ 2) / 2))
          (k * aθ θ 0 * (-(2 * y) / 2)) y := by
        simpa using ((((hasDerivAt_id' y).fun_pow 2).const_sub 1).div_const 2).const_mul
          (k * aθ θ 0)
      refine ((h.first θ y).fun_add h1).congr_deriv ?_
      simp only [h.angle_isotropic θ (Ioo_subset_Icc_self hy)]
      ring
    have hc : Continuous fun ξ => (1 - ξ ^ 2) / 2 * bξ θ ξ + k * aθ θ 0 * ((1 - ξ ^ 2) / 2) :=
      (continuous_iff_continuousAt.mpr fun y => (h.first θ y).continuousAt).add (by fun_prop)
    have h1 : EqOn (fun ξ => (1 - ξ ^ 2) / 2 * bξ θ ξ + k * aθ θ 0 * ((1 - ξ ^ 2) / 2))
        (fun _ => (1 - x ^ 2) / 2 * bξ θ x + k * aθ θ 0 * ((1 - x ^ 2) / 2)) (Ioo (-1) 1) :=
      fun y hy => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hd z hz).deriv) hy hx
    have h2 := h1.closure hc continuous_const
    rw [closure_Ioo (by norm_num)] at h2
    have h3 := h2 (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    norm_num at h3
    have h4 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h5 : (1 - x ^ 2) * (bξ θ x + k * aθ θ 0) = 0 := by linarith
    linarith [(mul_eq_zero.mp h5).resolve_left h4.ne']
  rw [eq_linear_of_deriv (h.deriv_b_pitch θ) hbξ hξ]
  ring

/-- The integral over the pitch angle of a flow `A ξ + D ξ²` and the radial drift with a factor
`S`. -/
private lemma integral_flow_add_drift (v Ω R A D S : ℝ) :
    ∫ ξ in (-1 : ℝ)..1, (A * ξ + D * ξ ^ 2 + radialDriftAmplitude v Ω R ξ * S) =
      2 / 3 * D + 4 * v ^ 2 / (3 * Ω * R) * S := by
  have hw : Continuous (radialDriftAmplitude v Ω R) := by
    unfold radialDriftAmplitude
    fun_prop
  have h8 : ∫ ξ in (-1 : ℝ)..1, radialDriftAmplitude v Ω R ξ = 4 * v ^ 2 / (3 * Ω * R) := by
    linear_combination 2 * average_radialDriftAmplitude v Ω R
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun ξ : ℝ => A * ξ + D * ξ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun ξ : ℝ =>
      radialDriftAmplitude v Ω R ξ * S).intervalIntegrable _ _),
    intervalIntegral.integral_add
    ((by fun_prop : Continuous fun ξ : ℝ => A * ξ).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun ξ : ℝ => D * ξ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_id, integral_pow, h8]
  norm_num
  ring

/-- The balance of the parallel flow and the radial drift, `k² a'' = 3 W sin θ` with the average
`W = 2 v² / (3 Ω R)` of the drift. -/
lemma IsCollisionalExpansion.hasDerivAt_angle (h : IsCollisionalExpansion v Ω R k a aθ aξ b bθ
    bξ cξ) (hk : k ≠ 0) (θ : ℝ) :
    HasDerivAt (fun θ => aθ θ 0) (2 * v ^ 2 / (Ω * R * k ^ 2) * Real.sin θ) θ := by
  -- the derivative of the flow
  have h1 (θ : ℝ) : aθ θ 0 = (b θ 0 - b θ 1) / k := by
    rw [h.flow_eq θ (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))]
    field_simp
    ring
  have h2 : HasDerivAt (fun θ => aθ θ 0) ((bθ θ 0 - bθ θ 1) / k) θ := by
    rw [funext h1]
    exact ((h.deriv_b_angle θ 0).fun_sub (h.deriv_b_angle θ 1)).div_const k
  set s := (bθ θ 0 - bθ θ 1) / k with hs
  have h3 (ξ : ℝ) (hξ : ξ ∈ Icc (-1 : ℝ) 1) : bθ θ ξ = bθ θ 0 - k * s * ξ := by
    refine (h.deriv_b_angle θ ξ).unique ?_
    rw [show (fun θ => b θ ξ) = fun θ => b θ 0 - k * aθ θ 0 * ξ from
      funext fun θ => h.flow_eq θ hξ]
    exact (h.deriv_b_angle θ 0).fun_sub ((h2.const_mul k).mul_const ξ)
  -- the conservation of particles in the third equation
  have h5 : EqOn (fun ξ => k * ξ * bθ θ ξ + radialDriftAmplitude v Ω R ξ * Real.sin θ)
      (fun ξ => (k * bθ θ 0) * ξ + (-(k ^ 2 * s)) * ξ ^ 2 +
        radialDriftAmplitude v Ω R ξ * Real.sin θ) (Icc (-1) 1) := fun ξ hξ => by
    simp only [h3 ξ hξ]
    ring
  have hc : Continuous fun ξ => (k * bθ θ 0) * ξ + (-(k ^ 2 * s)) * ξ ^ 2 +
      radialDriftAmplitude v Ω R ξ * Real.sin θ := by
    simp only [radialDriftAmplitude]
    fun_prop
  have h4 := (h.second θ).integral_eq_zero_of_continuousOn (hc.continuousOn.congr h5)
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le (by norm_num)]),
    integral_flow_add_drift] at h4
  refine h2.congr_deriv ?_
  have h9 : k ^ 2 * s = 2 * v ^ 2 / (Ω * R) * Real.sin θ := by
    have h10 : 4 * v ^ 2 / (3 * Ω * R) = 2 / 3 * (2 * v ^ 2 / (Ω * R)) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [h10] at h4
    linear_combination (-3 / 2) * h4
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  refine mul_left_cancel₀ hk2 ?_
  rw [h9]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- The leading term of the perturbation is `- 2 v² sin θ / (Ω R k²)` up to a constant. -/
lemma IsCollisionalExpansion.leading_eq (h : IsCollisionalExpansion v Ω R k a aθ aξ b bθ bξ cξ)
    (hk : k ≠ 0) (θ : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    a θ ξ = a 0 0 - 2 * v ^ 2 / (Ω * R * k ^ 2) * Real.sin θ := by
  set A := 2 * v ^ 2 / (Ω * R * k ^ 2) with hA
  have h1 (x : ℝ) : HasDerivAt (fun θ => aθ θ 0 + A * Real.cos θ) 0 x := by
    refine ((h.hasDerivAt_angle hk x).fun_add
      ((Real.hasDerivAt_cos x).const_mul A)).congr_deriv ?_
    rw [← hA]
    ring
  have h2 (x : ℝ) : aθ x 0 = aθ 0 0 + A - A * Real.cos x := by
    have h3 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).deriv) x 0
    simp only [Real.cos_zero, mul_one] at h3
    linarith
  have h3 (x : ℝ) : HasDerivAt (fun θ => a θ 0 - ((aθ 0 0 + A) * θ - A * Real.sin θ)) 0 x := by
    refine ((h.deriv_a_angle x 0).fun_sub (((hasDerivAt_id' x).const_mul (aθ 0 0 + A)).fun_sub
      ((Real.hasDerivAt_sin x).const_mul A))).congr_deriv ?_
    rw [h2]
    ring
  have h4 (x : ℝ) : a x 0 = a 0 0 + (aθ 0 0 + A) * x - A * Real.sin x := by
    have h5 := is_const_of_deriv_eq_zero (fun x => (h3 x).differentiableAt)
      (fun x => (h3 x).deriv) x 0
    simp only [Real.sin_zero, mul_zero, sub_zero] at h5
    linarith
  have h5 : aθ 0 0 + A = 0 := by
    have h6 := h.periodic 0 0
    rw [h4, zero_add, Real.sin_two_pi] at h6
    refine (mul_eq_zero.mp (?_ : (aθ 0 0 + A) * (2 * Real.pi) = 0)).resolve_right
      Real.two_pi_pos.ne'
    linarith
  rw [h.leading_isotropic θ hξ, h4, h5]
  ring

/-!

## C. The radial flux

-/

/-- **The collisional regime.** The average over the surface and the pitch angle of the radial flux
`w sin θ a` is `- (2 / 3) q² ρ²` with the gyroradius `ρ = v / Ω`. The radial flux in the leading
order is the product of this number, the collision rate, the density gradient and the distribution
function. -/
lemma IsCollisionalExpansion.flux_eq {q : ℝ} (hv : v ≠ 0) (hΩ : Ω ≠ 0) (hR : R ≠ 0) (hq : q ≠ 0)
    (h : IsCollisionalExpansion v Ω R (v / (q * R)) a aθ aξ b bθ bξ cξ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / 2 * ∫ ξ in (-1 : ℝ)..1,
        radialDriftAmplitude v Ω R ξ * Real.sin θ * a θ ξ =
      -(2 / 3 * q ^ 2 * (v / Ω) ^ 2) := by
  have hk : v / (q * R) ≠ 0 := div_ne_zero hv (mul_ne_zero hq hR)
  set A := 2 * v ^ 2 / (Ω * R * (v / (q * R)) ^ 2) with hA
  have h1 (θ : ℝ) : 1 / 2 * ∫ ξ in (-1 : ℝ)..1, radialDriftAmplitude v Ω R ξ * Real.sin θ * a θ ξ =
      2 * v ^ 2 / (3 * Ω * R) * (a 0 0 * Real.sin θ - A * Real.sin θ ^ 2) := by
    have h2 : ∫ ξ in (-1 : ℝ)..1, radialDriftAmplitude v Ω R ξ * Real.sin θ * a θ ξ =
        ∫ ξ in (-1 : ℝ)..1, radialDriftAmplitude v Ω R ξ *
          (Real.sin θ * (a 0 0 - A * Real.sin θ)) := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le (by norm_num)] at hξ
      simp only [h.leading_eq hk θ hξ, ← hA]
      ring
    rw [h2, intervalIntegral.integral_mul_const, ← mul_assoc, average_radialDriftAmplitude]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ => a 0 0 * Real.sin θ).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => A * Real.sin θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    integral_sin_sq]
  have hπ := Real.pi_ne_zero
  simp [hA]
  field_simp

/-- The average of `v_⊥² / Ω² = ρ² (1 - ξ²)` over the pitch angle, multiplied by one half of the
scattering rate, is the classical diffusion coefficient `ν ρ² / 3` at the speed `v`. The ratio of
the collisional and the classical diffusion coefficients is `2 q²`. -/
lemma collisional_div_classical {v Ω q ν : ℝ} (hv : v ≠ 0) (hΩ : Ω ≠ 0) (hν : ν ≠ 0) :
    ν * (2 / 3 * q ^ 2 * (v / Ω) ^ 2) /
      (ν / 2 * (1 / 2 * ∫ ξ in (-1 : ℝ)..1, (v / Ω) ^ 2 * (1 - ξ ^ 2))) = 2 * q ^ 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_pow]
  norm_num
  field_simp
  ring

end Plasma
