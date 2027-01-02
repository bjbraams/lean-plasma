/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Alpha.ClassicalMechanics.Pendulum.SimplePendulum.PeriodIntegral
public import Alpha.Plasma.Reconnection.MagneticIsland
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Rutherford's growth of a magnetic island

A resistive magnetic island grows linearly in time.

## i. Overview

Near a resonant surface `x = 0` the helical flux of a magnetic island is
`ψ = a x² / 2 - b cos α` with the helical angle `α`. The amplitude `b` grows slowly, so that the
inertia of the plasma is negligible. The perturbed current density is then constant on the surfaces
of constant helical flux, and it is a function `J(Ω)` of the normalized flux
`Ω = a x² / (2 b) - cos α`. The center of the island is at `Ω = -1` and the separatrix at `Ω = 1`.

Let `φ` be the stream function of the flow. Ohm's law with the resistivity `η` is

`-b' cos α + (∂_x φ ∂_α ψ - ∂_α φ ∂_x ψ) = η J(Ω)`.

Here `J` is the component of the current density along the unit vector `e` in the direction of
symmetry if the magnetic field across `e` is `e ⨯ ∇ψ`, so that `μ₀ J` is the Laplacian of `ψ`. With
the convention `∇ψ ⨯ e` of `Plasma.IsReducedMHD` it is the opposite of that component. Rutherford's
law does not depend on this choice.

Ohm's law is not required on the separatrix. There the flow is singular as long as the island grows:
at the X-points the bracket vanishes, and with a finite current density on the separatrix a periodic
stream function that is smooth across it exists only for `b' = 0`.

The integral over a flux surface with the weight `1 / |∂_x ψ|` removes the stream function. The
current density is therefore

`J(Ω) = -(b' / η) S₁(Ω) / S₀(Ω)`, `S₀ = ∫ dα / √(Ω + cos α)`, `S₁ = ∫ cos α dα / √(Ω + cos α)`.

The perturbed flux is taken as constant in the island. Let the solution outside the island have the
tearing index `Δ'`, that is the ratio of the jump of the derivative of the perturbed flux to its
value. The jump is the integral of `μ₀ J` over `x`, so that

`∫ cos α ∫ μ₀ J dx dα = -π Δ' b`.

The result is Rutherford's law: the full width `w = 4 √(b / a)` of the island grows linearly in
time,

`dw/dt = C (η / μ₀) Δ'`, `C = √2 π / A`, `A = ∫ S₁² / S₀ dΩ`, where `Ω` ranges from `-1` to `∞`.

## ii. Key results

- `Plasma.surfaceIntegral`, `Plasma.surfaceIntegralCos` : The flux-surface integrals `S₀` and `S₁`.
- `Plasma.averaged_ohmsLaw` : Ohm's law averaged over a flux surface.
- `Plasma.rutherfordIntegral`, `Plasma.rutherfordIntegral_pos` : The integral `A`.
- `Plasma.integral_current_eq` : The projection of the current density in terms of `A`.
- `Plasma.rutherford_growth` : The growth of the island.

## iii. Table of contents

- A. The flux-surface integrals
- B. The average of Ohm's law
- C. Rutherford's integral
- D. The integral over the island
- E. The growth of the island

## iv. References

* P. H. Rutherford, Nonlinear growth of the tearing mode. [ref: rutherford_1973]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open ClassicalMechanics.SimplePendulum

open MeasureTheory Set Filter Topology

/-!

## A. The flux-surface integrals

-/

/-- The integral `S₀` of `1 / √(Ω + cos α)` over the part of the flux surface with `x > 0`. The
square root of a negative number is zero, so only angles on the surface contribute. -/
noncomputable def surfaceIntegral (Ω : ℝ) : ℝ :=
  ∫ α in Ioc (-Real.pi) Real.pi, (√(Ω + Real.cos α))⁻¹

/-- The integral `S₁` of `cos α / √(Ω + cos α)` over the part of the flux surface with `x > 0`. -/
noncomputable def surfaceIntegralCos (Ω : ℝ) : ℝ :=
  ∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * (√(Ω + Real.cos α))⁻¹

variable {Ω : ℝ}

/-- The integrand is that of a pendulum with the parameter `(1 + Ω) / 2`. -/
private lemma inv_sqrt_add_cos (Ω α : ℝ) : (√(Ω + Real.cos α))⁻¹ =
    (√2)⁻¹ * (√((1 + Ω) / 2 - Real.sin (α / 2) ^ 2))⁻¹ := by
  have h1 := Real.cos_two_mul (α / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  rw [← mul_inv, ← Real.sqrt_mul two_pos.le]
  congr 2
  linarith [Real.sin_sq_add_cos_sq (α / 2)]

/-- The integral `S₀` in terms of the period integral of a pendulum. -/
lemma surfaceIntegral_eq (Ω : ℝ) :
    surfaceIntegral Ω = (√2)⁻¹ * pendulumIntegral ((1 + Ω) / 2) := by
  simp only [surfaceIntegral, inv_sqrt_add_cos]
  rw [integral_const_mul, pendulumIntegral]

/-- The integrand of `S₀` is integrable on every flux surface other than the separatrix. -/
lemma integrableOn_surfaceIntegral (h : -1 < Ω) (h1 : Ω ≠ 1) :
    IntegrableOn (fun α => (√(Ω + Real.cos α))⁻¹) (Ioc (-Real.pi) Real.pi) := by
  simp only [inv_sqrt_add_cos]
  exact (integrableOn_pendulumIntegral (by linarith) fun h2 => h1 (by linarith)).const_mul _

/-- The integrand of `S₁` is integrable on every flux surface other than the separatrix. -/
lemma integrableOn_surfaceIntegralCos (h : -1 < Ω) (h1 : Ω ≠ 1) :
    IntegrableOn (fun α => Real.cos α * (√(Ω + Real.cos α))⁻¹) (Ioc (-Real.pi) Real.pi) :=
  (integrableOn_surfaceIntegral h h1).bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun α => Real.abs_cos_le_one α)

/-- The integral `S₀` is positive and at most `2 π / √|Ω - 1|`. -/
lemma surfaceIntegral_mem_Ioc (h : -1 < Ω) (h1 : Ω ≠ 1) :
    surfaceIntegral Ω ∈ Ioc 0 (2 * Real.pi * (√|Ω - 1|)⁻¹) := by
  have hπ := Real.pi_pos
  have h2 : 0 < (√2 : ℝ)⁻¹ := by positivity
  rw [surfaceIntegral_eq]
  rcases h1.lt_or_gt with h3 | h3
  · have h4 := pendulumIntegral_mem_Icc (k := (1 + Ω) / 2) (by linarith) (by linarith)
    refine ⟨mul_pos h2 (by linarith [h4.1]), (mul_le_mul_of_nonneg_left h4.2 h2.le).trans_eq ?_⟩
    rw [abs_of_neg (by linarith), show 1 - (1 + Ω) / 2 = -(Ω - 1) / 2 by ring,
      Real.sqrt_div (by linarith)]
    field_simp
  · have h4 := pendulumIntegral_mem_Icc_of_one_lt (k := (1 + Ω) / 2) (by linarith)
    have h5 : 0 < 2 * Real.pi / √((1 + Ω) / 2) :=
      div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    refine ⟨mul_pos h2 (h5.trans_le h4.1), (mul_le_mul_of_nonneg_left h4.2 h2.le).trans_eq ?_⟩
    rw [abs_of_pos (by linarith), show (1 + Ω) / 2 - 1 = (Ω - 1) / 2 by ring,
      Real.sqrt_div (by linarith)]
    field_simp

/-- The absolute value of `S₁` is at most `S₀`. -/
lemma abs_surfaceIntegralCos_le (h : -1 < Ω) (h1 : Ω ≠ 1) :
    |surfaceIntegralCos Ω| ≤ surfaceIntegral Ω := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_surfaceIntegral h h1) (.of_forall fun α => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.abs_cos_le_one α)

/-- Outside the separatrix a constant can be subtracted in the integral `S₁`. -/
private lemma surfaceIntegralCos_eq (h : 1 < Ω) : surfaceIntegralCos Ω =
    ∫ α in -Real.pi..Real.pi, Real.cos α * ((√(Ω + Real.cos α))⁻¹ - (√Ω)⁻¹) := by
  have hπ := Real.pi_pos
  have hc : Continuous fun α => Real.cos α * (√(Ω + Real.cos α))⁻¹ :=
    Real.continuous_cos.mul (Continuous.inv₀ (by fun_prop) fun α =>
      (Real.sqrt_pos.mpr (by linarith [Real.neg_one_le_cos α])).ne')
  simp only [mul_sub]
  have hc' : Continuous fun α => Real.cos α * (√Ω)⁻¹ := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, integral_cos, surfaceIntegralCos,
    intervalIntegral.integral_of_le (by linarith)]
  simp

/-- Outside the separatrix `S₁` is negative. -/
lemma surfaceIntegralCos_neg (h : 1 < Ω) : surfaceIntegralCos Ω < 0 := by
  have hπ := Real.pi_pos
  have hpos (α : ℝ) : 0 < Ω + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hΩ : 0 < Ω := by linarith
  have hc : Continuous fun α => Real.cos α * ((√(Ω + Real.cos α))⁻¹ - (√Ω)⁻¹) :=
    Real.continuous_cos.mul ((Continuous.inv₀ (by fun_prop) fun α =>
      (Real.sqrt_pos.mpr (hpos α)).ne').sub continuous_const)
  rw [surfaceIntegralCos_eq h]
  have h0 : ∫ _ in -Real.pi..Real.pi, (0 : ℝ) = 0 := by simp
  rw [← h0]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    hc.continuousOn continuousOn_const (fun α _ => ?_) ⟨0, ⟨by linarith, hπ.le⟩, ?_⟩
  · rcases le_total 0 (Real.cos α) with h1 | h1
    · refine mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr ?_)
      exact inv_anti₀ (Real.sqrt_pos.mpr hΩ) (Real.sqrt_le_sqrt (by linarith))
    · refine mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr ?_)
      exact inv_anti₀ (Real.sqrt_pos.mpr (hpos α)) (Real.sqrt_le_sqrt (by linarith))
  · rw [Real.cos_zero, one_mul, sub_neg]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hΩ) (Real.sqrt_lt_sqrt hΩ.le (by linarith))

/-- Far from the island `S₁` is at most of the order of `Ω ^ (-3 / 2)`. -/
private lemma abs_surfaceIntegralCos_le_rpow (h : 2 ≤ Ω) :
    |surfaceIntegralCos Ω| ≤ 4 * Real.pi * Ω ^ (-(3 / 2) : ℝ) := by
  have hπ := Real.pi_pos
  have hΩ : 0 < Ω := by linarith
  have hs : 0 < √Ω := Real.sqrt_pos.mpr hΩ
  have hpow : Ω ^ (-(3 / 2) : ℝ) = (√Ω)⁻¹ * Ω⁻¹ := by
    rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hΩ, Real.rpow_neg hΩ.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
  rw [surfaceIntegralCos_eq (by linarith)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun α => Real.cos α * ((√(Ω + Real.cos α))⁻¹ - (√Ω)⁻¹))
    (C := 2 * Ω ^ (-(3 / 2) : ℝ)) fun α _ => by
      have hc := abs_le.mp (Real.abs_cos_le_one α)
      have hpos : 0 < Ω + Real.cos α := by linarith
      have hs' : 0 < √(Ω + Real.cos α) := Real.sqrt_pos.mpr hpos
      have h2 : Ω / 2 ≤ √(Ω + Real.cos α) * (√Ω + √(Ω + Real.cos α)) := by
        have := Real.mul_self_sqrt hpos.le
        nlinarith [mul_pos hs' hs]
      have h3 : (√(Ω + Real.cos α))⁻¹ - (√Ω)⁻¹ =
          -(Real.cos α / (√Ω * (√(Ω + Real.cos α) * (√Ω + √(Ω + Real.cos α))))) := by
        have e1 := Real.mul_self_sqrt hpos.le
        have e2 := Real.mul_self_sqrt hΩ.le
        field_simp
        linear_combination e2 - e1
      rw [Real.norm_eq_abs, abs_mul, h3, abs_neg, abs_div, abs_of_pos (a := √Ω * _) (by positivity),
        hpow]
      have h4 := Real.abs_cos_le_one α
      calc |Real.cos α| * (|Real.cos α| / (√Ω * (√(Ω + Real.cos α) * (√Ω + √(Ω + Real.cos α)))))
          ≤ 1 * (1 / (√Ω * (Ω / 2))) := by gcongr
        _ = 2 * ((√Ω)⁻¹ * Ω⁻¹) := by field_simp
  rw [Real.norm_eq_abs] at h1
  refine h1.trans_eq ?_
  rw [abs_of_pos (by linarith)]
  ring

/-!

## B. The average of Ohm's law

-/

/-- The derivative of the flux `a x² / 2 - b cos α` with respect to the angle. -/
private lemma deriv_islandFunction_angle (a b x α : ℝ) :
    deriv (fun α => islandFunction a b x α) α = b * Real.sin α := by
    refine HasDerivAt.deriv ?_
    refine (((Real.hasDerivAt_cos α).const_mul b).const_sub (a * x ^ 2 / 2)).congr_deriv ?_
    ring

/-- The derivative of the flux `a x² / 2 - b cos α` with respect to `x`. -/
private lemma deriv_islandFunction_fst (a b x α : ℝ) :
    deriv (fun x => islandFunction a b x α) x = a * x := by
    refine HasDerivAt.deriv ?_
    refine ((((hasDerivAt_pow 2 x).const_mul a).div_const 2).sub_const
      (b * Real.cos α)).congr_deriv ?_
    push_cast
    ring

/-- The derivative of a function of two variables along the curve `(x α, α)`. -/
private lemma hasDerivAt_along_graph {φ : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {x' α : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x α, α)) (hx : HasDerivAt x x' α) :
    HasDerivAt (fun α => φ (x α) α) (deriv (fun y => φ y α) (x α) * x' + deriv (φ (x α)) α) α := by
  have e1 := hφ.hasFDerivAt
  have e2 : HasDerivAt (fun α => (x α, α)) (x', (1 : ℝ)) α := hx.prodMk (hasDerivAt_id' α)
  have e3 := HasFDerivAt.comp_hasDerivAt (f := fun α => (x α, α)) α e1 e2
  have e4 : HasDerivAt (fun y => (y, α)) ((1 : ℝ), (0 : ℝ)) (x α) :=
    (hasDerivAt_id' (x α)).prodMk (hasDerivAt_const (x α) α)
  have e5 : HasDerivAt (fun β => (x α, β)) ((0 : ℝ), (1 : ℝ)) α :=
    (hasDerivAt_const α (x α)).prodMk (hasDerivAt_id' α)
  have e6 := (HasFDerivAt.comp_hasDerivAt (f := fun y => (y, α)) (x α) e1 e4).deriv
  have e7 := (HasFDerivAt.comp_hasDerivAt (f := fun β => (x α, β)) α e1 e5).deriv
  change deriv (fun y => φ y α) (x α) = _ at e6
  change deriv (fun β => φ (x α) β) α = _ at e7
  refine e3.congr_deriv ?_
  rw [e6, e7, show ((x', (1 : ℝ)) : ℝ × ℝ) = x' • ((1 : ℝ), (0 : ℝ)) +
    (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- A flux surface inside the separatrix meets the axis `x = 0` only at the angles
`± arccos (-Ω)`. -/
private lemma mem_arccos_of_add_cos_eq_zero {α : ℝ} (hα : α ∈ Ioo (-Real.pi) Real.pi)
    (h0 : Ω + Real.cos α = 0) : α ∈ ({Real.arccos (-Ω), -Real.arccos (-Ω)} : Set ℝ) := by
  have h2 : Real.arccos (-Ω) = |α| := by
    rw [show -Ω = Real.cos α by linarith, ← Real.cos_abs, Real.arccos_cos (abs_nonneg α)
      (abs_le.mpr ⟨hα.1.le, hα.2.le⟩)]
  rw [h2, mem_insert_iff, mem_singleton_iff]
  rcases abs_choice α with h3 | h3 <;> rw [h3] <;> simp

/-- Ohm's law gives the derivative with respect to the angle of the difference of the stream
function on the two sides `x = ± c √(Ω + cos α)` of a flux surface, with `c = √(2 b / a)`. -/
private lemma hasDerivAt_streamFunction_difference {a b b' η α : ℝ} {φ : ℝ → ℝ → ℝ} {J : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΩ : Ω ≠ 1)
    (hφ : ∀ x, islandFunction a b x α ≠ b → DifferentiableAt ℝ (Function.uncurry φ) (x, α))
    (hohm : ∀ x, islandFunction a b x α ≠ b → -(b' * Real.cos α) +
      (deriv (fun x => φ x α) x * deriv (fun α => islandFunction a b x α) α -
        deriv (φ x) α * deriv (fun x => islandFunction a b x α) x) =
          η * J (islandFunction a b x α / b))
    (h0 : 0 < Ω + Real.cos α) :
    HasDerivAt (fun α => φ (√(2 * b / a) * √(Ω + Real.cos α)) α -
        φ (-(√(2 * b / a) * √(Ω + Real.cos α))) α)
      (-(2 / (a * √(2 * b / a))) * (b' * (Real.cos α * (√(Ω + Real.cos α))⁻¹) +
        η * J Ω * (√(Ω + Real.cos α))⁻¹)) α := by
  set c := √(2 * b / a) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * b / a := Real.sq_sqrt (by positivity)
  have hX : HasDerivAt (fun α => c * √(Ω + Real.cos α))
      (c * (-Real.sin α / (2 * √(Ω + Real.cos α)))) α :=
    (((Real.hasDerivAt_cos α).const_add Ω).sqrt h0.ne').const_mul c
  set r := √(Ω + Real.cos α) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0
  have hr2 : r ^ 2 = Ω + Real.cos α := Real.sq_sqrt h0.le
  have hflux {x : ℝ} (hx : x ^ 2 = c ^ 2 * r ^ 2) : islandFunction a b x α / b = Ω := by
    rw [islandFunction, hx, hc2, hr2]
    field_simp
    ring
  -- The points of the surface are not on the separatrix.
  have hne {x : ℝ} (hx : x ^ 2 = c ^ 2 * r ^ 2) : islandFunction a b x α ≠ b := fun h1 => by
    rw [← hflux hx, h1, div_self hb.ne'] at hΩ
    exact hΩ rfl
  have k1 := hasDerivAt_along_graph (hφ _ (hne (by ring))) hX
  have k2 := hasDerivAt_along_graph (x := fun α => -(c * √(Ω + Real.cos α)))
    (hφ _ (hne (by ring))) hX.fun_neg
  rw [← hr] at k1 k2
  have o1 := hohm (c * r) (hne (by ring))
  have o2 := hohm (-(c * r)) (hne (by ring))
  rw [deriv_islandFunction_angle, deriv_islandFunction_fst, hflux (by ring)] at o1 o2
  refine (k1.sub k2).congr_deriv ?_
  generalize deriv (fun y => φ y α) (c * r) = u₁ at *
  generalize deriv (fun y => φ y α) (-(c * r)) = u₂ at *
  generalize deriv (φ (c * r)) α = v₁ at *
  generalize deriv (φ (-(c * r))) α = v₂ at *
  have hb2 : 2 * b = c ^ 2 * a := by rw [hc2]; field_simp
  field_simp
  linear_combination (-2) * o1 - 2 * o2 + (u₁ + u₂) * Real.sin α * hb2

/-- The flux-surface average of Ohm's law. The flux is `ψ = a x² / 2 - b cos α`, the perturbed flux
`-b cos α` changes at the rate `-b' cos α`, and `φ` is the stream function of the flow. The current
density depends only on the normalized flux `Ω`. The average removes the stream function. Nothing is
assumed on the separatrix `Ω = 1`. -/
lemma averaged_ohmsLaw {a b b' η : ℝ} {φ : ℝ → ℝ → ℝ} {J : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hφ : ∀ x α, islandFunction a b x α ≠ b →
      DifferentiableAt ℝ (Function.uncurry φ) (x, α))
    (hper : ∀ x ≠ 0, φ x (-Real.pi) = φ x Real.pi)
    (hohm : ∀ x α, islandFunction a b x α ≠ b → -(b' * Real.cos α) +
      (deriv (fun x => φ x α) x * deriv (fun α => islandFunction a b x α) α -
        deriv (φ x) α * deriv (fun x => islandFunction a b x α) x) =
          η * J (islandFunction a b x α / b))
    (h : -1 < Ω) (h1 : Ω ≠ 1) :
    b' * surfaceIntegralCos Ω = -(η * J Ω * surfaceIntegral Ω) := by
  have hπ := Real.pi_pos
  set c := √(2 * b / a) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * b / a := Real.sq_sqrt (by positivity)
  set X : ℝ → ℝ := fun α => c * √(Ω + Real.cos α) with hX
  have hXc : Continuous X := by fun_prop
  -- The difference of the values of the stream function on the two sides of the island.
  set D : ℝ → ℝ := fun α => φ (X α) α - φ (-X α) α with hD
  -- There is no point of the flux surface near an angle with `Ω + cos α < 0`.
  have hev {α : ℝ} (h0 : Ω + Real.cos α < 0) : D =ᶠ[𝓝 α] fun _ => 0 := by
    have h2 : ∀ᶠ β in 𝓝 α, Ω + Real.cos β < 0 :=
      (by fun_prop : Continuous fun β => Ω + Real.cos β).continuousAt.eventually (gt_mem_nhds h0)
    filter_upwards [h2] with β hβ
    simp [hD, hX, Real.sqrt_eq_zero_of_nonpos hβ.le]
  -- The points of the flux surface are not on the separatrix, where `φ` may be singular.
  have hne {α x : ℝ} (h0 : 0 ≤ Ω + Real.cos α) (hx : x ^ 2 = X α ^ 2) :
      islandFunction a b x α ≠ b := fun h2 => h1 (by
    rw [islandFunction, hx, hX, mul_pow, hc2, Real.sq_sqrt h0] at h2
    field_simp at h2
    linarith)
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun α => by
    rcases lt_or_ge (Ω + Real.cos α) 0 with h0 | h0
    · exact continuousAt_const.congr (hev h0).symm
    · exact (ContinuousAt.comp (f := fun α => (X α, α)) (hφ _ _ (hne h0 rfl)).continuousAt
        (hXc.prodMk continuous_id).continuousAt).sub
          (ContinuousAt.comp (f := fun α => (-X α, α)) (hφ _ _ (hne h0 (neg_sq _))).continuousAt
            (hXc.neg.prodMk continuous_id).continuousAt)
  have hderiv : ∀ α ∈ Ioo (-Real.pi) Real.pi \ {Real.arccos (-Ω), -Real.arccos (-Ω)},
      HasDerivAt D (-(2 / (a * c)) * (b' * (Real.cos α * (√(Ω + Real.cos α))⁻¹) +
        η * J Ω * (√(Ω + Real.cos α))⁻¹)) α := by
    intro α hα
    rcases lt_trichotomy (Ω + Real.cos α) 0 with h0 | h0 | h0
    · refine ((hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq (hev h0)).congr_deriv ?_
      simp [Real.sqrt_eq_zero_of_nonpos h0.le]
    · exact absurd (mem_arccos_of_add_cos_eq_zero hα.1 h0) hα.2
    · exact hasDerivAt_streamFunction_difference ha hb h1 (fun x => hφ x α)
        (fun x => hohm x α) h0
  have hi := ((integrableOn_surfaceIntegralCos h h1).const_mul b').add
    ((integrableOn_surfaceIntegral h h1).const_mul (η * J Ω))
  have hint : IntervalIntegrable (fun α => -(2 / (a * c)) *
      (b' * (Real.cos α * (√(Ω + Real.cos α))⁻¹) + η * J Ω * (√(Ω + Real.cos α))⁻¹)) volume
      (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hi.const_mul _)
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le D _
    (by linarith : -Real.pi ≤ Real.pi) ((countable_singleton _).insert _) hDc.continuousOn
    hderiv hint
  have hends : D Real.pi - D (-Real.pi) = 0 := by
    have h2 : X (-Real.pi) = X Real.pi := by simp [hX]
    rcases eq_or_ne (X Real.pi) 0 with h3 | h3
    · simp [hD, h2, h3]
    · simp only [hD, h2, hper _ h3, hper _ (neg_ne_zero.mpr h3), sub_self]
  rw [hends, intervalIntegral.integral_const_mul, mul_eq_zero, or_iff_right
    (neg_ne_zero.mpr (by positivity)), intervalIntegral.integral_of_le (by linarith),
    integral_add ((integrableOn_surfaceIntegralCos h h1).const_mul b')
      ((integrableOn_surfaceIntegral h h1).const_mul (η * J Ω)), integral_const_mul,
    integral_const_mul] at hftc
  rw [surfaceIntegralCos, surfaceIntegral]
  linarith

/-!

## C. Rutherford's integral

-/

/-- The integral `A = ∫ S₁² / S₀ dΩ` over all flux surfaces. -/
noncomputable def rutherfordIntegral : ℝ :=
  ∫ Ω in Ioi (-1 : ℝ), surfaceIntegralCos Ω ^ 2 / surfaceIntegral Ω

/-- The integrand of `S₀` as a function of two variables is measurable. -/
private lemma measurable_kernel : Measurable fun p : ℝ × ℝ => (√(p.1 + Real.cos p.2))⁻¹ := by
  fun_prop

/-- The flux-surface integrals are measurable functions of the flux. -/
private lemma stronglyMeasurable_surfaceIntegrals :
    StronglyMeasurable surfaceIntegral ∧ StronglyMeasurable surfaceIntegralCos :=
  ⟨measurable_kernel.stronglyMeasurable.integral_prod_right',
    StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ =>
      Real.cos p.2 * (√(p.1 + Real.cos p.2))⁻¹)
        ((Measurable.mul (by fun_prop) measurable_kernel).stronglyMeasurable)⟩

/-- Almost all flux surfaces are different from the separatrix. -/
private lemma ae_ne_one : ∀ᵐ Ω ∂volume.restrict (Ioi (-1 : ℝ)), -1 < Ω ∧ Ω ≠ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with Ω h1 h2 using ⟨h1, h2⟩

/-- The integral `S₁` is an integrable function of the flux. -/
private lemma integrableOn_abs_surfaceIntegralCos :
    IntegrableOn (fun Ω => |surfaceIntegralCos Ω|) (Ioi (-1)) := by
  have hmeas := stronglyMeasurable_surfaceIntegrals.2
  have hsplit : Ioi (-1 : ℝ) = Ioc (-1) 2 ∪ Ioi 2 :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hroot : IntegrableOn (fun Ω : ℝ => (√|Ω - 1|)⁻¹) (Ioc (-1) 2) := by
      have hpow (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume a b :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h1 : IntegrableOn (fun Ω : ℝ => (√|Ω - 1|)⁻¹) (Ioc (-1) 1) := by
        have h2 := (hpow 2 0).comp_sub_left 1
        rw [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero,
          intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h2
        refine h2.congr_fun (fun Ω hΩ => ?_) measurableSet_Ioc
        have h3 : 0 ≤ 1 - Ω := by linarith [hΩ.2]
        simp only
        rw [Real.rpow_neg h3, ← Real.sqrt_eq_rpow, abs_sub_comm, abs_of_nonneg h3]
      have h4 : IntegrableOn (fun Ω : ℝ => (√|Ω - 1|)⁻¹) (Ioc 1 2) := by
        have h2 := (hpow 0 1).comp_sub_right 1
        rw [zero_add, one_add_one_eq_two,
          intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h2
        refine h2.congr_fun (fun Ω hΩ => ?_) measurableSet_Ioc
        have h3 : 0 ≤ Ω - 1 := by linarith [hΩ.1]
        simp only
        rw [Real.rpow_neg h3, ← Real.sqrt_eq_rpow, abs_of_nonneg h3]
      rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
      exact h1.union h4
    refine Integrable.mono' (hroot.const_mul (2 * Real.pi)) hmeas.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with Ω h1 h2
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_surfaceIntegralCos_le h1.1 h2).trans (surfaceIntegral_mem_Ioc h1.1 h2).2
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
      two_pos).const_mul (4 * Real.pi)) hmeas.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Ω h1
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_surfaceIntegralCos_le_rpow (mem_Ioi.mp h1).le

/-- The integrand of Rutherford's integral is integrable. -/
lemma integrableOn_rutherfordIntegral :
    IntegrableOn (fun Ω => surfaceIntegralCos Ω ^ 2 / surfaceIntegral Ω) (Ioi (-1)) := by
  obtain ⟨m0, m1⟩ := stronglyMeasurable_surfaceIntegrals
  refine Integrable.mono' integrableOn_abs_surfaceIntegralCos
    ((m1.measurable.pow_const 2).div m0.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_ne_one] with Ω ⟨h1, h2⟩
  have h3 := (surfaceIntegral_mem_Ioc h1 h2).1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, abs_pow, div_le_iff₀ h3, sq]
  exact mul_le_mul_of_nonneg_left (abs_surfaceIntegralCos_le h1 h2) (abs_nonneg _)

/-- Rutherford's integral is positive. -/
lemma rutherfordIntegral_pos : 0 < rutherfordIntegral := by
  rw [rutherfordIntegral, setIntegral_pos_iff_support_of_nonneg_ae ?_
    integrableOn_rutherfordIntegral]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (1 : ℝ)) fun Ω hΩ => ⟨?_, ?_⟩)
    · simp
    · have h1 : (1 : ℝ) < Ω := hΩ
      exact div_ne_zero (pow_ne_zero 2 (surfaceIntegralCos_neg h1).ne)
        (surfaceIntegral_mem_Ioc (by linarith) h1.ne').1.ne'
    · have h1 : (1 : ℝ) < Ω := hΩ
      exact mem_Ioi.mpr (by linarith)
  · filter_upwards [ae_ne_one] with Ω ⟨h1, h2⟩
    exact div_nonneg (sq_nonneg _) (surfaceIntegral_mem_Ioc h1 h2).1.le

/-!

## D. The integral over the island

-/

/-- The integral over `x` of a function of the normalized flux at a fixed angle. -/
private lemma integral_flux_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ → ℝ) (α : ℝ) :
    ∫ x, F (islandFunction a b x α / b) =
      √(2 * b / a) * ∫ Ω in Ioi (-1 : ℝ), F Ω * (√(Ω + Real.cos α))⁻¹ := by
  set c := √(2 * b / a) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * b / a := Real.sq_sqrt (by positivity)
  have hform (x : ℝ) : islandFunction a b x α / b = |x| ^ 2 / c ^ 2 - Real.cos α := by
    rw [islandFunction, sq_abs, hc2]
    field_simp
  simp only [hform]
  rw [integral_comp_abs (f := fun x => F (x ^ 2 / c ^ 2 - Real.cos α))]
  -- The substitution `Ω = x² / c² - cos α`.
  have himage : (fun x => x ^ 2 / c ^ 2 - Real.cos α) '' Ioi 0 = Ioi (-Real.cos α) := by
    ext Ω
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < x ^ 2 / c ^ 2 := div_pos (pow_pos hx 2) (pow_pos hc0 2)
      simp only [mem_Ioi]
      linarith
    · intro hΩ
      have h1 : 0 < Ω + Real.cos α := by linarith [mem_Ioi.mp hΩ]
      refine ⟨c * √(Ω + Real.cos α), mul_pos hc0 (Real.sqrt_pos.mpr h1), ?_⟩
      simp only [mul_pow, Real.sq_sqrt h1.le]
      field_simp
      ring
  have hinj : InjOn (fun x => x ^ 2 / c ^ 2 - Real.cos α) (Ioi 0) := by
    intro x hx y hy hxy
    have h1 : x ^ 2 = y ^ 2 := by
      have h2 : x ^ 2 / c ^ 2 = y ^ 2 / c ^ 2 := by simpa using hxy
      field_simp at h2
      exact h2
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).mp h1
  have hsub : ∫ Ω in Ioi (-1 : ℝ), F Ω * (√(Ω + Real.cos α))⁻¹ =
      ∫ Ω in Ioi (-Real.cos α), F Ω * (√(Ω + Real.cos α))⁻¹ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi (by linarith [Real.cos_le_one α])) fun Ω hΩ => ?_
    have h1 : Ω + Real.cos α ≤ 0 := by linarith [not_lt.mp hΩ.2]
    rw [Real.sqrt_eq_zero_of_nonpos h1, inv_zero, mul_zero]
  rw [hsub, ← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun x => 2 * x / c ^ 2) (fun x _ => by
      refine HasDerivAt.hasDerivWithinAt ?_
      refine (((hasDerivAt_pow 2 x).div_const (c ^ 2)).sub_const (Real.cos α)).congr_deriv ?_
      push_cast
      ring) hinj, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have h1 : √(x ^ 2 / c ^ 2 - Real.cos α + Real.cos α) = x / c := by
    rw [sub_add_cancel, ← div_pow, Real.sqrt_sq (by positivity)]
  simp only [h1, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

/-- The projection on `cos α` of the function `S₁ / S₀` of the flux, integrated over the island and
its exterior, is `√(2 b / a)` times Rutherford's integral. -/
lemma integral_current_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        surfaceIntegralCos (islandFunction a b x α / b) /
          surfaceIntegral (islandFunction a b x α / b) =
      √(2 * b / a) * rutherfordIntegral := by
  obtain ⟨m0, m1⟩ := stronglyMeasurable_surfaceIntegrals
  set F : ℝ → ℝ := fun Ω => surfaceIntegralCos Ω / surfaceIntegral Ω with hF
  have hFm : Measurable F := m1.measurable.div m0.measurable
  set G : ℝ → ℝ → ℝ := fun Ω α => F Ω * (Real.cos α * (√(Ω + Real.cos α))⁻¹) with hG
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    ((hFm.comp measurable_fst).mul
      (Measurable.mul (by fun_prop) measurable_kernel)).stronglyMeasurable
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (-1 : ℝ))).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_ne_one] with Ω ⟨h1, h2⟩
      exact (integrableOn_surfaceIntegralCos h1 h2).const_mul (F Ω)
    · refine Integrable.mono' integrableOn_abs_surfaceIntegralCos
        (hGm.norm.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_ne_one] with Ω ⟨h1, h2⟩
      have h3 := (surfaceIntegral_mem_Ioc h1 h2).1
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun α => norm_nonneg _)]
      calc ∫ α in Ioc (-Real.pi) Real.pi, ‖Function.uncurry G (Ω, α)‖
          ≤ ∫ α in Ioc (-Real.pi) Real.pi, |F Ω| * (√(Ω + Real.cos α))⁻¹ := by
            refine integral_mono ((integrableOn_surfaceIntegralCos h1 h2).const_mul (F Ω)).norm
              ((integrableOn_surfaceIntegral h1 h2).const_mul _) fun α => ?_
            simp only [Function.uncurry, hG, Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (Ω + Real.cos α)))]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (Real.abs_cos_le_one α)
        _ = |surfaceIntegralCos Ω| := by
            rw [integral_const_mul, ← surfaceIntegral, hF, abs_div, abs_of_pos h3,
              div_mul_cancel₀ _ h3.ne']
  have h1 (α : ℝ) : Real.cos α * ∫ x, F (islandFunction a b x α / b) =
      √(2 * b / a) * ∫ Ω in Ioi (-1 : ℝ), G Ω α := by
    rw [integral_flux_eq ha hb, mul_left_comm, ← integral_const_mul]
    congr 2
    funext Ω
    simp only [hG]
    ring
  change ∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x, F (islandFunction a b x α / b) = _
  simp only [h1]
  rw [integral_const_mul, ← integral_integral_swap hGi, rutherfordIntegral]
  congr 2
  funext Ω
  simp only [hG]
  rw [integral_const_mul, ← surfaceIntegralCos, hF]
  ring

/-!

## E. The growth of the island

-/

/-- On a line of constant `α` the normalized flux takes a given value at isolated points only. -/
private lemma ae_islandFunction_div_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α y : ℝ) :
    ∀ᵐ x, islandFunction a b x α / b ≠ y := by
  have hfin : {x | islandFunction a b x α / b = y}.Countable := by
    refine ((countable_singleton (-√(2 * b * (y + Real.cos α) / a))).insert
      (√(2 * b * (y + Real.cos α) / a))).mono fun x hx => ?_
    have h1 : x ^ 2 = 2 * b * (y + Real.cos α) / a := by
      have h2 : islandFunction a b x α / b = y := hx
      rw [islandFunction, div_eq_iff hb.ne'] at h2
      rw [eq_div_iff ha.ne']
      linarith
    rw [mem_insert_iff, mem_singleton_iff, ← h1, Real.sqrt_sq_eq_abs]
    rcases abs_choice x with h3 | h3 <;> rw [h3] <;> simp
  exact ae_iff.mpr (by simpa using hfin.measure_zero volume)

/-- **Rutherford's law.** Let the helical flux be `ψ = a x² / 2 - b(t) cos α` with `b(t) > 0`, let
Ohm's law hold away from the separatrix with a current density `J` that is a function of the
normalized flux, with the sign of `μ₀ J = ∇²ψ`, and let the current in the island give the jump `Δ'`
of the logarithmic derivative of the perturbed flux outside the island. Then the full width of the
island grows at the rate `(√2 π / A) (η / μ₀) Δ'`, where `A` is Rutherford's integral. The rate does
not depend on the width. -/
theorem rutherford_growth {𝓕 : FreeSpace} {a b' η Δ' t : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {J : ℝ → ℝ}
    (ha : 0 < a) (hη : 0 < η) (hb : 0 < b t) (hb' : HasDerivAt b b' t)
    (hφ : ∀ x α, islandFunction a (b t) x α ≠ b t →
      DifferentiableAt ℝ (Function.uncurry φ) (x, α))
    (hper : ∀ x ≠ 0, φ x (-Real.pi) = φ x Real.pi)
    (hohm : ∀ x α, islandFunction a (b t) x α ≠ b t → -(b' * Real.cos α) +
      (deriv (fun x => φ x α) x * deriv (fun α => islandFunction a (b t) x α) α -
        deriv (φ x) α * deriv (fun x => islandFunction a (b t) x α) x) =
          η * J (islandFunction a (b t) x α / b t))
    (hmatch : ∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
      𝓕.μ₀ * J (islandFunction a (b t) x α / b t) = -(Real.pi * (Δ' * b t))) :
    HasDerivAt (fun t => 2 * islandHalfWidth a (b t))
      (√2 * Real.pi / rutherfordIntegral * (η / 𝓕.μ₀ * Δ')) t := by
  have hμ := 𝓕.μ₀_pos
  have hA := rutherfordIntegral_pos
  have hJ {Ω : ℝ} (h1 : -1 < Ω) (h2 : Ω ≠ 1) :
      𝓕.μ₀ * J Ω = -(𝓕.μ₀ * b' / η) * (surfaceIntegralCos Ω / surfaceIntegral Ω) := by
    have h3 := averaged_ohmsLaw ha hb hφ hper hohm h1 h2
    have h4 := (surfaceIntegral_mem_Ioc h1 h2).1.ne'
    field_simp
    linear_combination h3
  have hinner (α : ℝ) : ∫ x, 𝓕.μ₀ * J (islandFunction a (b t) x α / b t) =
      -(𝓕.μ₀ * b' / η) * ∫ x, surfaceIntegralCos (islandFunction a (b t) x α / b t) /
        surfaceIntegral (islandFunction a (b t) x α / b t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    -- The center of the island and the separatrix are met only at isolated points.
    have hroots := ae_islandFunction_div_ne ha hb α
    filter_upwards [hroots 1, hroots (-1)] with x h1 h2
    refine hJ (lt_of_le_of_ne ?_ h2.symm) h1
    rw [le_div_iff₀ hb, islandFunction]
    nlinarith [Real.cos_le_one α, mul_nonneg ha.le (sq_nonneg x)]
  simp only [hinner, mul_left_comm (Real.cos _)] at hmatch
  rw [integral_const_mul, integral_current_eq ha hb] at hmatch
  have hw : HasDerivAt (fun t => 2 * islandHalfWidth a (b t))
      (2 * (2 * (b' / a / (2 * √(b t / a))))) t :=
    (((hb'.div_const a).sqrt (div_pos hb ha).ne').const_mul 2).const_mul 2
  refine hw.congr_deriv ?_
  have hs : √(2 * b t / a) = √2 * √(b t / a) := by
    rw [← Real.sqrt_mul two_pos.le, mul_div_assoc]
  have hs0 : 0 < √(b t / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hs2 : b t = a * √(b t / a) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hb ha).le]
    field_simp
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [hs] at hmatch
  generalize √(b t / a) = r at *
  rw [hs2] at hmatch
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have hmatch' : b' * 𝓕.μ₀ * √2 * rutherfordIntegral = Real.pi * Δ' * a * r * η := by
    have hr := hs0.ne'
    field_simp at hmatch
    linear_combination (-1) * hmatch
  field_simp
  linear_combination √2 * hmatch' - b' * 𝓕.μ₀ * rutherfordIntegral * h22

end Plasma
