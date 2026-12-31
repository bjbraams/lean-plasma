/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Transport.RadialBalance
public import Alpha.Plasma.Waves.WaveEnergy
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The heating profile of an absorbed wave

The power that a beam of waves deposits along a ray.

## i. Overview

A beam of waves with the cross section `A(l)` carries the power `W(l)` at the distance `l` along a
ray. The plasma absorbs the power `P` per unit of volume, and the power in the beam decreases,

`dW/dl = -A P`.

The power that is absorbed between two points is thus the difference of the power at these points.
If the absorbed power is proportional to the power in the beam, `A P = α W`, then the power
decreases as `exp (-τ)` with the optical depth `τ = ∫ α dl`.

Let the ray cross the surfaces of constant `r`, and let `Q(r)` be the absorbed power per unit of the
label `r`. Then `Q(r) |dr/dl| = A P` on the ray, because the heat is spread over each surface. The
power deposited between two surfaces is the integral of `Q`. This is proved for the part of a ray on
which it runs inward. A ray that leaves the plasma again crosses each surface twice, and `Q` is then
the sum over the crossings, which is not treated. With this source in the radial heat
balance, the heat flux through a surface in a steady state is the power absorbed inside.

The absorbed power density comes from the dissipative part of the dielectric tensor. It is an input
here, and the rays and the fields are given.

## ii. Key results

- `Plasma.IsWavePowerBalance` : The balance of the power in the beam.
- `Plasma.IsWavePowerBalance.integral_eq` : The absorbed power.
- `Plasma.IsWavePowerBalance.eq_exp` : The exponential decrease.
- `Plasma.IsWavePowerBalance.integral_heating_profile` : The heating profile.
- `Plasma.IsWavePowerBalance.steady_flux` : The heat flux in a steady state.

## iii. Table of contents

- A. The power along a ray
- B. The heating profile

## iv. References

* T. H. Stix, Waves in Plasmas. [ref: stix_1992]
* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The power along a ray

-/

/-- The power `W` in a beam with the cross section `A` decreases by the absorbed power density `P`
along the ray. -/
def IsWavePowerBalance (W A P : ℝ → ℝ) : Prop := ∀ l, HasDerivAt W (-(A l * P l)) l

namespace IsWavePowerBalance

variable {W A P : ℝ → ℝ}

/-- The power absorbed between two points of the ray is the difference of the power in the beam. -/
lemma integral_eq (h : IsWavePowerBalance W A P) (hcont : Continuous fun l => A l * P l)
    (l₀ l₁ : ℝ) : ∫ l in l₀..l₁, A l * P l = W l₀ - W l₁ := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l₀) (b := l₁)
    (fun l _ => h l) (hcont.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h1
  linarith

/-- In a medium with a Hermitian dielectric tensor along the ray the power in the beam is constant.
-/
lemma eq_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (𝓕 : Electromagnetism.FreeSpace) (ω : ℝ)
    {K : ℝ → Matrix n n ℂ} {E : ℝ → n → ℂ}
    (h : IsWavePowerBalance W A fun l => absorbedPower 𝓕 ω (K l) (E l))
    (hK : ∀ l, (K l).IsHermitian) (l₀ l₁ : ℝ) : W l₀ = W l₁ := by
  have h1 (l : ℝ) : HasDerivAt W 0 l := by
    have h2 : HasDerivAt W (-(A l * absorbedPower 𝓕 ω (K l) (E l))) l := h l
    rwa [absorbedPower_of_isHermitian 𝓕 ω _ _ (hK l), mul_zero, neg_zero] at h2
  exact is_const_of_deriv_eq_zero (fun l => (h1 l).differentiableAt) (fun l => (h1 l).deriv) l₀ l₁

/-- If the absorption is proportional to the power in the beam, with the coefficient `α` per unit of
length, then the power decreases exponentially with the optical depth. -/
lemma eq_exp (h : IsWavePowerBalance W A P) {α : ℝ → ℝ} (hα : Continuous α)
    (habs : ∀ l, A l * P l = α l * W l) (l₀ l : ℝ) :
    W l = W l₀ * Real.exp (-∫ x in l₀..l, α x) := by
  have hτ (l : ℝ) : HasDerivAt (fun l => ∫ x in l₀..l, α x) (α l) l :=
    (hα.integral_hasStrictDerivAt l₀ l).hasDerivAt
  have h1 (l : ℝ) : HasDerivAt (fun l => W l * Real.exp (∫ x in l₀..l, α x)) 0 l := by
    refine ((h l).fun_mul (hτ l).exp).congr_deriv ?_
    rw [habs]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun l => (h1 l).differentiableAt)
    (fun l => (h1 l).deriv) l l₀
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-!

## B. The heating profile

-/

/-- Let `Q` be the absorbed power per unit of the surface label, and let `ρ(l)` be the label at the
distance `l` on the ray, with the derivative `ρ'`. If the power absorbed on a part of the ray is
spread over the surfaces that it crosses inward, and none is absorbed where it runs outward, then
the integral of `Q` between two surfaces is the power that the beam loses between them. -/
lemma integral_heating_profile (h : IsWavePowerBalance W A P)
    (hcont : Continuous fun l => A l * P l) {Q ρ ρ' : ℝ → ℝ} (hQ : Continuous Q)
    (hρ : ∀ l, HasDerivAt ρ (ρ' l) l) (hρ' : Continuous ρ')
    (hspread : ∀ l, Q (ρ l) * -ρ' l = A l * P l) (l₀ l₁ : ℝ) :
    ∫ r in ρ l₁..ρ l₀, Q r = W l₀ - W l₁ := by
  rw [← h.integral_eq hcont, intervalIntegral.integral_symm,
    ← intervalIntegral.integral_comp_mul_deriv (f := ρ) (fun l _ => hρ l) hρ'.continuousOn hQ,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun l _ => ?_
  simp only [Function.comp_apply, ← hspread]
  ring

/-- In a steady state of the radial heat balance, with the absorbed power of a ray that ends on the
axis as the only source, the heat flux through the surface at `ρ(l₀)` is the power that the beam
loses after it enters this surface. -/
lemma steady_flux (h : IsWavePowerBalance W A P) (hcont : Continuous fun l => A l * P l)
    {Q ρ ρ' : ℝ → ℝ} (hQ : Continuous Q) (hρ : ∀ l, HasDerivAt ρ (ρ' l) l) (hρ' : Continuous ρ')
    (hspread : ∀ l, Q (ρ l) * -ρ' l = A l * P l) {l₀ l₁ : ℝ} (haxis : ρ l₁ = 0)
    {U G : ℝ → ℝ → ℝ} (hbal : IsRadialBalance U G fun _ => Q) {t : ℝ}
    (hsteady : ∀ r, deriv (fun t => U t r) t = 0) : G t (ρ l₀) = W l₀ - W l₁ := by
  rw [hbal.steady_flux_eq hsteady, ← h.integral_heating_profile hcont hQ hρ hρ' hspread, haxis]

end IsWavePowerBalance

end Plasma
