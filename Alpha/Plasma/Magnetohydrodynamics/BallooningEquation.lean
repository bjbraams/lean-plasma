/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Alpha.Plasma.Magnetohydrodynamics.Ballooning
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!

# The derivation of the ballooning equation

The potential energy of short-wavelength modes in a tokamak of large aspect ratio.

## i. Overview

The `s`–`α` model describes a tokamak with circular flux surfaces at large aspect ratio. This module
derives its equation for the perturbations of high toroidal mode number `n` from the potential
energy of ideal magnetohydrodynamics along a field line.

**The equilibrium.** The pressure gradient drives the Pfirsch–Schlüter current
`J_∥ = - 2 q p' cos θ / B`. If the gradient is steep then this current changes the radial derivative
of the poloidal field by `μ₀ J_∥`, while the poloidal field itself is not changed. The pitch
`ν = r B / (R B_p)` of the field lines then has the value `q` and the radial derivative

`∂ν/∂r = (q / r) (s - α cos θ)`, `s = r q' / q`, `α = - 2 μ₀ R q² p' / B²`.

**The perturbation.** The perturbation has the rapidly varying phase `n S`, where
`S = ζ - ∫ ν dθ` is constant on the field lines. The wave vector is perpendicular to the field and
has the poloidal component `- n q / r` and the radial component `- (n q / r) Λ` with
`Λ = s θ - α sin θ`.

**The energy.** For large `n` the displacement is `ξ = X b ⨯ k` with the amplitude `X` and the unit
vector `b` along the field, and the perpendicular field perturbation is `B (b ⬝ ∇X) b ⨯ k`. Terms of
relative order `1 / n` in the displacement remove the compression of the field and of the plasma,
and the remaining energy density is

`B² |k|² (b ⬝ ∇X)² / μ₀ - 2 (ξ ⬝ ∇p) (ξ ⬝ κ)`.

The term with the parallel current is zero. With the curvature `κ = - ∇R / R` and the derivative
`b ⬝ ∇ = (1 / (q R)) d/dθ` this is the energy density of the `s`–`α` model up to a constant factor.
The ballooning equation is the Euler equation of the energy.

The order in `1 / n` of the neglected terms is not estimated here. The form of the leading terms is
the starting point.

## ii. Key results

- `Plasma.parallelCurrent_eq` : The Pfirsch–Schlüter current.
- `Plasma.hasDerivAt_fieldLinePitch` : The local magnetic shear.
- `Plasma.integral_localShear` : The radial wave number.
- `Plasma.fieldLineEnergyDensity_eq` : The energy density along a field line.
- `Plasma.ballooningEnergy_add` : The change of the energy with the amplitude.
- `Plasma.ballooningEquation_iff` : The ballooning equation as the Euler equation.

## iii. Table of contents

- A. The local equilibrium
- B. The wave vector
- C. The energy along a field line
- D. The Euler equation

## iv. References

* J. W. Connor, R. J. Hastie and J. B. Taylor, Shear, periodicity, and plasma ballooning modes.
  [ref: connor_hastie_taylor_1978]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open MeasureTheory InnerProductSpace Matrix Space Set

/-!

## A. The local equilibrium

-/

/-- The parallel current at large aspect ratio. The current is free of divergence if
`∂J_∥/∂θ = 2 q p' sin θ / B`, where the right-hand side is the divergence of the diamagnetic current
in the toroidal field. The part with zero average is the Pfirsch–Schlüter current. -/
lemma parallelCurrent_eq {J : ℝ → ℝ} {q p' B : ℝ}
    (hJ : ∀ θ, HasDerivAt J (2 * q * p' * Real.sin θ / B) θ)
    (hmean : ∫ θ in (0 : ℝ)..2 * Real.pi, J θ = 0) (θ : ℝ) :
    J θ = -(2 * q * p' * Real.cos θ / B) := by
  have h1 (x : ℝ) : HasDerivAt (fun θ => J θ + 2 * q * p' / B * Real.cos θ) 0 x :=
    ((hJ x).fun_add ((Real.hasDerivAt_cos x).const_mul _)).congr_deriv (by ring)
  obtain ⟨c, h2⟩ : ∃ c, ∀ x, J x = c - 2 * q * p' / B * Real.cos x := by
    refine ⟨J 0 + 2 * q * p' / B, fun x => ?_⟩
    have h3 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).deriv) x 0
    simp only [Real.cos_zero, mul_one] at h3
    linarith
  simp only [h2] at hmean
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => 2 * q * p' / B * Real.cos x).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, intervalIntegral.integral_const] at hmean
  rw [Real.sin_two_pi, Real.sin_zero, sub_zero, sub_zero, mul_zero, sub_zero, smul_eq_mul]
    at hmean
  rw [h2, (mul_eq_zero.mp hmean).resolve_left Real.two_pi_pos.ne']
  ring

/-- The normalized pressure gradient `α = - 2 μ₀ R q² p' / B²`. -/
noncomputable def normalizedPressureGradient (𝓕 : FreeSpace) (R q p' B : ℝ) : ℝ :=
  -(2 * 𝓕.μ₀ * R * q ^ 2 * p' / B ^ 2)

/-- The local magnetic shear. The poloidal field `Bp` at the angle `θ` has the value `r B / (R q)`
on the surface. Its radial derivative is that of the cylindrical field plus `μ₀ J_∥` for the
Pfirsch–Schlüter current. Then the pitch `r B / (R Bp)` has the radial derivative
`(q / r) (s - α cos θ)` with `s = r q' / q`. -/
lemma hasDerivAt_fieldLinePitch {Bp q : ℝ → ℝ} {𝓕 : FreeSpace} {R B r q' p' θ : ℝ} (hB : B ≠ 0)
    (hR : R ≠ 0)
    (hr : r ≠ 0) (hq0 : q r ≠ 0) (hBp : Bp r = r * B / (R * q r))
    (hBp' : HasDerivAt Bp (B / (R * q r) - r * B * q' / (R * q r ^ 2) +
      𝓕.μ₀ * -(2 * q r * p' * Real.cos θ / B)) r) :
    HasDerivAt (fun r => r * B / (R * Bp r))
      (q r / r * (r * q' / q r - normalizedPressureGradient 𝓕 R (q r) p' B * Real.cos θ)) r := by
  have hBp0 : R * Bp r ≠ 0 := by
    rw [hBp]
    positivity
  have h1 := ((hasDerivAt_id' r).mul_const B).div (hBp'.const_mul R) hBp0
  refine h1.congr_deriv ?_
  rw [hBp, normalizedPressureGradient]
  field_simp
  ring

/-!

## B. The wave vector

-/

/-- The integral of the local shear along the field line. The phase `S = ζ - ∫ ν dθ` has the radial
derivative `- (q / r) Λ` with `Λ = s θ - α sin θ`. -/
lemma integral_localShear (q r s α θ : ℝ) :
    -∫ t in (0 : ℝ)..θ, q / r * (s - α * Real.cos t) = -(q / r * ballooningShear s α θ) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => α * Real.cos t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, intervalIntegral.integral_const,
    Real.sin_zero, ballooningShear, smul_eq_mul]
  ring

/-- The wave vector of the perturbation in the directions of the minor radius, the poloidal angle
and the field, with the poloidal component `kθ = - n q / r`. The component `kθ Λ` is radial. -/
noncomputable def ballooningWaveVector (kθ s α θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[kθ * ballooningShear s α θ, kθ, 0]

/-- The unit vector along the field. At large aspect ratio this is the toroidal direction. -/
noncomputable def localFieldDirection : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The curvature of the field lines, `- ∇R / R`, with the components `- cos θ / R` in the direction
of the minor radius and `sin θ / R` in the poloidal direction. -/
noncomputable def localCurvature (R θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(Real.cos θ / R), Real.sin θ / R, 0]

/-- The pressure gradient in the direction of the minor radius. -/
noncomputable def localPressureGradient (p' : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p', 0, 0]

/-!

## C. The energy along a field line

-/

/-- The energy density of a perturbation with the wave vector `k` and the amplitude `X` along the
field line, to leading order in the mode number. The displacement is `ξ = X b ⨯ k`, the
perpendicular field perturbation is `Q = B X' b ⨯ k` with the derivative `X'` along the field, and
`σ = J_∥ / B`. The terms are those of the potential energy of ideal magnetohydrodynamics without
compression. -/
noncomputable def fieldLineEnergyDensity (𝓕 : FreeSpace) (B σ : ℝ)
    (k gp κ : EuclideanSpace ℝ (Fin 3))
    (X X' : ℝ) : ℝ :=
  ‖(B * X') • (localFieldDirection ⨯ₑ₃ k)‖ ^ 2 / 𝓕.μ₀ -
    2 * ⟪X • (localFieldDirection ⨯ₑ₃ k), gp⟫_ℝ * ⟪X • (localFieldDirection ⨯ₑ₃ k), κ⟫_ℝ -
      σ * ⟪X • (localFieldDirection ⨯ₑ₃ k),
        (B • localFieldDirection) ⨯ₑ₃ ((B * X') • (localFieldDirection ⨯ₑ₃ k))⟫_ℝ

/-- The energy density in the local equilibrium. With the derivative `X' / (q R)` along the field it
is proportional to the energy density of the `s`–`α` model. The parallel current does not
contribute. -/
lemma fieldLineEnergyDensity_eq {𝓕 : FreeSpace} {B R q : ℝ} (hB : B ≠ 0) (hR : R ≠ 0)
    (hq : q ≠ 0) (σ p' kθ s θ X X' : ℝ) :
    fieldLineEnergyDensity 𝓕 B σ
        (ballooningWaveVector kθ s (normalizedPressureGradient 𝓕 R q p' B) θ)
        (localPressureGradient p') (localCurvature R θ) X (X' / (q * R)) =
      B ^ 2 * kθ ^ 2 / (𝓕.μ₀ * q ^ 2 * R ^ 2) *
        ((1 + ballooningShear s (normalizedPressureGradient 𝓕 R q p' B) θ ^ 2) * X' ^ 2 -
          normalizedPressureGradient 𝓕 R q p' B * (Real.cos θ +
            ballooningShear s (normalizedPressureGradient 𝓕 R q p' B) θ * Real.sin θ) *
              X ^ 2) := by
  have hμ := 𝓕.μ₀_ne_zero
  set α := normalizedPressureGradient 𝓕 R q p' B with hα
  set Λ := ballooningShear s α θ with hΛ
  have hp : p' = -(α * B ^ 2 / (2 * 𝓕.μ₀ * R * q ^ 2)) := by
    rw [hα, normalizedPressureGradient]
    field_simp
  rw [fieldLineEnergyDensity, ← real_inner_self_eq_norm_sq]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply,
    smul_eq_mul, ballooningWaveVector, localFieldDirection, localCurvature, localPressureGradient,
    ← hΛ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hp]
  field_simp
  ring

/-- The energy of a perturbation along the field line between the angles `a` and `b` is proportional
to the energy of the `s`–`α` model. -/
lemma integral_fieldLineEnergyDensity {𝓕 : FreeSpace} {B R q : ℝ} (hB : B ≠ 0) (hR : R ≠ 0)
    (hq : q ≠ 0) (σ p' kθ s a b : ℝ) (X X' : ℝ → ℝ) :
    ∫ θ in a..b, fieldLineEnergyDensity 𝓕 B σ
        (ballooningWaveVector kθ s (normalizedPressureGradient 𝓕 R q p' B) θ)
        (localPressureGradient p') (localCurvature R θ) (X θ) (X' θ / (q * R)) =
      B ^ 2 * kθ ^ 2 / (𝓕.μ₀ * q ^ 2 * R ^ 2) *
        ballooningEnergy s (normalizedPressureGradient 𝓕 R q p' B) a b X X' := by
  rw [ballooningEnergy, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ =>
    fieldLineEnergyDensity_eq hB hR hq σ p' kθ s θ _ _

/-!

## D. The Euler equation

-/

variable {s α a b : ℝ} {X X' L Y Y' : ℝ → ℝ}

/-- The energy of the amplitude `X + t Y`, where `Y` vanishes at the ends of the interval. The term
of first order in `t` contains the left-hand side
`((1 + Λ²) X')' + α (cos θ + Λ sin θ) X` of the ballooning equation, with the derivative `L` of
`(1 + Λ²) X'`. -/
lemma ballooningEnergy_add (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX' : Continuous X')
    (hL : ∀ θ, HasDerivAt (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ) (L θ) θ)
    (hLc : Continuous L) (hY : ∀ θ, HasDerivAt Y (Y' θ) θ) (hY' : Continuous Y') (ha : Y a = 0)
    (hb : Y b = 0) (t : ℝ) :
    ballooningEnergy s α a b (fun θ => X θ + t * Y θ) (fun θ => X' θ + t * Y' θ) =
      ballooningEnergy s α a b X X' - 2 * t * (∫ θ in a..b,
        Y θ * (L θ + α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ)) +
          t ^ 2 * ballooningEnergy s α a b Y Y' := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun θ => (hX θ).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun θ => (hY θ).continuousAt
  have hΛ : Continuous (ballooningShear s α) := by
    unfold ballooningShear
    fun_prop
  have h1 : ∫ θ in a..b, ((1 + ballooningShear s α θ ^ 2) * X' θ * Y' θ + L θ * Y θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ * Y θ)
      (fun θ _ => ((hL θ).fun_mul (hY θ)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ * Y' θ +
        L θ * Y θ).intervalIntegrable _ _), ha, hb, mul_zero, mul_zero, sub_zero]
  have i1 : IntervalIntegrable (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ ^ 2 -
      α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (1 + ballooningShear s α θ ^ 2) * Y' θ ^ 2 -
      α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * Y θ ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ * Y' θ +
      L θ * Y θ) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => Y θ * (L θ + α * (Real.cos θ +
      ballooningShear s α θ * Real.sin θ) * X θ)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : ballooningEnergy s α a b (fun θ => X θ + t * Y θ) (fun θ => X' θ + t * Y' θ) =
      ∫ θ in a..b, (((1 + ballooningShear s α θ ^ 2) * X' θ ^ 2 -
        α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ ^ 2) +
        2 * t * ((1 + ballooningShear s α θ ^ 2) * X' θ * Y' θ + L θ * Y θ) -
        2 * t * (Y θ * (L θ + α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ)) +
        t ^ 2 * ((1 + ballooningShear s α θ ^ 2) * Y' θ ^ 2 -
          α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * Y θ ^ 2)) := by
    rw [ballooningEnergy]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [h2, intervalIntegral.integral_add ((i1.add (i3.const_mul _)).sub (i4.const_mul _))
    (i2.const_mul _), intervalIntegral.integral_sub (i1.add (i3.const_mul _)) (i4.const_mul _),
    intervalIntegral.integral_add i1 (i3.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, mul_zero,
    add_zero,
    ballooningEnergy, ballooningEnergy]

/-- **The ballooning equation.** The energy is stationary at the amplitude `X`, for all smooth
changes `Y` with compact support between the angles `a` and `b`, if and only if
`((1 + Λ²) X')' + α (cos θ + Λ sin θ) X = 0` between these angles. -/
lemma ballooningEquation_iff (hab : a < b) (hX : ∀ θ, HasDerivAt X (X' θ) θ)
    (hX' : Continuous X')
    (hL : ∀ θ, HasDerivAt (fun θ => (1 + ballooningShear s α θ ^ 2) * X' θ) (L θ) θ)
    (hLc : Continuous L) :
    (∀ Y : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y → HasCompactSupport Y →
        tsupport Y ⊆ Ioo a b → HasDerivAt (fun t => ballooningEnergy s α a b
          (fun θ => X θ + t * Y θ) (fun θ => X' θ + t * deriv Y θ)) 0 0) ↔
      ∀ θ ∈ Ioo a b, L θ + α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ = 0 := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun θ => (hX θ).continuousAt
  set F : ℝ → ℝ := fun θ =>
    L θ + α * (Real.cos θ + ballooningShear s α θ * Real.sin θ) * X θ with hF
  have hFc : Continuous F := by
    simp only [hF, ballooningShear]
    fun_prop
  -- the derivative of the energy
  have key (Y : ℝ → ℝ) (hY : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y) (hs : tsupport Y ⊆ Ioo a b) :
      HasDerivAt (fun t => ballooningEnergy s α a b (fun θ => X θ + t * Y θ)
        (fun θ => X' θ + t * deriv Y θ)) (-2 * ∫ θ in a..b, Y θ * F θ) 0 := by
    have hY0 (x : ℝ) (hx : x ∉ Ioo a b) : Y x = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hx (hs h)
    have h1 := ballooningEnergy_add (s := s) (α := α) (a := a) (b := b) hX hX' hL hLc
      (fun θ => ((hY.differentiable (by simp)) θ).hasDerivAt) (hY.continuous_deriv (by simp))
      (hY0 a fun h => lt_irrefl _ h.1) (hY0 b fun h => lt_irrefl _ h.2)
    rw [funext h1]
    have h2 := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const
      (∫ θ in a..b, Y θ * F θ)).const_sub (ballooningEnergy s α a b X X')
    refine (h2.fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const
      (ballooningEnergy s α a b Y (deriv Y)))).congr_deriv ?_
    simp
  constructor
  · intro h
    have h1 : ∀ᵐ x, x ∈ Ioo a b → F x = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hFc.locallyIntegrable.locallyIntegrableOn _) fun Y hY hYc hs => ?_
      have h2 := (key Y hY hs).unique (h Y hY hYc hs)
      have h3 : ∫ x, Y x • F x = ∫ θ in a..b, Y θ * F θ := by
        rw [intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · rfl
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (Ioo_subset_Ioc_self (hs h)), zero_mul]
      rw [h3]
      linarith
    -- a continuous function that is zero almost everywhere on an open set
    have h2 : F =ᵐ[volume.restrict (Ioo a b)] fun _ => 0 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr h1
    exact Measure.eqOn_open_of_ae_eq h2 isOpen_Ioo hFc.continuousOn continuousOn_const
  · intro h Y hY _ hs
    refine (key Y hY hs).congr_deriv ?_
    have h1 : ∫ θ in a..b, Y θ * F θ = 0 := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => by
        rw [show F θ = 0 from h θ hθ, mul_zero]
    rw [h1, mul_zero]

end Plasma
