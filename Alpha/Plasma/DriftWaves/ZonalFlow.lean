/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.HasegawaMima
/-!

# Zonal flows in drift-wave turbulence

Flows that depend only on the radial coordinate and their exchange of energy with waves.

## i. Overview

A potential that does not depend on `y` gives an electric drift in the `y` direction, a zonal flow.
The electrons cannot respond to such a potential by motion along the magnetic field. In the modified
Hasegawa–Mima equation the average over `y` is therefore removed from the electron response and the
generalized vorticity is `w = Δφ - σ (φ - ⟨φ⟩)`. The number `σ` is the square of the ratio of the
unit of length and the ion sound gyroradius.

The modified equation conserves `∫ (|∇φ|² + σ (φ - ⟨φ⟩)²) / 2` and `∫ w² / 2`. The zonal potential
no longer contributes to the energy by its square, only by its gradient.

The zonal velocity `V = ∂⟨φ⟩/∂x` changes by the Reynolds stress, `∂V/∂t = ∂⟨∂ₓφ ∂_yφ⟩/∂x`. The drift
velocity is `(-∂_yφ, ∂ₓφ)`, so that the right-hand side is minus the divergence of the stress
`⟨v_x v_y⟩`. The energy gained by the zonal flow is lost by the fluctuations.

## ii. Key results

- `Plasma.IsModifiedHasegawaMima` : The modified equation.
- `Plasma.IsModifiedHasegawaMima.energy_eq`, `Plasma.IsModifiedHasegawaMima.enstrophy_eq` : The
  invariants.
- `Plasma.zonalEnergy`, `Plasma.fluctuationEnergy` : The energies of the zonal flow and of the
  fluctuations.
- `Plasma.IsModifiedHasegawaMima.dt_zonalVelocity` : The equation for the zonal velocity.
- `Plasma.IsModifiedHasegawaMima.hasDerivAt_zonalEnergy`,
  `Plasma.IsModifiedHasegawaMima.hasDerivAt_fluctuationEnergy` : The exchange of energy.

## iii. Table of contents

- A. The modified equation
- B. The invariants
- C. The zonal velocity
- D. The exchange of energy

## iv. References

* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane

variable {σ κ : ℝ} {φ : PeriodicPlane}

/-!

## A. The modified equation

-/

/-- The part `φ - ⟨φ⟩` of the potential with zero average over `y`. -/
noncomputable def fluctuation (φ : PeriodicPlane) : PeriodicPlane := φ - average φ

/-- The zonal velocity `∂⟨φ⟩/∂x`. -/
noncomputable def zonalVelocity (φ : PeriodicPlane) : PeriodicPlane := dx (average φ)

/-- The generalized vorticity `Δφ - σ (φ - ⟨φ⟩)`. -/
noncomputable def modifiedVorticity (σ : ℝ) (φ : PeriodicPlane) : PeriodicPlane :=
  laplacian φ - σ • fluctuation φ

/-- The Hasegawa–Mima equation without the zonal average in the electron response. -/
def IsModifiedHasegawaMima (σ κ : ℝ) (φ : PeriodicPlane) : Prop :=
  dt (modifiedVorticity σ φ) + bracket φ (modifiedVorticity σ φ) - κ • dy φ = 0

/-- The average of the fluctuation is zero. -/
@[simp] lemma average_fluctuation (φ : PeriodicPlane) : average (fluctuation φ) = 0 := by
  rw [fluctuation, map_sub, average_average, sub_self]

/-!

## B. The invariants

-/

/-- The energy `∫ (|∇φ|² + σ (φ - ⟨φ⟩)²) / 2` at the time `t`. -/
noncomputable def modifiedHasegawaMimaEnergy (σ : ℝ) (φ : PeriodicPlane) (t : ℝ) : ℝ :=
  integral t (dx φ * dx φ + dy φ * dy φ + σ • (fluctuation φ * fluctuation φ)) / 2

/-- The enstrophy `∫ w² / 2` at the time `t`, where `w` is the modified vorticity. -/
noncomputable def modifiedHasegawaMimaEnstrophy (σ : ℝ) (φ : PeriodicPlane) (t : ℝ) : ℝ :=
  integral t (modifiedVorticity σ φ * modifiedVorticity σ φ) / 2

/-- The energy `∫ V² / 2` of the zonal flow at the time `t`. -/
noncomputable def zonalEnergy (φ : PeriodicPlane) (t : ℝ) : ℝ :=
  integral t (zonalVelocity φ * zonalVelocity φ) / 2

/-- The energy of the fluctuations at the time `t`. -/
noncomputable def fluctuationEnergy (σ : ℝ) (φ : PeriodicPlane) (t : ℝ) : ℝ :=
  integral t (dx (fluctuation φ) * dx (fluctuation φ) + dy (fluctuation φ) * dy (fluctuation φ) +
    σ • (fluctuation φ * fluctuation φ)) / 2

namespace IsModifiedHasegawaMima

/-- The energy `∫ (|∇φ|² + σ (φ - ⟨φ⟩)²) / 2` is constant. -/
lemma energy_eq (h : IsModifiedHasegawaMima σ κ φ) (t t' : ℝ) :
    modifiedHasegawaMimaEnergy σ φ t = modifiedHasegawaMimaEnergy σ φ t' := by
  refine congrArg (· / 2) ?_
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  set K := algebraMap ℝ PeriodicPlane κ
  have hK : dy K = 0 := dy.map_algebraMap κ
  set N := fluctuation φ with hN
  set w := modifiedVorticity σ φ with hw
  set S := algebraMap ℝ PeriodicPlane σ with hS
  have hS0 : dt S = 0 := dt.map_algebraMap σ
  have heq : dt (dx φ * dx φ + dy φ * dy φ + σ • (N * N)) =
      -(σ • (average φ * dt N) + σ • (average φ * dt N)) +
      dx (φ * dt (dx φ) + φ * dt (dx φ) + φ * φ * dy w) +
        dy (φ * dt (dy φ) + φ * dt (dy φ) - φ * φ * dx w - K * (φ * φ)) := by
    have h1 := h
    rw [IsModifiedHasegawaMima, Algebra.smul_def, ← hw, bracket] at h1
    have h2 : dt w = dt (dx (dx φ)) + dt (dy (dy φ)) - S * dt N := by
      rw [hw, modifiedVorticity, laplacian, Algebra.smul_def, ← hS, map_sub, map_add, dt_mul, hS0]
      ring
    have h3 : N = φ - average φ := hN
    simp only [Algebra.smul_def, ← hS, map_add, map_sub, dt_mul, dx_mul, dy_mul, dx_dt, dy_dt,
      dy_dx, hK, hS0]
    linear_combination (-(φ + φ)) * h1 + (φ + φ) * h2 + S * (dt N + dt N) * h3
  have h4 : average (dt N) = 0 := by rw [average_dt, average_fluctuation, map_zero]
  have h5 := hasDerivAt_integral_of_eq heq t
  simpa only [map_neg, map_add, map_smul, integral_average_mul_eq_zero φ h4, smul_zero, add_zero,
    neg_zero] using h5

/-- The enstrophy `∫ w² / 2` is constant. -/
lemma enstrophy_eq (h : IsModifiedHasegawaMima σ κ φ) (t t' : ℝ) :
    modifiedHasegawaMimaEnstrophy σ φ t = modifiedHasegawaMimaEnstrophy σ φ t' := by
  refine congrArg (· / 2) ?_
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  set K := algebraMap ℝ PeriodicPlane κ
  have hK : dy K = 0 := dy.map_algebraMap κ
  have hK' : dx K = 0 := dx.map_algebraMap κ
  set N := fluctuation φ with hN
  set w := modifiedVorticity σ φ with hw
  set S := algebraMap ℝ PeriodicPlane σ with hS
  have hS0 : dy S = 0 := dy.map_algebraMap σ
  have heq : dt (w * w) = 0 + dx (dy φ * (w * w) + K * (dx φ * dy φ + dx φ * dy φ)) +
      dy (K * (dy φ * dy φ - dx φ * dx φ - S * (N * N)) - dx φ * (w * w)) := by
    have h1 := h
    rw [IsModifiedHasegawaMima, Algebra.smul_def, ← hw, bracket] at h1
    have h2 : w = dx (dx φ) + dy (dy φ) - S * N := by
      rw [hw, modifiedVorticity, laplacian, Algebra.smul_def]
    have h3 : dy N = dy φ := by rw [hN, fluctuation, map_sub, dy_average, sub_zero]
    simp only [map_add, map_sub, dt_mul, dx_mul, dy_mul, dy_dx, hK, hK', hS0, h3]
    linear_combination (w + w) * h1 + (K * dy φ + K * dy φ) * h2
  simpa using hasDerivAt_integral_of_eq heq t

/-!

## C. The zonal velocity

-/

/-- Two functions are equal if their doubles are equal. -/
private lemma eq_of_add_self_eq {f g : PeriodicPlane} (h : f + f = g + g) : f = g := by
  ext q
  have h1 := congrArg (fun f : PeriodicPlane => f q) h
  simp only [PeriodicPlane.add_apply] at h1
  linarith

/-- The average flux of vorticity is the derivative of the Reynolds stress. -/
lemma average_dy_mul_modifiedVorticity (σ : ℝ) (φ : PeriodicPlane) :
    average (dy φ * modifiedVorticity σ φ) = dx (average (dx φ * dy φ)) := by
  set N := fluctuation φ with hN
  have h3 : dy N = dy φ := by rw [hN, fluctuation, map_sub, dy_average, sub_zero]
  have h1 : dy φ * modifiedVorticity σ φ + dy φ * modifiedVorticity σ φ =
      dx (dx φ * dy φ) + dx (dx φ * dy φ) + dy (dy φ * dy φ - dx φ * dx φ - σ • (N * N)) := by
    have h2 : modifiedVorticity σ φ = dx (dx φ) + dy (dy φ) - σ • N := rfl
    rw [h2]
    simp only [map_sub, Derivation.map_smul, dx_mul, dy_mul, dy_dx, h3]
    simp only [Algebra.smul_def]
    ring
  refine eq_of_add_self_eq ?_
  rw [← average_dx, ← map_add, h1, map_add, map_add, average_dy, add_zero]

/-- The zonal velocity changes by the Reynolds stress. -/
lemma dt_zonalVelocity (h : IsModifiedHasegawaMima σ κ φ) :
    dt (zonalVelocity φ) = dx (average (dx φ * dy φ)) := by
  set w := modifiedVorticity σ φ with hw
  have h1 : average w = dx (dx (average φ)) := by
    rw [hw, modifiedVorticity, map_sub, map_smul, average_fluctuation, smul_zero, sub_zero,
      laplacian, map_add,
      average_dy, add_zero, average_dx, average_dx]
  have h2 : bracket φ w = dy (dx φ * w) - dx (dy φ * w) := by
    simp only [bracket, dx_mul, dy_mul, dy_dx]
    ring
  have h3 := congrArg average h
  rw [← hw, map_sub, map_add, map_smul, average_dy, smul_zero, sub_zero, h2, map_sub, average_dy,
    zero_sub, average_dt, average_dx, average_dy_mul_modifiedVorticity, h1, map_zero] at h3
  have h4 : dx (dx (dt (average φ) - average (dx φ * dy φ))) = 0 := by
    simp only [map_sub, dx_dt]
    linear_combination h3
  have h5 := dx_eq_zero_of_dx_dx_eq_zero _ h4
  rw [map_sub, dx_dt, sub_eq_zero] at h5
  exact h5

/-!

## D. The exchange of energy

-/

/-- The energy `∫ V² / 2` of the zonal flow changes by the work of the Reynolds stress. -/
lemma hasDerivAt_zonalEnergy (h : IsModifiedHasegawaMima σ κ φ) (t : ℝ) :
    HasDerivAt (zonalEnergy φ)
      (-integral t (dx (zonalVelocity φ) * (dx φ * dy φ))) t := by
  set V := zonalVelocity φ with hV
  set R := average (dx φ * dy φ) with hR
  have heq : dt (V * V) = -(dx V * R + dx V * R) + dx (V * R + V * R) + dy 0 := by
    have h1 : dt V = dx R := h.dt_zonalVelocity
    simp only [dt_mul, map_add, dx_mul, map_zero, h1]
    ring
  have h1 : integral t (dx V * R) = integral t (dx V * (dx φ * dy φ)) := by
    have h2 : dx V = average (dx (dx φ)) := by rw [hV, zonalVelocity, average_dx, average_dx]
    rw [h2, ← integral_average (average (dx (dx φ)) * (dx φ * dy φ)) t, average_average_mul]
  refine ((hasDerivAt_integral_of_eq heq t).div_const 2).congr_deriv ?_
  rw [map_neg, map_add, h1]
  ring

/-- The energy of the complete motion is the sum of the energies of the zonal flow and the
fluctuations. -/
lemma _root_.Plasma.modifiedHasegawaMimaEnergy_eq_add (σ : ℝ) (φ : PeriodicPlane) (t : ℝ) :
    modifiedHasegawaMimaEnergy σ φ t = zonalEnergy φ t + fluctuationEnergy σ φ t := by
  rw [modifiedHasegawaMimaEnergy, zonalEnergy, fluctuationEnergy]
  set N := fluctuation φ with hN
  have h1 : integral t (zonalVelocity φ * dx N) = 0 := by
    have h2 : average (dx N) = 0 := by rw [average_dx, average_fluctuation, map_zero]
    rw [zonalVelocity, ← average_dx]
    exact integral_average_mul_eq_zero _ h2 t
  have h3 : dx φ = zonalVelocity φ + dx N := by
    rw [hN, fluctuation, zonalVelocity, map_sub]
    ring
  have h4 : dy N = dy φ := by rw [hN, fluctuation, map_sub, dy_average, sub_zero]
  have h5 : dx φ * dx φ + dy φ * dy φ + σ • (N * N) = zonalVelocity φ * zonalVelocity φ +
      (dx N * dx N + dy N * dy N + σ • (N * N)) +
        (zonalVelocity φ * dx N + zonalVelocity φ * dx N) := by
    rw [h3, h4]
    ring
  rw [h5, map_add, map_add, map_add _ (zonalVelocity φ * dx N), h1]
  ring

/-- The energy of the fluctuations changes by the opposite of the work on the zonal flow. -/
lemma hasDerivAt_fluctuationEnergy (h : IsModifiedHasegawaMima σ κ φ) (t : ℝ) :
    HasDerivAt (fluctuationEnergy σ φ)
      (integral t (dx (zonalVelocity φ) * (dx φ * dy φ))) t := by
  have h1 := (h.hasDerivAt_zonalEnergy t).const_sub (modifiedHasegawaMimaEnergy σ φ 0)
  rw [neg_neg] at h1
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h2 := modifiedHasegawaMimaEnergy_eq_add σ φ s
  have h3 := h.energy_eq 0 s
  dsimp only
  linarith

end IsModifiedHasegawaMima

end Plasma
