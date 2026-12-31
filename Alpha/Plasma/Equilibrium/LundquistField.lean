/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Alpha.Plasma.Equilibrium.CylindricalPinch
/-!

# The Lundquist field

A magnetic field in a cylinder that exerts no force on its current.

## i. Overview

The Lundquist field has the axial component `B₀ J₀(k R)` and the azimuthal component `B₀ J₁(k R)`
with Bessel functions. It satisfies `∇ ⨯ B = k B` at each point, including the axis. The current is
parallel to the field, so that the magnetic force vanishes. With a uniform pressure the field is a
static equilibrium.

## ii. Key results

- `Plasma.lundquistField` : The field.
- `Plasma.lundquistField_cylindricalPoint` : Its components in cylindrical coordinates.
- `Plasma.curl_lundquistField` : Its curl.
- `Plasma.isStaticEquilibrium_lundquistField` : The static equilibrium with uniform pressure.

## iii. Table of contents

- A. The field and its curl
- B. The equilibrium

## iv. References

* S. Lundquist, Magneto-hydrostatic fields. [ref: lundquist_1950]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Electromagnetism FluidDynamics Matrix Space

/-!

## A. The field and its curl

-/

/-- The Lundquist field with the value `B₀` on the axis. Its azimuthal component is
`B₀ J₁(k R)` and its axial component is `B₀ J₀(k R)`. -/
noncomputable def lundquistField (B₀ k : ℝ) : Space → EuclideanSpace ℝ (Fin 3) :=
  pinchField (fun s => B₀ * k * Real.besselJOneSq (k ^ 2 * s))
    fun s => B₀ * Real.besselJZeroSq (k ^ 2 * s)

/-- The components of the Lundquist field in cylindrical coordinates. -/
lemma lundquistField_cylindricalPoint (B₀ k : ℝ) : IsCylindricalField (lundquistField B₀ k)
    (fun R => B₀ * Real.besselJOne (k * R)) fun R => B₀ * Real.besselJZero (k * R) := by
  have h1 : (fun R => B₀ * Real.besselJOne (k * R)) =
      fun R => R * (B₀ * k * Real.besselJOneSq (k ^ 2 * R ^ 2)) := by
    funext R
    rw [← Real.mul_besselJOneSq_sq, mul_pow]
    ring
  have h2 : (fun R => B₀ * Real.besselJZero (k * R)) =
      fun R => B₀ * Real.besselJZeroSq (k ^ 2 * R ^ 2) := by
    funext R
    rw [← Real.besselJZeroSq_sq, mul_pow]
  rw [h1, h2]
  exact isCylindricalField_pinchField _ _

/-- The derivatives of the functions in the azimuthal and in the axial component. -/
private lemma hasDerivAt_profiles (B₀ k s : ℝ) :
    ∃ f' : ℝ, HasDerivAt (fun s => B₀ * k * Real.besselJOneSq (k ^ 2 * s)) f' s ∧
      B₀ * k * Real.besselJOneSq (k ^ 2 * s) + s * f' =
        k * (B₀ * Real.besselJZeroSq (k ^ 2 * s)) / 2 ∧
      HasDerivAt (fun s => B₀ * Real.besselJZeroSq (k ^ 2 * s))
        (-(k * (B₀ * k * Real.besselJOneSq (k ^ 2 * s)) / 2)) s := by
  obtain ⟨k', hk', hrec⟩ := Real.hasDerivAt_mul_besselJOneSq (k ^ 2 * s)
  have hs : HasDerivAt (fun s => k ^ 2 * s) (k ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (k ^ 2)
  refine ⟨B₀ * k * (k' * k ^ 2), (hk'.comp s hs).const_mul (B₀ * k), ?_, ?_⟩
  · linear_combination B₀ * k * hrec
  · refine (((Real.hasDerivAt_besselJZeroSq _).comp s hs).const_mul B₀).congr_deriv ?_
    ring

/-- The curl of the Lundquist field is parallel to the field, `∇ ⨯ B = k B`. -/
lemma curl_lundquistField (B₀ k : ℝ) (x : Space) :
    (∇ ⨯ lundquistField B₀ k) x = k • lundquistField B₀ k x := by
  obtain ⟨f', hf, hrec, hh⟩ := hasDerivAt_profiles B₀ k (x 0 ^ 2 + x 1 ^ 2)
  rw [lundquistField, curl_pinchField hf hh, hrec]
  apply ext_three <;>
  simp only [pinchField, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] <;>
  ring

/-!

## B. The equilibrium

-/

/-- The Lundquist field with its current density `k B / μ₀` and a uniform pressure is a static
equilibrium. -/
lemma isStaticEquilibrium_lundquistField (𝓕 : FreeSpace) (B₀ k p₀ : ℝ) :
    IsStaticEquilibrium 𝓕 (lundquistField B₀ k)
      (fun x => 𝓕.μ₀⁻¹ • k • lundquistField B₀ k x) fun _ => p₀ := by
  simp only [← curl_lundquistField]
  refine (isStaticEquilibrium_pinchField_iff 𝓕 (q := fun _ => p₀) (fun s _ => ?_) (fun s _ => ?_)
    fun s _ => differentiableAt_const p₀).mpr fun s _ => ?_
  · obtain ⟨f', hf, -, -⟩ := hasDerivAt_profiles B₀ k s
    exact hf.differentiableAt
  · obtain ⟨f', -, -, hh⟩ := hasDerivAt_profiles B₀ k s
    exact hh.differentiableAt
  · obtain ⟨f', hf, hrec, hh⟩ := hasDerivAt_profiles B₀ k s
    rw [hf.deriv, hh.deriv, hrec, _root_.deriv_const]
    ring

end Plasma
