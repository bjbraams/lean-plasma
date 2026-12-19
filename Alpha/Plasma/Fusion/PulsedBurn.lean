/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
/-!

# The burn of fuel in a pulse

The fraction of the fuel that burns in inertial confinement.

## i. Overview

In inertial confinement a small sphere of fuel is compressed and burns during the short time
before it flies apart. The relevant measure of the compression is the areal density, the product of
the mass density and the radius. For a fixed mass it increases as the inverse square of the radius.

In an equimolar mixture of deuterium and tritium with constant volume and constant reactivity `S`
the density `n` of each component decreases by `dn/dt = -S n²`. The fraction of the fuel that has
burnt at time `t` is `x / (1 + x)` with `x = S n₀ t`. With the time `R / (4 c)` for the
expansion of a sphere of radius `R` with sound speed `c` the burnt fraction is
`ρR / (ρR + H)` for the areal density `ρR` and a parameter `H` that depends on the temperature.

## ii. Key results

- `Plasma.arealDensity_eq` : The areal density of a sphere of fixed mass.
- `Plasma.fuelDensity_unique` : The solution of the equation for the fuel density.
- `Plasma.burntFraction_eq` : The burnt fraction.
- `Plasma.burntFraction_disassembly` : The burnt fraction in terms of the areal density.

## iii. Table of contents

- A. The areal density
- B. The burnt fraction

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion. [ref: atzeni_meyertervehn_2004]
-/

@[expose] public section

namespace Plasma

open Set

/-!

## A. The areal density

-/

/-- The mass density of a uniform sphere with mass `M` and radius `R`. -/
noncomputable def sphereDensity (M R : ℝ) : ℝ := M / (4 / 3 * Real.pi * R ^ 3)

/-- The areal density, the product of mass density and radius, of a uniform sphere of mass `M` is
`3 M / (4 π R²)`. -/
lemma arealDensity_eq (M : ℝ) {R : ℝ} (hR : R ≠ 0) :
    sphereDensity M R * R = 3 * M / (4 * Real.pi) / R ^ 2 := by
  have := Real.pi_ne_zero
  rw [sphereDensity]
  field_simp

/-- Compression of a sphere from the radius `R` to `R / C` multiplies its areal density by `C²`. -/
lemma arealDensity_compression (M : ℝ) {R C : ℝ} (hR : R ≠ 0) (hC : C ≠ 0) :
    sphereDensity M (R / C) * (R / C) = C ^ 2 * (sphereDensity M R * R) := by
  rw [arealDensity_eq M hR, arealDensity_eq M (div_ne_zero hR hC)]
  field_simp

/-!

## B. The burnt fraction

-/

/-- The density `n₀ / (1 + S n₀ t)` at time `t` of each of the two components of an equimolar fuel
with reactivity `S`. -/
noncomputable def fuelDensity (S n₀ t : ℝ) : ℝ := n₀ / (1 + S * n₀ * t)

/-- The fuel density decreases by the reactions, `dn/dt = -S n²`. -/
lemma hasDerivAt_fuelDensity {S n₀ t : ℝ} (h : 1 + S * n₀ * t ≠ 0) :
    HasDerivAt (fuelDensity S n₀) (-S * fuelDensity S n₀ t ^ 2) t := by
  have h1 : HasDerivAt (fun t => 1 + S * n₀ * t) (S * n₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (S * n₀)).const_add 1
  refine ((hasDerivAt_const t n₀).fun_div h1 h).congr_deriv ?_
  rw [fuelDensity]
  field_simp
  ring

/-- A positive solution of the equation for the fuel density is the explicit one. -/
lemma fuelDensity_unique {S : ℝ} {n : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < n t)
    (hn : ∀ t, 0 ≤ t → HasDerivAt n (-S * n t ^ 2) t) {t : ℝ} (ht : 0 ≤ t) :
    n t = fuelDensity S (n 0) t := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s => (n s)⁻¹ - S * s) 0 s := by
    have h1 : HasDerivAt (fun s => S * s) S s := by simpa using (hasDerivAt_id s).const_mul S
    refine (((hn s hs).fun_inv (hpos s hs).ne').fun_sub h1).congr_deriv ?_
    have := (hpos s hs).ne'
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun s => (n s)⁻¹ - S * s)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have h0 := hpos 0 le_rfl
  have h1 : (n t)⁻¹ = (n 0)⁻¹ + S * t := by linarith [mul_zero S]
  rw [fuelDensity, ← inv_inv (n t), h1]
  field_simp

/-- The fraction `1 - n / n₀` of the fuel that has burnt at time `t`. -/
noncomputable def burntFraction (S n₀ t : ℝ) : ℝ := 1 - fuelDensity S n₀ t / n₀

/-- The burnt fraction is `x / (1 + x)` with `x = S n₀ t`. -/
lemma burntFraction_eq {S n₀ t : ℝ} (hn : n₀ ≠ 0) (h : 1 + S * n₀ * t ≠ 0) :
    burntFraction S n₀ t = S * n₀ * t / (1 + S * n₀ * t) := by
  rw [burntFraction, fuelDensity, div_div_cancel_left₀ hn, eq_div_iff h, sub_mul, inv_mul_cancel₀ h]
  ring

/-- The burnt fraction for a sphere with mass density `ρ` and radius `R` that burns during the time
`R / (4 c)`. The fuel has the mass `m` per pair of nuclei, so that the density of each component is
`ρ / m`. The fraction depends on the sphere only through the areal density `ρ R`. -/
lemma burntFraction_disassembly {S ρ R c m : ℝ} (hS : 0 < S) (hρ : 0 < ρ) (hR : 0 < R)
    (hc : 0 < c) (hm : 0 < m) :
    burntFraction S (ρ / m) (R / (4 * c)) = ρ * R / (ρ * R + 4 * c * m / S) := by
  rw [burntFraction_eq (by positivity) (by positivity)]
  field_simp
  ring

end Plasma
