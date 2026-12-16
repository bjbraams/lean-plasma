/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# A thin open magnetic flux tube

The heat flux and the cross section of a thin tube along open field lines.

## i. Overview

The heat that leaves a confined plasma flows along open magnetic field lines to a target. The
magnetic flux through the cross section of a thin tube of field lines does not depend on the
position along the tube. Its cross section is therefore inversely proportional to the magnetic
field. Without sources and losses the parallel heat flux density is proportional to the
magnetic field. A target that the field lines meet at a small angle receives a smaller load per
unit of its surface.

## ii. Key results

- `Plasma.FluxTube` : A thin flux tube.
- `Plasma.FluxTube.area_div_area` : The expansion of the cross section.
- `Plasma.FluxTube.heatFlux_div_heatFlux` : The heat flux density along the tube.
- `Plasma.FluxTube.surfaceLoad_mul_targetArea` : The load of an inclined target.

## iii. Table of contents

- A. The cross section
- B. The heat flux

## iv. References

* Z. Hartwig and Y. Podpaly, Magnetic Fusion Energy Formulary, on parallel heat conduction.
  [ref: hartwig_podpaly_2014]
-/

@[expose] public section

namespace Plasma

/-- A thin tube of magnetic field lines, with the cross section `area l` and the magnetic field
strength `field l` at the length `l` along the tube. -/
structure FluxTube where
  /-- The cross section perpendicular to the magnetic field. -/
  area : ℝ → ℝ
  /-- The magnetic field strength. -/
  field : ℝ → ℝ
  /-- The magnetic flux through the tube. -/
  flux : ℝ
  /-- The cross section is positive. -/
  area_pos : ∀ l, 0 < area l
  /-- The magnetic field strength is positive. -/
  field_pos : ∀ l, 0 < field l
  /-- The magnetic flux through each cross section is the same. -/
  area_mul_field : ∀ l, area l * field l = flux

namespace FluxTube

variable (F : FluxTube)

/-!

## A. The cross section

-/

/-- The cross section is inversely proportional to the magnetic field strength. -/
lemma area_div_area (l l' : ℝ) : F.area l' / F.area l = F.field l / F.field l' := by
  rw [div_eq_div_iff (F.area_pos l).ne' (F.field_pos l').ne', F.area_mul_field,
    mul_comm, F.area_mul_field]

/-!

## B. The heat flux

-/

/-- If the power `q area` through the tube is conserved, then the heat flux density `q` is
proportional to the magnetic field strength. -/
lemma heatFlux_div_heatFlux {q : ℝ → ℝ} {l l' : ℝ} (hq : q l ≠ 0)
    (h : q l' * F.area l' = q l * F.area l) : q l' / q l = F.field l' / F.field l := by
  have h1 := F.area_div_area l l'
  have h2 := (F.area_pos l').ne'
  have h3 := (F.area_pos l).ne'
  rw [div_eq_div_iff h3 (F.field_pos l').ne'] at h1
  rw [div_eq_div_iff hq (F.field_pos l).ne']
  refine mul_right_cancel₀ h2 ?_
  linear_combination F.field l * h - q l * h1

/-- The power per unit surface of a target that the field lines meet at the angle `α`, for a heat
flux density `q` along the field. -/
noncomputable def surfaceLoad (q α : ℝ) : ℝ := q * Real.sin α

/-- The area of an inclined target within a tube with the cross section `A`. -/
noncomputable def targetArea (A α : ℝ) : ℝ := A / Real.sin α

/-- The inclination of the target spreads the power `q A` in the tube over a larger area. -/
lemma surfaceLoad_mul_targetArea (q A : ℝ) {α : ℝ} (hα : 0 < α) (hα' : α < Real.pi) :
    surfaceLoad q α * targetArea A α = q * A := by
  have := (Real.sin_pos_of_pos_of_lt_pi hα hα').ne'
  rw [surfaceLoad, targetArea]
  field_simp

end FluxTube

end Plasma
