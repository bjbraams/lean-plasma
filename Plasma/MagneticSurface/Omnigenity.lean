/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.MagneticSurface.BounceDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
/-!

# Omnigenous fields

Fields in which trapped particles have no mean radial drift.

## i. Overview

A magnetic field is omnigenous on a surface if the second invariant of the trapped particles does
not depend on the field line. The average radial drift of each trapped particle is then zero. A
field line can have many wells with different values of the invariant. The definition therefore
follows one well: the turning points are continuous functions of the label `α` of the field line,
and the invariant is constant along this family of wells.

Each quasisymmetric field is omnigenous. If the field strength is a function of `M θ - N ζ`, then it
has the same form on all field lines up to a shift in `ζ`, and the shift is a linear function of
`α`. After the shift the turning points are constant, because between two wells with the same energy
there is always a part of the field line that a particle cannot enter. The converse does not hold in
general, and the average over the orbit does not make the drift itself zero.

## ii. Key results

- `Plasma.IsTurningPair` : The turning points of a well.
- `Plasma.IsOmnigenous` : An omnigenous field strength.
- `Plasma.IsQuasisymmetric.isOmnigenous` : A quasisymmetric field strength is omnigenous.

## iii. Table of contents

- A. The definition
- B. Quasisymmetric fields

## iv. References

* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
* J. R. Cary and S. G. Shasharina, Omnigenity and quasihelicity in helical plasma confinement
  systems. [ref: cary_shasharina_1997]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Set MeasureTheory

/-!

## A. The definition

-/

/-- The points `a < b` are the turning points of a well of the field strength `g` on a field line,
for a particle with the energy `E` and the magnetic moment `μ`. -/
structure IsTurningPair (E μ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The well has positive length. -/
  lt : a < b
  /-- The parallel velocity is zero at the left turning point. -/
  left : μ * g a = E
  /-- The parallel velocity is zero at the right turning point. -/
  right : μ * g b = E
  /-- The motion is possible between the turning points. -/
  inside : ∀ ζ ∈ Ioo a b, μ * g ζ < E

/-- The field strength `B (θ, ζ)` on a surface with the rotational transform `ι` is omnigenous if
the second invariant is the same for all wells of a family that depends continuously on the label
`α` of the field line `θ = α + ι ζ`. The constant `H = G + ι I` is the factor in the length element.
-/
def IsOmnigenous (H ι : ℝ) (B : ℝ → ℝ → ℝ) : Prop :=
  ∀ m E μ : ℝ, 0 < m → 0 < μ → ∀ α₀ α₁ : ℝ, α₀ ≤ α₁ → ∀ a b : ℝ → ℝ,
    ContinuousOn a (Icc α₀ α₁) → ContinuousOn b (Icc α₀ α₁) →
      (∀ α ∈ Icc α₀ α₁, IsTurningPair E μ (fun ζ => B (α + ι * ζ) ζ) (a α) (b α)) →
        lineAction m E μ H (fun ζ => B (α₀ + ι * ζ) ζ) (a α₀) (b α₀) =
          lineAction m E μ H (fun ζ => B (α₁ + ι * ζ) ζ) (a α₁) (b α₁)

/-!

## B. Quasisymmetric fields

-/

/-- In a fixed field strength the turning points of a continuous family of wells are constant. -/
lemma turningPair_eq {E μ α₀ α₁ : ℝ} {g a b : ℝ → ℝ} (hα : α₀ ≤ α₁)
    (ha : ContinuousOn a (Icc α₀ α₁)) (hb : ContinuousOn b (Icc α₀ α₁))
    (h : ∀ α ∈ Icc α₀ α₁, IsTurningPair E μ g (a α) (b α)) : a α₀ = a α₁ ∧ b α₀ = b α₁ := by
  have h0 := left_mem_Icc.mpr hα
  have h1 := right_mem_Icc.mpr hα
  have himage {c : ℝ → ℝ} (hc : ContinuousOn c (Icc α₀ α₁)) {y : ℝ}
      (hy : y ∈ Icc (min (c α₀) (c α₁)) (max (c α₀) (c α₁))) : ∃ α ∈ Icc α₀ α₁, c α = y := by
    have h2 := intermediate_value_uIcc (a := α₀) (b := α₁) (f := c) (by rwa [uIcc_of_le hα])
    rw [uIcc_of_le hα] at h2
    exact h2 hy
  constructor
  · by_contra hne
    have hlt : min (a α₀) (a α₁) < max (a α₀) (a α₁) := min_lt_max.mpr hne
    obtain ⟨α, hα', hmin⟩ := himage ha ⟨le_rfl, hlt.le⟩
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hlt (hmin ▸ (h α hα').lt))
    obtain ⟨α', hα'', hy⟩ := himage ha ⟨hy1.le, (hy2.trans_le (min_le_left _ _)).le⟩
    have h2 := (h α hα').inside y ⟨hmin ▸ hy1, hy2.trans_le (min_le_right _ _)⟩
    have h3 := (h α' hα'').left
    rw [hy] at h3
    exact h2.ne h3
  · by_contra hne
    have hlt : min (b α₀) (b α₁) < max (b α₀) (b α₁) := min_lt_max.mpr hne
    obtain ⟨α, hα', hmax⟩ := himage hb ⟨hlt.le, le_rfl⟩
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hlt (hmax ▸ (h α hα').lt))
    obtain ⟨α', hα'', hy⟩ := himage hb ⟨((le_max_left _ _).trans_lt hy1).le, hy2.le⟩
    have h2 := (h α hα').inside y ⟨(le_max_right _ _).trans_lt hy1, hmax ▸ hy2⟩
    have h3 := (h α' hα'').right
    rw [hy] at h3
    exact h2.ne h3

/-- The second invariant does not change if the field line is shifted. -/
lemma lineAction_shift (m E μ H s : ℝ) (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    lineAction m E μ H (fun ζ => g (ζ + s)) a b = lineAction m E μ H g (a + s) (b + s) := by
  rw [lineAction, lineAction, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (add_le_add_left hab s),
    ← intervalIntegral.integral_comp_add_right
      (fun ζ => m * parallelSpeedOfField m E μ (g ζ) * (H / g ζ)) s]

/-- A quasisymmetric field strength is omnigenous. -/
lemma IsQuasisymmetric.isOmnigenous {M N : ℤ} {B : ℝ → ℝ → ℝ} (hB : IsQuasisymmetric M N B)
    (H ι : ℝ) : IsOmnigenous H ι B := by
  obtain ⟨f, -, hf⟩ := hB
  intro m E μ _ _ α₀ α₁ hα a b ha hb hwell
  set k := (M : ℝ) * ι - N with hk
  have hline (α ζ : ℝ) : B (α + ι * ζ) ζ = f (M * α + k * ζ) := by
    rw [hf, hk]
    congr 1
    ring
  rcases eq_or_ne k 0 with h0 | h0
  · -- The field strength is constant on each field line, so that there are no wells.
    have h1 := hwell α₀ (left_mem_Icc.mpr hα)
    have h2 := h1.inside ((a α₀ + b α₀) / 2) ⟨by linarith [h1.lt], by linarith [h1.lt]⟩
    have h3 := h1.left
    simp only [hline, h0, zero_mul, add_zero] at h2 h3
    exact absurd h3 h2.ne
  · set g : ℝ → ℝ := fun s => f (k * s)
    have hshift (α ζ : ℝ) : B (α + ι * ζ) ζ = g (ζ + M / k * α) := by
      rw [hline]
      simp only [g]
      congr 1
      field_simp
      ring
    simp only [hshift] at hwell ⊢
    have h1 (α : ℝ) (hα' : α ∈ Icc α₀ α₁) :
        IsTurningPair E μ g (a α + M / k * α) (b α + M / k * α) := by
      have h2 := hwell α hα'
      refine ⟨add_lt_add_left h2.lt _, h2.left, h2.right, fun ζ hζ => ?_⟩
      have h3 := h2.inside (ζ - M / k * α) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      simpa using h3
    have hlin : ContinuousOn (fun α : ℝ => M / k * α) (Icc α₀ α₁) := by fun_prop
    obtain ⟨h2, h3⟩ := turningPair_eq hα (ha.add hlin) (hb.add hlin) h1
    simp only [Pi.add_apply] at h2 h3
    rw [lineAction_shift m E μ H _ g (hwell α₀ (left_mem_Icc.mpr hα)).lt.le,
      lineAction_shift m E μ H _ g (hwell α₁ (right_mem_Icc.mpr hα)).lt.le, h2, h3]

end Plasma
