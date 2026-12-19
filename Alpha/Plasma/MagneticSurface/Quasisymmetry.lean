/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.Coprime.Basic
/-!

# Quasisymmetric field strength

A field strength that depends on one combination of the angles gives a conserved momentum.

## i. Overview

The orbits of guiding centers in Boozer coordinates depend on the angles only through the strength
of the magnetic field. On a surface with the poloidal angle `θ` and the toroidal angle `ζ` the field
is quasisymmetric if its strength is a function of a single combination `M θ - N ζ` with integers
`M` and `N`. The symmetry is called quasi-axisymmetric for `N = 0`, quasi-poloidal for `M = 0` and
quasi-helical if both are different from zero.

For coprime integers the field strength is quasisymmetric exactly if it does not change when the
angles change in the proportion `N : M`. The Fourier mode `exp (i (m θ + n ζ))` can then occur only
if `m N + n M = 0`.

## ii. Key results

- `Plasma.IsQuasisymmetric` : A quasisymmetric field strength.
- `Plasma.IsQuasiAxisymmetric`, `Plasma.IsQuasiPoloidal`, `Plasma.IsQuasiHelical` : The three
  classes.
- `Plasma.isQuasisymmetric_iff` : The invariance of the field strength.
- `Plasma.IsQuasisymmetric.fourierMode_eq_zero` : The restriction on the Fourier modes.

## iii. Table of contents

- A. Quasisymmetry
- B. Fourier modes

## iv. References

* A. H. Boozer, Transport and isomorphic equilibria. [ref: boozer_1983]
* J. Nührenberg and R. Zille, Quasi-helically symmetric toroidal stellarators.
  [ref: nuhrenberg_zille_1988]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

variable {M N : ℤ} {B : ℝ → ℝ → ℝ}

/-!

## A. Quasisymmetry

-/

/-- The field strength `B (θ, ζ)` on a surface is a function of `M θ - N ζ` with the period `2 π`.
-/
def IsQuasisymmetric (M N : ℤ) (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ b : ℝ → ℝ, Function.Periodic b (2 * Real.pi) ∧ ∀ θ ζ, B θ ζ = b (M * θ - N * ζ)

/-- The field strength depends only on the poloidal angle. -/
def IsQuasiAxisymmetric (B : ℝ → ℝ → ℝ) : Prop := IsQuasisymmetric 1 0 B

/-- The field strength depends only on the toroidal angle. -/
def IsQuasiPoloidal (B : ℝ → ℝ → ℝ) : Prop := IsQuasisymmetric 0 1 B

/-- The field strength depends on a combination of both angles. -/
def IsQuasiHelical (B : ℝ → ℝ → ℝ) : Prop := ∃ M N : ℤ, M ≠ 0 ∧ N ≠ 0 ∧ IsQuasisymmetric M N B

/-- A quasisymmetric field strength does not change if the angles change in the proportion
`N : M`. -/
lemma IsQuasisymmetric.add_eq (h : IsQuasisymmetric M N B) (θ ζ s : ℝ) :
    B (θ + N * s) (ζ + M * s) = B θ ζ := by
  obtain ⟨b, -, hb⟩ := h
  rw [hb, hb]
  congr 1
  ring

/-- A quasisymmetric field strength has the period `2 π` in the poloidal angle. -/
lemma IsQuasisymmetric.periodic_poloidal (h : IsQuasisymmetric M N B) (θ ζ : ℝ) :
    B (θ + 2 * Real.pi) ζ = B θ ζ := by
  obtain ⟨b, hp, hb⟩ := h
  rw [hb, hb, ← hp.int_mul M (M * θ - N * ζ)]
  congr 1
  ring

/-- A quasisymmetric field strength has the period `2 π` in the toroidal angle. -/
lemma IsQuasisymmetric.periodic_toroidal (h : IsQuasisymmetric M N B) (θ ζ : ℝ) :
    B θ (ζ + 2 * Real.pi) = B θ ζ := by
  obtain ⟨b, hp, hb⟩ := h
  rw [hb, hb, ← hp.int_mul (-N) (M * θ - N * ζ)]
  congr 1
  push_cast
  ring

/-- For coprime integers a field strength with the period `2 π` in both angles is quasisymmetric if
and only if it does not change when the angles change in the proportion `N : M`. -/
lemma isQuasisymmetric_iff (hMN : IsCoprime M N) (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    IsQuasisymmetric M N B ↔ ∀ θ ζ s : ℝ, B (θ + N * s) (ζ + M * s) = B θ ζ := by
  refine ⟨fun h => h.add_eq, fun h => ?_⟩
  obtain ⟨a, c, hac⟩ := hMN
  have hac' : (a : ℝ) * M + c * N = 1 := by exact_mod_cast hac
  refine ⟨fun χ => B (a * χ) (-c * χ), fun χ => ?_, fun θ ζ => ?_⟩
  · have h1 (ζ : ℝ) : Function.Periodic (fun θ => B θ ζ) (2 * Real.pi) := fun θ => hθ θ ζ
    have h2 (θ : ℝ) : Function.Periodic (B θ) (2 * Real.pi) := hζ θ
    have h3 := (h1 (-c * (χ + 2 * Real.pi))).int_mul a (a * χ)
    have h4 := (h2 (a * χ)).int_mul (-c) (-c * χ)
    dsimp only at h3 ⊢
    rw [mul_add, h3, mul_add]
    push_cast at h4
    exact h4
  · change B θ ζ = B (a * (M * θ - N * ζ)) (-c * (M * θ - N * ζ))
    rw [← h (a * (M * θ - N * ζ)) (-c * (M * θ - N * ζ)) (c * θ + a * ζ)]
    congr 1
    · linear_combination (-θ) * hac'
    · linear_combination (-ζ) * hac'

/-!

## B. Fourier modes

-/

/-- The Fourier coefficient of a function of the two angles for the mode
`exp (i (m θ + n ζ))`. -/
noncomputable def fourierMode (B : ℝ → ℝ → ℝ) (m n : ℤ) : ℂ :=
  ((2 * Real.pi) ^ 2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi,
    B θ ζ * Complex.exp (-((m * θ + n * ζ : ℝ) * Complex.I))

/-- The integral of a periodic function of two angles does not change if the angles are shifted. -/
private lemma integral_shift {F : ℝ → ℝ → ℂ} (hθ : ∀ θ ζ, F (θ + 2 * Real.pi) ζ = F θ ζ)
    (hζ : ∀ θ ζ, F θ (ζ + 2 * Real.pi) = F θ ζ) (a b : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi, F (θ + a) (ζ + b) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi, F θ ζ := by
  have key {E : ℝ → ℂ} (hE : Function.Periodic E (2 * Real.pi)) (a : ℝ) :
      ∫ x in (0 : ℝ)..2 * Real.pi, E (x + a) = ∫ x in (0 : ℝ)..2 * Real.pi, E x := by
    rw [intervalIntegral.integral_comp_add_right]
    have h := hE.intervalIntegral_add_eq a 0
    rw [zero_add] at h
    rw [zero_add, add_comm _ a, h]
  simp only [key (hζ _)]
  exact key (E := fun θ => ∫ ζ in (0 : ℝ)..2 * Real.pi, F θ ζ) (fun θ => by simp only [hθ]) a

/-- In a quasisymmetric field the Fourier mode `exp (i (m θ + n ζ))` is zero unless
`m N + n M = 0`. -/
lemma IsQuasisymmetric.fourierMode_eq_zero (h : IsQuasisymmetric M N B) {m n : ℤ}
    (hmn : m * N + n * M ≠ 0) : fourierMode B m n = 0 := by
  set F : ℝ → ℝ → ℂ := fun θ ζ => B θ ζ * Complex.exp (-((m * θ + n * ζ : ℝ) * Complex.I))
    with hF
  have hper (θ ζ : ℝ) (k : ℤ) : Complex.exp (-((m * θ + n * ζ + k * (2 * Real.pi) : ℝ) *
      Complex.I)) = Complex.exp (-((m * θ + n * ζ : ℝ) * Complex.I)) := by
    have h1 := Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [show -(((m * θ + n * ζ + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      -(((m * θ + n * ζ : ℝ) : ℂ) * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, h1, mul_one]
  have hFθ (θ ζ : ℝ) : F (θ + 2 * Real.pi) ζ = F θ ζ := by
    simp only [hF]
    rw [h.periodic_poloidal, ← hper θ ζ m]
    congr 5
    ring
  have hFζ (θ ζ : ℝ) : F θ (ζ + 2 * Real.pi) = F θ ζ := by
    simp only [hF]
    rw [h.periodic_toroidal, ← hper θ ζ n]
    congr 5
    ring
  have hk : ((m * N + n * M : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hmn
  set s : ℝ := Real.pi / ((m * N + n * M : ℤ) : ℝ)
  have hs : (m * N + n * M : ℝ) * s = Real.pi := by
    have := mul_div_cancel₀ Real.pi hk
    push_cast at this ⊢
    simpa [s] using this
  have hsign (θ ζ : ℝ) : F (θ + N * s) (ζ + M * s) = -F θ ζ := by
    simp only [hF]
    rw [h.add_eq, show -(((m * (θ + N * s) + n * (ζ + M * s) : ℝ) : ℂ) * Complex.I) =
      -(((m * θ + n * ζ : ℝ) : ℂ) * Complex.I) - Real.pi * Complex.I by
        rw [← hs]; push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have h1 := integral_shift hFθ hFζ (N * s) (M * s)
  simp only [hsign, intervalIntegral.integral_neg] at h1
  have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi, F θ ζ = 0 :=
    self_eq_neg.mp h1.symm
  rw [fourierMode, h2, mul_zero]

end Plasma
