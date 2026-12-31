/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.DiamagneticFlow
public import Alpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The dispersion relation of drift waves

The frequency of drift waves in a plasma with a density gradient.

## i. Overview

A plasma in a uniform magnetic field `B` along `z` has a density `n` that decreases in the `x`
direction with the scale length `L`. In a wave with the potential `φ` and small amplitude

- the electrons are in equilibrium along the field, so their density changes by `n e φ / T`,
- the cold ions move with the electric drift `(-∂_y φ, ∂ₓ φ) / B` and with the polarization drift
  `-(m / (e B²)) ∂ₜ ∇φ`,
- the densities of the ions and the electrons are equal.

The linear continuity equation for the ions, with constant coefficients `n` and `n / L` as is
appropriate for waves shorter than `L`, then gives for the wave number `k` in the `x` direction and
`l` in the `y` direction the frequency

`ω = ω_* / (1 + (k² + l²) ρ²)`, `ω_* = l T / (e B L)`,

where `ρ = √(T / m) / |Ω|` is the gyroradius of the ions for the temperature `T` of the electrons.

## ii. Key results

- `Plasma.soundGyroradius` : The length `ρ`.
- `Plasma.IsDriftWave` : The linear equations.
- `Plasma.isDriftWave_iff` : The dispersion relation.

## iii. Table of contents

- A. The linear equations
- B. The dispersion relation

## iv. References

* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
* W. Horton, Drift waves and transport. [ref: horton_1999]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

/-!

## A. The linear equations

-/

/-- The ion gyroradius `√(T / m) / |e B / m|` for the electron temperature `T` in units of energy,
the ion mass `m`, the ion charge `e` and the magnetic field `B`. -/
noncomputable def soundGyroradius (T m e B : ℝ) : ℝ := √(T / m) / |e * B / m|

/-- The sound gyroradius is positive. -/
lemma soundGyroradius_pos {T m e B : ℝ} (hT : 0 < T) (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) :
    0 < soundGyroradius T m e B := by
  unfold soundGyroradius
  positivity

/-- The sound gyroradius is the gyroradius of an ion with the perpendicular speed `√(T / m)`. -/
lemma soundGyroradius_eq_gyroradius (s : ChargedParticle) (T B : ℝ) :
    soundGyroradius T s.mass s.charge B = s.gyroradius B √(T / s.mass) := rfl

/-- The square of the sound gyroradius. -/
lemma soundGyroradius_sq {T m e B : ℝ} (hT : 0 < T) (hm : 0 < m) :
    soundGyroradius T m e B ^ 2 = m * T / (e * B) ^ 2 := by
  rw [soundGyroradius, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  field_simp

/-- The linear equations for a drift wave. The potential `φ`, the change `n₁` of the density and the
components `u` and `v` of the ion velocity are functions of `t`, `x` and `y`. -/
structure IsDriftWave (n L T m e B : ℝ) (φ n₁ u v : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- The electrons are in equilibrium along the magnetic field. -/
  electron_equilibrium : ∀ t x y, n₁ t x y = n * (e * φ t x y / T)
  /-- The `x` component of the electric drift and the polarization drift. -/
  velocity_x : ∀ t x y, u t x y = -deriv (fun y => φ t x y) y / B -
    m / (e * B ^ 2) * deriv (fun t => deriv (fun x => φ t x y) x) t
  /-- The `y` component of the electric drift and the polarization drift. -/
  velocity_y : ∀ t x y, v t x y = deriv (fun x => φ t x y) x / B -
    m / (e * B ^ 2) * deriv (fun t => deriv (fun y => φ t x y) y) t
  /-- The linear continuity equation of the ions. The electric drift carries the density gradient
  `-n / L`. -/
  continuity : ∀ t x y, deriv (fun t => n₁ t x y) t + -deriv (fun y => φ t x y) y / B * (-(n / L)) +
    n * (deriv (fun x => u t x y) x + deriv (fun y => v t x y) y) = 0
  /-- The potential has three continuous derivatives. -/
  contDiff : ContDiff ℝ 3 fun q : ℝ × ℝ × ℝ => φ q.1 q.2.1 q.2.2

/-!

## B. The dispersion relation

-/

/-- The derivatives of the phase `k x + l y - ω t` with respect to `t`, `x` and `y`. -/
private lemma hasDerivAt_phase (k l ω t x y : ℝ) :
    HasDerivAt (fun t => k * x + l * y - ω * t) (-ω) t ∧
      HasDerivAt (fun x => k * x + l * y - ω * t) k x ∧
        HasDerivAt (fun y => k * x + l * y - ω * t) l y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul ω).const_sub (k * x + l * y)
  · simpa using (((hasDerivAt_id x).const_mul k).add_const (l * y)).sub_const (ω * t)
  · simpa using (((hasDerivAt_id y).const_mul l).const_add (k * x)).sub_const (ω * t)

/-- The gradient of a plane wave. -/
private lemma deriv_planeWave {a k l ω : ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : φ = fun t x y => a * Real.cos (k * x + l * y - ω * t)) (t x y : ℝ) :
    deriv (fun x => φ t x y) x = -(a * k) * Real.sin (k * x + l * y - ω * t) ∧
      deriv (fun y => φ t x y) y = -(a * l) * Real.sin (k * x + l * y - ω * t) := by
  obtain ⟨-, hx, hy⟩ := hasDerivAt_phase k l ω t x y
  constructor
  · rw [hφ, (hx.cos.const_mul a).deriv]
    ring
  · rw [hφ, (hy.cos.const_mul a).deriv]
    ring

/-- The sum of the electric drift and the polarization drift in a plane wave of the potential. -/
private lemma driftVelocity_planeWave {a k l ω : ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : φ = fun t x y => a * Real.cos (k * x + l * y - ω * t)) (m e B t x y : ℝ) :
    -deriv (fun y => φ t x y) y / B -
        m / (e * B ^ 2) * deriv (fun t => deriv (fun x => φ t x y) x) t =
      a * l / B * Real.sin (k * x + l * y - ω * t) -
        m / (e * B ^ 2) * (a * k * ω) * Real.cos (k * x + l * y - ω * t) ∧
    deriv (fun x => φ t x y) x / B -
        m / (e * B ^ 2) * deriv (fun t => deriv (fun y => φ t x y) y) t =
      -(a * k) / B * Real.sin (k * x + l * y - ω * t) -
        m / (e * B ^ 2) * (a * l * ω) * Real.cos (k * x + l * y - ω * t) := by
  have hst (c : ℝ) : deriv (fun t => c * Real.sin (k * x + l * y - ω * t)) t =
      -(c * ω) * Real.cos (k * x + l * y - ω * t) := by
    rw [((hasDerivAt_phase k l ω t x y).1.sin.const_mul c).deriv]
    ring
  simp only [(deriv_planeWave hφ _ _ _).1, (deriv_planeWave hφ _ _ _).2, hst]
  constructor <;> ring

/-- The left-hand side of the continuity equation of the ions for a plane wave of the potential,
with the electrons in equilibrium and the velocity of the two drifts. -/
private lemma continuity_planeWave {n L T m e B a k l ω : ℝ} (hL : L ≠ 0) (hT : 0 < T)
    (he : e ≠ 0) (hB : B ≠ 0) {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : φ = fun t x y => a * Real.cos (k * x + l * y - ω * t)) (t x y : ℝ) :
    deriv (fun t => n * (e * φ t x y / T)) t +
    -deriv (fun y => φ t x y) y / B * (-(n / L)) +
      n * (deriv (fun x => -deriv (fun y => φ t x y) y / B -
          m / (e * B ^ 2) * deriv (fun t => deriv (fun x => φ t x y) x) t) x +
        deriv (fun y => deriv (fun x => φ t x y) x / B -
          m / (e * B ^ 2) * deriv (fun t => deriv (fun y => φ t x y) y) t) y) =
    a * n * (e / T) * (ω * (1 + (k ^ 2 + l ^ 2) * (m * T / (e * B) ^ 2)) - l * T / (e * B * L)) *
      Real.sin (k * x + l * y - ω * t) := by
  obtain ⟨ht, hx, hy⟩ := hasDerivAt_phase k l ω t x y
  have h1 (t : ℝ) : n * (e * φ t x y / T) =
      n * (e / T) * (a * Real.cos (k * x + l * y - ω * t)) := by
    rw [hφ]
    ring
  have h2 := ((hx.sin.const_mul (a * l / B)).fun_sub
    (hx.cos.const_mul (m / (e * B ^ 2) * (a * k * ω)))).deriv
  have h3 := ((hy.sin.const_mul (-(a * k) / B)).fun_sub
    (hy.cos.const_mul (m / (e * B ^ 2) * (a * l * ω)))).deriv
  simp only [h1, (driftVelocity_planeWave hφ m e B _ _ _).1,
    (driftVelocity_planeWave hφ m e B _ _ _).2]
  rw [((ht.cos.const_mul a).const_mul _).deriv, h2, h3, (deriv_planeWave hφ t x y).2]
  field_simp
  ring

/-- A plane wave `a cos (k x + l y - ω t)` of the potential belongs to a drift wave if and only if
its frequency is `ω_* / (1 + (k² + l²) ρ²)`, where `ω_*` is the diamagnetic frequency. -/
lemma isDriftWave_iff {n L T m e B a k l ω : ℝ} (hn : n ≠ 0) (hL : L ≠ 0) (hT : 0 < T)
    (hm : 0 < m) (he : e ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0) (hkl : k ^ 2 + l ^ 2 ≠ 0) :
    (∃ n₁ u v, IsDriftWave n L T m e B (fun t x y => a * Real.cos (k * x + l * y - ω * t)) n₁ u v) ↔
      ω = diamagneticFrequency l T e B L /
        (1 + (k ^ 2 + l ^ 2) * soundGyroradius T m e B ^ 2) := by
  set φ : ℝ → ℝ → ℝ → ℝ := fun t x y => a * Real.cos (k * x + l * y - ω * t) with hφ
  have hcont := continuity_planeWave (n := n) (m := m) hL hT he hB hφ
  have hden : 0 < 1 + (k ^ 2 + l ^ 2) * (m * T / (e * B) ^ 2) := by positivity
  rw [soundGyroradius_sq hT hm, diamagneticFrequency, eq_div_iff hden.ne']
  constructor
  · rintro ⟨n₁, u, v, h⟩
    set c := Real.pi / 2 / (k ^ 2 + l ^ 2)
    have h1 := h.continuity 0 (c * k) (c * l)
    simp only [h.electron_equilibrium, h.velocity_x, h.velocity_y] at h1
    have h2 : k * (c * k) + l * (c * l) - ω * 0 = Real.pi / 2 := by
      have : c * (k ^ 2 + l ^ 2) = Real.pi / 2 := div_mul_cancel₀ _ hkl
      linear_combination this
    rw [hcont, h2, Real.sin_pi_div_two, mul_one] at h1
    have h3 := (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (mul_ne_zero ha hn) (div_ne_zero he hT.ne'))
    linarith
  · intro h
    refine ⟨_, _, _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun t x y => ?_,
      by fun_prop⟩
    rw [hcont, h]
    ring

end Plasma
