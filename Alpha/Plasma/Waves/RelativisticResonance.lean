/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibAlpha.Relativity.Special.ChargedParticle.Momentum
public import Alpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-!

# The relativistic cyclotron resonance

The resonant momenta of an electron form a conic section.

## i. Overview

An electron with the momentum `p` and the relativistic factor `γ = √(1 + p² / (m c)²)` is in
resonance with the harmonic `j` of a wave with the frequency `ω` and the parallel wave number `k` if

`γ ω - k p_∥ / m = j Ω`,

where `Ω` is the gyrofrequency for the rest mass. With `u = p_∥ / (m c)`, `w = p_⊥ / (m c)`, the
parallel refractive index `n = c k / ω` and `y = j Ω / ω` this is `√(1 + u² + w²) = y + n u`.

The resonant set in the plane of `u` and `w` depends on `n`.

- If `|n| < 1`, then it is an ellipse for `y > √(1 - n²)`, a single point for `y = √(1 - n²)` and
  empty for smaller `y`.
- If `|n| = 1`, then it is a parabola for `y > 0` and empty for `y ≤ 0`.
- If `|n| > 1`, then it is one branch of a hyperbola for each `y`.

For perpendicular propagation, `n = 0`, the set is the circle `u² + w² = y² - 1`. The change of the
mass with the energy is then the only cause of the width of the resonance.

## ii. Key results

- `Plasma.IsRelativisticResonance` : The resonance condition.
- `Plasma.isRelativisticResonance_iff_frequency` : The condition in terms of the frequencies.
- `ClassicalMechanics.ChargedParticle.isRelativisticResonance_iff_lorentzFactor` : The condition for
  a particle with a given momentum.
- `ClassicalMechanics.ChargedParticle.isRelativisticResonance_iff_velocity` : The frequency of the
  wave, shifted by the velocity along the field, is a multiple of the relativistic gyrofrequency `Ω
  / γ`.
- `Plasma.isRelativisticResonance_iff_ellipse` and the results that follow : The case `|n| < 1`.
- `Plasma.isRelativisticResonance_iff_parabola` : The case `|n| = 1`.
- `Plasma.isRelativisticResonance_iff_hyperbola` : The case `|n| > 1`.

## iii. Table of contents

- A. The resonance condition
- B. The ellipse
- C. The parabola
- D. The hyperbola

## iv. References

* T. H. Stix, Waves in Plasmas. [ref: stix_1992]
* N. J. Fisch, Theory of current drive in plasmas. [ref: fisch_1987]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace

variable {n y u w : ℝ}

/-!

## A. The resonance condition

-/

/-- The relativistic resonance condition `γ = y + n u` for the parallel and perpendicular momentum
`u` and `w` in units of `m c`, the parallel refractive index `n` and the ratio `y` of the harmonic
of the rest-mass gyrofrequency to the wave frequency. -/
def IsRelativisticResonance (n y u w : ℝ) : Prop := √(1 + u ^ 2 + w ^ 2) = y + n * u

/-- The condition `γ ω - k p_∥ / m = j Ω` in terms of the normalized quantities. -/
lemma isRelativisticResonance_iff_frequency {m c ω : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hω : ω ≠ 0)
    (k jΩ p q : ℝ) : √(1 + (p ^ 2 + q ^ 2) / (m * c) ^ 2) * ω - k * p / m = jΩ ↔
      IsRelativisticResonance (c * k / ω) (jΩ / ω) (p / (m * c)) (q / (m * c)) := by
  have h1 : 1 + (p ^ 2 + q ^ 2) / (m * c) ^ 2 = 1 + (p / (m * c)) ^ 2 + (q / (m * c)) ^ 2 := by
    ring
  have h2 : c * k / ω * (p / (m * c)) = k * p / m / ω := by field_simp
  rw [IsRelativisticResonance, h1, h2, ← add_div, eq_div_iff hω, sub_eq_iff_eq_add]

/-- The resonance condition `γ ω - k p_∥ / m = j Ω` for a particle of species `s` with the momentum
`p` in a magnetic field along the unit vector `b`. Here `γ` is the Lorentz factor, `p_∥` the
component of the momentum along the field, `B` the field strength and `j` the harmonic. -/
lemma _root_.ClassicalMechanics.ChargedParticle.isRelativisticResonance_iff_lorentzFactor
    (s : ChargedParticle) (c : SpeedOfLight)
    {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) {ω : ℝ} (hω : ω ≠ 0) (k B : ℝ) (j : ℤ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p * ω - k * ⟪p, b⟫_ℝ / s.mass = j * s.gyrofrequency B ↔
      IsRelativisticResonance (c * k / ω) (j * s.gyrofrequency B / ω) (⟪p, b⟫_ℝ / (s.mass * c))
        (‖p - ⟪p, b⟫_ℝ • b‖ / (s.mass * c)) := by
  have hn : ‖p‖ ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ‖p - ⟪p, b⟫_ℝ • b‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← isRelativisticResonance_iff_frequency s.mass_ne_zero c.pos.ne' hω, lorentzFactor, hn]

/-- The resonance condition `ω - k v_∥ = j Ω / γ` in terms of the velocity `v_∥` of the particle
along the magnetic field and its gyrofrequency `Ω / γ`. -/
lemma _root_.ClassicalMechanics.ChargedParticle.isRelativisticResonance_iff_velocity
    (s : ChargedParticle) (c : SpeedOfLight)
    {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) {ω : ℝ} (hω : ω ≠ 0) (k B : ℝ) (j : ℤ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ω - k * ⟪s.relativisticVelocity c p, b⟫_ℝ = j * (s.gyrofrequency B / s.lorentzFactor c p) ↔
      IsRelativisticResonance (c * k / ω) (j * s.gyrofrequency B / ω) (⟪p, b⟫_ℝ / (s.mass * c))
        (‖p - ⟪p, b⟫_ℝ • b‖ / (s.mass * c)) := by
  have hm := s.mass_ne_zero
  have hg := s.lorentzFactor_ne_zero c p
  have h1 : s.lorentzFactor c p * (ω - k * ⟪s.relativisticVelocity c p, b⟫_ℝ) =
      s.lorentzFactor c p * ω - k * ⟪p, b⟫_ℝ / s.mass := by
    rw [relativisticVelocity, real_inner_smul_left]
    field_simp
  have h2 : s.lorentzFactor c p * (j * (s.gyrofrequency B / s.lorentzFactor c p)) =
      j * s.gyrofrequency B := by field_simp
  rw [← s.isRelativisticResonance_iff_lorentzFactor c hb hω, ← mul_right_inj' hg, h1, h2]

/-- The resonance condition without the square root. -/
lemma isRelativisticResonance_iff_sq :
    IsRelativisticResonance n y u w ↔ 1 + u ^ 2 + w ^ 2 = (y + n * u) ^ 2 ∧ 0 ≤ y + n * u := by
  have h0 : 0 ≤ 1 + u ^ 2 + w ^ 2 := by positivity
  rw [IsRelativisticResonance]
  constructor
  · intro h
    rw [← h]
    exact ⟨(Real.sq_sqrt h0).symm, Real.sqrt_nonneg _⟩
  · rintro ⟨h1, h2⟩
    rw [h1, Real.sqrt_sq h2]

/-- At a resonance `y + n u ≥ 1`, since the relativistic factor is at least one. -/
lemma IsRelativisticResonance.one_le (h : IsRelativisticResonance n y u w) : 1 ≤ y + n * u := by
  rw [← h]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u, sq_nonneg w])

/-!

## B. The ellipse

-/

/-- For `|n| < 1` the resonance condition is the equation of an ellipse, with the restriction
`y > 0`. The right-hand side is negative for `y² < 1 - n²`. -/
lemma isRelativisticResonance_iff_ellipse (hn : n ^ 2 < 1) :
    IsRelativisticResonance n y u w ↔ 0 < y ∧
      (1 - n ^ 2) * (u - n * y / (1 - n ^ 2)) ^ 2 + w ^ 2 =
        (y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2) := by
  have h0 : 0 < 1 - n ^ 2 := by linarith
  have heq : (1 - n ^ 2) * (u - n * y / (1 - n ^ 2)) ^ 2 + w ^ 2 -
      (y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2) = 1 + u ^ 2 + w ^ 2 - (y + n * u) ^ 2 := by
    field_simp
    ring
  rw [isRelativisticResonance_iff_sq, ← sub_eq_zero (b := (y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2)),
    heq, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    by_contra hy
    have h3 : (y + n * u) ^ 2 ≤ (n * u) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
    nlinarith [sq_nonneg u, sq_nonneg w, mul_nonneg h0.le (sq_nonneg u)]
  · rintro ⟨hy, h1⟩
    refine ⟨h1, ?_⟩
    by_contra hneg
    have h3 : (y + n * u) ^ 2 ≤ (n * u) ^ 2 := by
      nlinarith [mul_pos hy (neg_pos.mpr (not_le.mp hneg)), sq_nonneg y]
    nlinarith [sq_nonneg u, sq_nonneg w, mul_nonneg h0.le (sq_nonneg u)]

/-- For `|n| < 1` and `y < √(1 - n²)` there is no resonance. -/
lemma not_isRelativisticResonance_of_lt (hn : n ^ 2 < 1) (hy : y < √(1 - n ^ 2)) :
    ¬ IsRelativisticResonance n y u w := by
  rw [isRelativisticResonance_iff_ellipse hn]
  rintro ⟨hy0, h⟩
  have h0 : 0 < 1 - n ^ 2 := by linarith
  have h1 : y ^ 2 < 1 - n ^ 2 := by rwa [← Real.lt_sqrt hy0.le]
  have h2 : (y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2) < 0 := div_neg_of_neg_of_pos (by linarith) h0
  have h3 : 0 ≤ (1 - n ^ 2) * (u - n * y / (1 - n ^ 2)) ^ 2 + w ^ 2 := by positivity
  linarith

/-- For `|n| < 1` and `y = √(1 - n²)` the resonance is at the single point `u = n / √(1 - n²)`,
`w = 0`. -/
lemma isRelativisticResonance_iff_of_eq (hn : n ^ 2 < 1) (hy : y = √(1 - n ^ 2)) :
    IsRelativisticResonance n y u w ↔ u = n / y ∧ w = 0 := by
  have h0 : 0 < 1 - n ^ 2 := by linarith
  have hy0 : 0 < y := hy ▸ Real.sqrt_pos.mpr h0
  have h1 : y ^ 2 = 1 - n ^ 2 := hy ▸ Real.sq_sqrt h0.le
  rw [isRelativisticResonance_iff_ellipse hn, ← h1, sub_self, zero_div]
  have h2 : n * y / y ^ 2 = n / y := by field_simp
  rw [h2]
  constructor
  · rintro ⟨-, h⟩
    have h3 : 0 ≤ y ^ 2 * (u - n / y) ^ 2 := by positivity
    have h4 : y ^ 2 * (u - n / y) ^ 2 = 0 := by nlinarith [sq_nonneg w]
    have h5 : (u - n / y) ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left (by positivity)
    refine ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5),
      pow_eq_zero_iff two_ne_zero |>.mp ?_⟩
    linarith
  · rintro ⟨h3, h4⟩
    refine ⟨hy0, ?_⟩
    rw [h3, h4]
    ring

/-- For `|n| < 1` and `y > √(1 - n²)` the semiaxes of the ellipse are positive. The ellipse has the
semiaxis `√(y² - (1 - n²)) / (1 - n²)` along `u` and the semiaxis `√((y² - (1 - n²)) / (1 - n²))`
along `w`. -/
lemma isRelativisticResonance_iff_semiaxes (hn : n ^ 2 < 1) (hy : √(1 - n ^ 2) < y) :
    0 < √(y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2) ∧ 0 < √((y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2)) ∧
      (IsRelativisticResonance n y u w ↔
        ((u - n * y / (1 - n ^ 2)) / (√(y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2))) ^ 2 +
          (w / √((y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2))) ^ 2 = 1) := by
  have h0 : 0 < 1 - n ^ 2 := by linarith
  have hy0 : 0 < y := (Real.sqrt_nonneg _).trans_lt hy
  have h1 : 0 < y ^ 2 - (1 - n ^ 2) := by
    rw [sub_pos]
    exact (Real.sqrt_lt' hy0).mp hy
  refine ⟨by positivity, by positivity, ?_⟩
  rw [isRelativisticResonance_iff_ellipse hn, and_iff_right hy0, div_pow _ (√_ / _),
    div_pow (√(y ^ 2 - (1 - n ^ 2))), div_pow w, Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity)]
  have h2 : (u - n * y / (1 - n ^ 2)) ^ 2 / ((y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2) ^ 2) +
      w ^ 2 / ((y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2)) =
      ((1 - n ^ 2) * (u - n * y / (1 - n ^ 2)) ^ 2 + w ^ 2) /
        ((y ^ 2 - (1 - n ^ 2)) / (1 - n ^ 2)) := by
    have h3 := h0.ne'
    have h4 := h1.ne'
    generalize u - n * y / (1 - n ^ 2) = z
    field_simp
  rw [h2, div_eq_one_iff_eq (by positivity)]

/-!

## C. The parabola

-/

/-- For `|n| = 1` the resonance is the parabola `w² = y² - 1 + 2 n y u` if `y > 0`, and there is no
resonance if `y ≤ 0`. -/
lemma isRelativisticResonance_iff_parabola (hn : n ^ 2 = 1) :
    IsRelativisticResonance n y u w ↔ 0 < y ∧ w ^ 2 = y ^ 2 - 1 + 2 * n * y * u := by
  rw [isRelativisticResonance_iff_sq]
  have heq : (y + n * u) ^ 2 = y ^ 2 + 2 * n * y * u + u ^ 2 := by linear_combination u ^ 2 * hn
  rw [heq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    by_contra hy
    have h3 : (y + n * u) ^ 2 ≤ (n * u) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
    have h4 : (n * u) ^ 2 = u ^ 2 := by linear_combination u ^ 2 * hn
    nlinarith [sq_nonneg w]
  · rintro ⟨hy, h1⟩
    refine ⟨by linarith, ?_⟩
    have h3 : 2 * y * (y + n * u) = 1 + w ^ 2 + y ^ 2 := by linarith
    have h4 : 0 < 2 * y * (y + n * u) := by rw [h3]; positivity
    exact (pos_of_mul_pos_right h4 (by linarith)).le

/-!

## D. The hyperbola

-/

/-- For `|n| > 1` the resonance is the branch of a hyperbola on which `n (u + n y / (n² - 1))` is
positive. -/
lemma isRelativisticResonance_iff_hyperbola (hn : 1 < n ^ 2) :
    IsRelativisticResonance n y u w ↔ 0 < n * (u + n * y / (n ^ 2 - 1)) ∧
      (n ^ 2 - 1) * (u + n * y / (n ^ 2 - 1)) ^ 2 - w ^ 2 = 1 + y ^ 2 / (n ^ 2 - 1) := by
  have h0 : 0 < n ^ 2 - 1 := by linarith
  have heq : (n ^ 2 - 1) * (u + n * y / (n ^ 2 - 1)) ^ 2 - w ^ 2 - (1 + y ^ 2 / (n ^ 2 - 1)) =
      (y + n * u) ^ 2 - (1 + u ^ 2 + w ^ 2) := by
    field_simp
    ring
  have hlin : n * (u + n * y / (n ^ 2 - 1)) = (y + n * u) + y / (n ^ 2 - 1) := by
    field_simp
    ring
  rw [isRelativisticResonance_iff_sq, ← sub_eq_zero (b := 1 + y ^ 2 / (n ^ 2 - 1)), heq,
    sub_eq_zero, eq_comm (a := (y + n * u) ^ 2)]
  set z := u + n * y / (n ^ 2 - 1) with hz
  have hbound (h : 1 + u ^ 2 + w ^ 2 = (y + n * u) ^ 2) : (y / (n ^ 2 - 1)) ^ 2 < (n * z) ^ 2 := by
    have h1 : (n ^ 2 - 1) * z ^ 2 = 1 + w ^ 2 + y ^ 2 / (n ^ 2 - 1) := by
      rw [← sub_eq_zero] at h
      linarith
    have h2 : y ^ 2 / (n ^ 2 - 1) = (n ^ 2 - 1) * (y / (n ^ 2 - 1)) ^ 2 := by field_simp
    rw [h2] at h1
    have h3 : 0 < (n ^ 2 - 1) * (z ^ 2 - (y / (n ^ 2 - 1)) ^ 2) := by nlinarith [sq_nonneg w]
    have h4 := pos_of_mul_pos_right h3 h0.le
    nlinarith [sq_nonneg z, mul_nonneg h0.le (sq_nonneg z)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    by_contra hneg
    have h3 := hbound h1
    have h4 : y / (n ^ 2 - 1) ≤ n * z := by rw [hlin]; linarith
    nlinarith [not_lt.mp hneg]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have h3 := abs_lt_of_sq_lt_sq (hbound h2) h1.le
    have h4 := (abs_lt.mp h3).2
    rw [hlin] at h4
    linarith

/-- For `|n| > 1` there is for each `y` and each perpendicular momentum exactly one resonant
parallel momentum. -/
lemma existsUnique_isRelativisticResonance (hn : 1 < n ^ 2) (y w : ℝ) :
    ∃! u, IsRelativisticResonance n y u w := by
  have h0 : 0 < n ^ 2 - 1 := by linarith
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  set s := (1 + w ^ 2 + y ^ 2 / (n ^ 2 - 1)) / (n ^ 2 - 1) with hs
  have hs0 : 0 < s := by positivity
  have hiff (u : ℝ) : IsRelativisticResonance n y u w ↔
      n * (u + n * y / (n ^ 2 - 1)) = |n| * √s := by
    rw [isRelativisticResonance_iff_hyperbola hn]
    set z := u + n * y / (n ^ 2 - 1)
    have h1 : (n ^ 2 - 1) * z ^ 2 - w ^ 2 = 1 + y ^ 2 / (n ^ 2 - 1) ↔ z ^ 2 = s := by
      rw [hs, eq_div_iff h0.ne']
      constructor <;> intro h <;> linarith
    rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      rw [← h3, Real.sqrt_sq_eq_abs, ← abs_mul, abs_of_pos h2]
    · intro h2
      have h3 : 0 < |n| * √s := mul_pos (abs_pos.mpr hn0) (Real.sqrt_pos.mpr hs0)
      refine ⟨h2 ▸ h3, ?_⟩
      have h4 : n ^ 2 * z ^ 2 = n ^ 2 * s := by
        rw [← mul_pow, h2, mul_pow, sq_abs, Real.sq_sqrt hs0.le]
      exact mul_left_cancel₀ (pow_ne_zero 2 hn0) h4
  refine ⟨|n| * √s / n - n * y / (n ^ 2 - 1), ?_, fun u hu => ?_⟩
  · simp only [hiff]
    field_simp
    ring
  · replace hu := (hiff u).mp hu
    rw [← hu]
    field_simp
    ring

end Plasma
