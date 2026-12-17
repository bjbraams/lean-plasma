/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Plasma.ClassicalMechanics.ChargedParticle.MagneticMirror
/-!

# Passing and trapped orbits in a tokamak

The separation of passing and trapped particles on a circular flux surface.

## i. Overview

On a circular surface of a tokamak with the inverse aspect ratio `ε` the field strength is
`B₀ / (1 + ε cos θ)`. It has its maximum `B₀ / (1 - ε)` on the inner side, at `θ = π`. A particle
that follows a field line therefore moves in a periodic magnetic well. With the connection length
`L` the arclength along the line is `L θ`.

At fixed kinetic energy `ℰ` the orbit is classified by `λ = μ / ℰ`, where `μ` is the magnetic
moment. A particle with `λ B₀ < 1 - ε` passes the inner side and goes around the torus. A particle
with `λ B₀ > 1 - ε` is trapped on the outer side. For `λ B₀ = 1 - ε` the parallel velocity is zero
only on the inner side.

The drift across the surfaces is left out here.

## ii. Key results

- `Plasma.tokamakField` : The field strength along a field line.
- `Plasma.tokamakField_le` : Its maximum.
- `ClassicalMechanics.MirrorOrbit.tokamak_trapped` : Trapped orbits.
- `ClassicalMechanics.MirrorOrbit.tokamak_passing` : Passing orbits.
- `ClassicalMechanics.MirrorOrbit.tokamak_marginal` : Marginal orbits.

## iii. Table of contents

- A. The field strength
- B. The classification of orbits

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open Set

variable {B₀ ε L m μ ℰ : ℝ}

/-!

## A. The field strength

-/

/-- The field strength `B₀ / (1 + ε cos (l / L))` as a function of the arclength `l` along a field
line with the connection length `L`. -/
noncomputable def tokamakField (B₀ ε L l : ℝ) : ℝ := B₀ / (1 + ε * Real.cos (l / L))

/-- The field strength is at most `B₀ / (1 - ε)`. -/
lemma tokamakField_le (hB : 0 ≤ B₀) (hε : 0 ≤ ε) (hε1 : ε < 1) (l : ℝ) :
    tokamakField B₀ ε L l ≤ B₀ / (1 - ε) := by
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (l / L)) hε
  exact div_le_div_of_nonneg_left hB (by linarith) (by linarith)

/-- The maximum is attained on the inner side at `θ = π`. -/
lemma tokamakField_pi (hL : L ≠ 0) : tokamakField B₀ ε L (Real.pi * L) = B₀ / (1 - ε) := by
  rw [tokamakField, mul_div_cancel_right₀ _ hL, Real.cos_pi]
  ring_nf

/-- The maximum is attained on the inner side at `θ = -π`. -/
lemma tokamakField_neg_pi (hL : L ≠ 0) :
    tokamakField B₀ ε L (-(Real.pi * L)) = B₀ / (1 - ε) := by
  rw [← tokamakField_pi hL, tokamakField, tokamakField, neg_div, Real.cos_neg]

/-- Between two passages of the inner side the field strength is below the maximum. -/
lemma tokamakField_lt (hB : 0 < B₀) (hε : 0 < ε) (hε1 : ε < 1) (hL : 0 < L) {l : ℝ}
    (hl : l ∈ Ioo (-(Real.pi * L)) (Real.pi * L)) : tokamakField B₀ ε L l < B₀ / (1 - ε) := by
  have h1 : |l / L| < Real.pi := by
    rw [abs_lt, lt_div_iff₀ hL, div_lt_iff₀ hL, neg_mul]
    exact hl
  have h2 : -1 < Real.cos (l / L) := by
    rw [← Real.cos_abs, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h1
  have h3 := mul_lt_mul_of_pos_left h2 hε
  exact div_lt_div_of_pos_left hB (by linarith) (by linarith)

/-!

## B. The classification of orbits

-/

namespace MirrorOrbit

variable (o : MirrorOrbit (tokamakField B₀ ε L) m μ ℰ)

/-- A particle with `λ B₀ > 1 - ε`, where `λ = μ / ℰ`, does not reach the inner side. -/
lemma tokamak_trapped (hm : 0 ≤ m) (hℰ : 0 < ℰ) (hε1 : ε < 1) (hL : L ≠ 0)
    (h : 1 - ε < μ / ℰ * B₀) {t₀ : ℝ}
    (h₀ : o.position t₀ ∈ Ioo (-(Real.pi * L)) (Real.pi * L)) (t : ℝ) :
    o.position t ∈ Ioo (-(Real.pi * L)) (Real.pi * L) := by
  refine o.mem_Ioo_of_lt hm (tokamakField_neg_pi hL) (tokamakField_pi hL) ?_ h₀ t
  rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hε1)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hℰ] at h
  linarith

/-- A particle with `λ B₀ < 1 - ε`, where `λ = μ / ℰ`, passes the inner side. -/
lemma tokamak_passing (hm : 0 < m) (hμ : 0 ≤ μ) (hℰ : 0 < ℰ) (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hε1 : ε < 1) (h : μ / ℰ * B₀ < 1 - ε) (t₀ : ℝ) :
    ∃ t > t₀, o.position t ∉ Icc (-(Real.pi * L)) (Real.pi * L) := by
  refine o.exists_notMem_Icc_of_lt hm hμ (fun l _ => tokamakField_le hB hε hε1 l) ?_ t₀
  rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hε1)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hℰ] at h
  linarith

/-- For `λ B₀ = 1 - ε` the parallel velocity is zero on the inner side and nonzero between two
passages of the inner side. -/
lemma tokamak_marginal (hm : m ≠ 0) (hμ : 0 < μ) (hℰ : 0 < ℰ) (hB : 0 < B₀) (hε : 0 < ε)
    (hε1 : ε < 1) (hL : 0 < L) (h : μ / ℰ * B₀ = 1 - ε) (t : ℝ) :
    (o.position t = Real.pi * L → o.velocity t = 0) ∧
      (o.position t ∈ Ioo (-(Real.pi * L)) (Real.pi * L) → o.velocity t ≠ 0) := by
  have h1 : ℰ = μ * (B₀ / (1 - ε)) := by
    rw [← mul_div_assoc, eq_div_iff (sub_pos.mpr hε1).ne', ← h]
    field_simp
  exact ⟨fun ht => o.velocity_eq_zero_of_eq hm h1 (by rw [ht, tokamakField_pi hL.ne']),
    o.velocity_ne_zero_of_eq hμ (fun l hl => tokamakField_lt hB hε hε1 hL hl) h1⟩

end MirrorOrbit

end Plasma
