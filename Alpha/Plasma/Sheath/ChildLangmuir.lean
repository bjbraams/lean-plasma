/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The space-charge-limited current of a planar diode

The current density across a vacuum gap with zero electric field at the emitter.

## i. Overview

Particles of charge `q` and mass `m` leave an emitter at `x = 0` with negligible speed and are
accelerated by the voltage `V` across a vacuum gap of width `d`. Let `φ` be the voltage through
which the particles have been accelerated at the position `x`. Conservation of energy gives the
speed `√(2 |q| φ / m)`. With the current density `J` the charge density is `J / √(2 |q| φ / m)`, and
Poisson's equation is `φ'' = K / √φ` with `K = J / (ε₀ √(2 |q| / m))`.

The current increases with the emission until the electric field at the emitter vanishes. That this
is the largest possible current density is not proved here. The current density then has the
Child–Langmuir value `(4 ε₀ / 9) √(2 |q| / m) V^(3/2) / d²`. The charge density is infinite at the
emitter, so that the conditions there are one-sided limits.

## ii. Key results

- `Plasma.IsSpaceChargeLimited` : The equations for the gap.
- `Plasma.IsSpaceChargeLimited.potential_eq` : The potential is proportional to `x^(4/3)`.
- `Plasma.childLangmuir` : The current density.

## iii. Table of contents

- A. The equations for the gap
- B. The potential and the current

## iv. References

* C. D. Child, Discharge from hot CaO. [ref: child_1911]
* I. Langmuir, The effect of space charge and residual gases on thermionic currents in high
  vacuum. [ref: langmuir_1913]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 46, for Child's law with
  a numerical coefficient. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Filter Set Topology

/-!

## A. The equations for the gap

-/

/-- The voltage `φ` in a gap of width `d` with derivative `φ'` satisfies Poisson's equation
`φ'' = K / √φ`. At the emitter the voltage and the electric field tend to zero. -/
structure IsSpaceChargeLimited (K d : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  /-- The voltage is positive in the gap. -/
  pos : ∀ x ∈ Ioc 0 d, 0 < φ x
  /-- The function `φ'` is the derivative of the voltage. -/
  hasDerivAt : ∀ x ∈ Ioc 0 d, HasDerivAt φ (φ' x) x
  /-- Poisson's equation. -/
  poisson : ∀ x ∈ Ioc 0 d, HasDerivAt φ' (K / √(φ x)) x
  /-- The voltage vanishes at the emitter. -/
  tendsto_potential : Tendsto φ (𝓝[>] 0) (𝓝 0)
  /-- The electric field vanishes at the emitter. -/
  tendsto_field : Tendsto φ' (𝓝[>] 0) (𝓝 0)

/-- A function with derivative zero is equal to its one-sided limit. -/
private lemma eq_of_hasDerivAt_zero_of_tendsto {g : ℝ → ℝ} {d c x : ℝ}
    (hg : ∀ x ∈ Ioc 0 d, HasDerivAt g 0 x) (hlim : Tendsto g (𝓝[>] 0) (𝓝 c)) (hx : x ∈ Ioc 0 d) :
    g x = c := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hy.2
    (fun z hz => (hg z ⟨hy.1.trans_le hz.1, hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => hg z ⟨hy.1.trans hz.1, hz.2.le.trans hx.2⟩)
  rw [eq_comm, div_eq_zero_iff, or_iff_left (sub_pos.mpr hy.2).ne'] at h
  linarith

namespace IsSpaceChargeLimited

variable {K d : ℝ} {φ φ' : ℝ → ℝ}

/-!

## B. The potential and the current

-/

/-- The electric field increases from zero at the emitter. -/
lemma field_pos (h : IsSpaceChargeLimited K d φ φ') (hK : 0 < K) {x : ℝ} (hx : x ∈ Ioc 0 d) :
    0 < φ' x := by
  have hmono : StrictMonoOn φ' (Ioc 0 d) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 d)
      (fun y hy => (h.poisson y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(h.poisson y hy').deriv]
    exact div_pos hK (Real.sqrt_pos.mpr (h.pos y hy'))
  have hx2 : x / 2 ∈ Ioc 0 d := ⟨half_pos hx.1, (half_le_self hx.1.le).trans hx.2⟩
  refine lt_of_le_of_lt ?_ (hmono hx2 hx (half_lt_self hx.1))
  refine le_of_tendsto h.tendsto_field ?_
  filter_upwards [Ioo_mem_nhdsGT hx2.1] with y hy
  exact (hmono ⟨hy.1, hy.2.le.trans hx2.2⟩ hx2 hy.2).le

/-- The first integral of Poisson's equation. -/
lemma field_sq (h : IsSpaceChargeLimited K d φ φ') {x : ℝ} (hx : x ∈ Ioc 0 d) :
    φ' x ^ 2 = 4 * K * √(φ x) := by
  have hd (y : ℝ) (hy : y ∈ Ioc 0 d) :
      HasDerivAt (fun y => φ' y ^ 2 - 4 * K * √(φ y)) 0 y := by
    have hs := (Real.sqrt_pos.mpr (h.pos y hy)).ne'
    refine (((h.poisson y hy).fun_pow 2).fun_sub (((h.hasDerivAt y hy).sqrt
      (h.pos y hy).ne').const_mul (4 * K))).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun y => φ' y ^ 2 - 4 * K * √(φ y)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h.tendsto_potential
    simpa using (h.tendsto_field.pow 2).sub (h1.const_mul (4 * K))
  linarith [eq_of_hasDerivAt_zero_of_tendsto hd hlim hx]

/-- The voltage satisfies `φ ^ (3/4) = (3/2) √K x`, and is therefore proportional to `x ^ (4/3)`. -/
lemma potential_eq (h : IsSpaceChargeLimited K d φ φ') (hK : 0 < K) {x : ℝ} (hx : x ∈ Ioc 0 d) :
    φ x ^ (3 / 4 : ℝ) = 3 / 2 * √K * x := by
  have hfield (y : ℝ) (hy : y ∈ Ioc 0 d) : φ' y = 2 * √K * φ y ^ (1 / 4 : ℝ) := by
    have hp := h.pos y hy
    refine (sq_eq_sq₀ (h.field_pos hK hy).le (by positivity)).mp ?_
    rw [h.field_sq hy, mul_pow, mul_pow, Real.sq_sqrt hK.le, ← Real.rpow_mul_natCast hp.le,
      Real.sqrt_eq_rpow]
    norm_num
  have hd (y : ℝ) (hy : y ∈ Ioc 0 d) :
      HasDerivAt (fun y => φ y ^ (3 / 4 : ℝ) - 3 / 2 * √K * y) 0 y := by
    have hp := h.pos y hy
    have h1 : HasDerivAt (fun y => 3 / 2 * √K * y) (3 / 2 * √K) y := by
      simpa using (hasDerivAt_id y).const_mul (3 / 2 * √K)
    refine (((h.hasDerivAt y hy).rpow_const (p := 3 / 4) (Or.inl hp.ne')).fun_sub h1).congr_deriv ?_
    have h2 : φ y ^ (1 / 4 : ℝ) * φ y ^ (3 / 4 - 1 : ℝ) = 1 := by
      rw [← Real.rpow_add hp]
      norm_num
    rw [hfield y hy]
    linear_combination 3 / 2 * √K * h2
  have hlim : Tendsto (fun y => φ y ^ (3 / 4 : ℝ) - 3 / 2 * √K * y) (𝓝[>] 0) (𝓝 0) := by
    have h1 := h.tendsto_potential.rpow_const (p := 3 / 4) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h1
    have h2 : Tendsto (fun y : ℝ => 3 / 2 * √K * y) (𝓝[>] 0) (𝓝 (3 / 2 * √K * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  linarith [eq_of_hasDerivAt_zero_of_tendsto hd hlim hx]

/-- The voltage across the gap determines the constant in Poisson's equation. -/
lemma constant_eq (h : IsSpaceChargeLimited K d φ φ') (hK : 0 < K) (hd : 0 < d) :
    K = 4 / 9 * φ d ^ (3 / 2 : ℝ) / d ^ 2 := by
  have hp := h.pos d ⟨hd, le_rfl⟩
  have h1 := congrArg (· ^ 2) (h.potential_eq hK ⟨hd, le_rfl⟩)
  simp only [mul_pow] at h1
  rw [← Real.rpow_mul_natCast hp.le, Real.sq_sqrt hK.le] at h1
  have h2 : (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 := by norm_num
  rw [h2] at h1
  rw [h1]
  field_simp
  norm_num

end IsSpaceChargeLimited

/-- The Child–Langmuir law. The current density `J` across a gap of width `d` with the voltage
`φ d`, for particles of charge `q` and mass `m` that leave the emitter at rest and without an
electric field, is `(4 ε₀ / 9) √(2 |q| / m) (φ d)^(3/2) / d²`. -/
theorem childLangmuir {𝓕 : FreeSpace} {q m J d : ℝ} {φ φ' : ℝ → ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (hJ : 0 < J) (hd : 0 < d)
    (h : IsSpaceChargeLimited (J / (𝓕.ε₀ * √(2 * |q| / m))) d φ φ') :
    J = 4 * 𝓕.ε₀ / 9 * √(2 * |q| / m) * φ d ^ (3 / 2 : ℝ) / d ^ 2 := by
  have hε := 𝓕.ε₀_pos
  have hs : 0 < √(2 * |q| / m) := Real.sqrt_pos.mpr (by positivity)
  have h1 := h.constant_eq (by positivity) hd
  rw [div_eq_iff (by positivity)] at h1
  rw [h1]
  ring

end Plasma
