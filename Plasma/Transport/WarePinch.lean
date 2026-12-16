/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!

# The inward pinch of trapped particles

The toroidal electric field moves trapped particles towards the magnetic axis.

## i. Overview

In the equatorial plane of a tokamak of large aspect ratio let `A(t, r)` be the toroidal component
of the vector potential at the minor radius `r`. The toroidal electric field is `E = -∂A/∂t` and the
poloidal magnetic field is `B = -∂A/∂r`. For a particle of mass `m` and charge `q` the toroidal
canonical momentum per unit major radius is `m v + q A(t, r)`, with the toroidal velocity `v`.

A trapped particle has `v = 0` at each turning point. By conservation of the canonical momentum all
turning points of an orbit lie on a curve of constant `A(t, r)`. This curve moves with the velocity
`dr/dt = -E / B`, which does not depend on the charge and the mass. The velocity is directed inward
if `E` and `B` have the same sign, as for the electric field that drives the plasma current. The
magnitude exceeds the velocity `E B / B_tot²` of the electric drift by a large factor, as it
contains only the poloidal field.

## ii. Key results

- `Plasma.turningPoint_potential_eq` : The vector potential is the same at all turning points.
- `Plasma.hasDerivAt_turningPoint` : The velocity of the turning points.
- `Plasma.turningPoint_displacement` : The displacement in uniform fields.

## iii. Table of contents

- A. Turning points and canonical momentum
- B. The velocity of the turning points

## iv. References

* A. A. Ware, Pinch effect for trapped particles in a tokamak. [ref: ware_1970]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

/-!

## A. Turning points and canonical momentum

-/

/-- If the toroidal canonical momentum `m v + q A` is conserved, then the vector potential has the
same value at all times when the toroidal velocity is zero. -/
lemma turningPoint_potential_eq {m q : ℝ} (hq : q ≠ 0) {A : ℝ × ℝ → ℝ} {r v : ℝ → ℝ}
    (hP : ∀ t t', m * v t + q * A (t, r t) = m * v t' + q * A (t', r t')) {t t' : ℝ} (ht : v t = 0)
    (ht' : v t' = 0) : A (t, r t) = A (t', r t') := by
  have h := hP t t'
  rw [ht, ht', mul_zero, zero_add, zero_add] at h
  exact mul_left_cancel₀ hq h

/-!

## B. The velocity of the turning points

-/

/-- The turning points of a trapped particle move along a curve `ρ` on which the vector potential is
constant, with the velocity `-E / B`. Here `E = -∂A/∂t` is the toroidal electric field and
`B = -∂A/∂r` is the poloidal magnetic field. -/
lemma hasDerivAt_turningPoint {A : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ} {ρ' E B t : ℝ} {A' : ℝ × ℝ →L[ℝ] ℝ}
    (hA : HasFDerivAt A A' (t, ρ t)) (hE : E = -A' (1, 0)) (hB : B = -A' (0, 1)) (hB0 : B ≠ 0)
    (hρ : HasDerivAt ρ ρ' t) (hconst : ∀ t', A (t', ρ t') = A (t, ρ t)) : ρ' = -E / B := by
  have h1 := hA.comp_hasDerivAt (f := fun t => (t, ρ t)) t ((hasDerivAt_id t).prodMk hρ)
  have h2 : HasDerivAt (A ∘ fun t => (t, ρ t)) 0 t :=
    (hasDerivAt_const t (A (t, ρ t))).congr_of_eventuallyEq (.of_forall hconst)
  have h3 := h1.unique h2
  have h4 : ((1, ρ') : ℝ × ℝ) = (1, 0) + ρ' • (0, 1) := by simp
  rw [h4, map_add, map_smul, smul_eq_mul] at h3
  rw [eq_div_iff hB0, hE, hB]
  linarith

/-- In uniform fields, with `A = -E t - B r`, the turning points at two times differ by
`-(E / B) (t' - t)` in the radius. -/
lemma turningPoint_displacement {m q E B : ℝ} (hq : q ≠ 0) (hB : B ≠ 0) {r v : ℝ → ℝ}
    (hP : ∀ t t', m * v t + q * (-E * t - B * r t) = m * v t' + q * (-E * t' - B * r t'))
    {t t' : ℝ} (ht : v t = 0) (ht' : v t' = 0) : r t' - r t = -(E / B) * (t' - t) := by
  have h := turningPoint_potential_eq (A := fun p => -E * p.1 - B * p.2) hq hP ht ht'
  field_simp
  simp only at h
  linarith

/-- The turning points move inward if the electric field and the poloidal field have the same
sign. -/
lemma turningPoint_velocity_neg {E B : ℝ} (h : 0 < E * B) : -E / B < 0 := by
  have hB : B ≠ 0 := right_ne_zero_of_mul h.ne'
  have h1 : -E / B = -(E * B / B ^ 2) := by field_simp
  rw [h1, neg_lt_zero]
  positivity

end Plasma
