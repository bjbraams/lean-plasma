/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
/-!

# Transport of a trace impurity

The inward flux of heavy impurities and the effect of a temperature gradient.

## i. Overview

Friction with the main ions drives a radial flux of a heavy impurity with the charge number `Z` and
a small density `n_Z`. In terms of the density `n` and the temperature `T` of the main ions the flux
has the form

`Γ = D (-dn_Z/dr + Z n_Z (n⁻¹ dn/dr + H T⁻¹ dT/dr))`,

where the diffusivity `D > 0` and the number `H` depend on the collision regime and are supplied.
The first gradient on the right is the diffusion of the impurity. The second term is a pinch
towards the maximum of the main ion density, scaled by the charge. With a negative number `H` a
temperature gradient drives an outward flux, which is called temperature screening.

In a steady state without flux the impurity density is proportional to `(n T^H)^Z`. For a peaked
density the impurity accumulates in the centre unless the screening is strong enough.

## ii. Key results

- `Plasma.impurityFlux` : The flux of the impurity.
- `Plasma.impurity_density_eq` : The impurity density without flux.
- `Plasma.impurity_convection_neg_iff` : The condition for an inward convection.
- `Plasma.impurity_accumulation_iff` : The condition for accumulation between two radii.

## iii. Table of contents

- A. The flux
- B. The steady state
- C. Accumulation and screening

## iv. References

* S. P. Hirshman and D. J. Sigmar, Neoclassical transport of impurities in tokamak plasmas.
  [ref: hirshman_sigmar_1981]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open Set

/-!

## A. The flux

-/

/-- The flux of a trace impurity with the density `nZ`, the density gradient `nZ'`, the charge
number `Z` and the diffusivity `D`. The main ions have the density `n` and the temperature `T` with
the gradients `n'` and `T'`, and `H` is the coefficient of the temperature gradient. -/
noncomputable def impurityFlux (D Z H nZ nZ' n n' T T' : ℝ) : ℝ :=
  D * (-nZ' + Z * nZ * (n' / n + H * (T' / T)))

/-- The flux is the sum of the diffusion and of the convection with the velocity
`D Z (n' / n + H T' / T)`. -/
lemma impurityFlux_eq_add (D Z H nZ nZ' n n' T T' : ℝ) :
    impurityFlux D Z H nZ nZ' n n' T T' =
      -D * nZ' + D * Z * (n' / n + H * (T' / T)) * nZ := by
  rw [impurityFlux]
  ring

/-!

## B. The steady state

-/

variable {Z H D : ℝ} {nZ n T nZ' n' T' : ℝ → ℝ}

/-- If the flux of the impurity is zero on an interval, then the impurity density is proportional
to `n^Z T^(Z H)`. -/
lemma impurity_density_eq (hD : D ≠ 0) {a b : ℝ} (hnZ : ∀ r ∈ Icc a b, HasDerivAt nZ (nZ' r) r)
    (hn : ∀ r ∈ Icc a b, HasDerivAt n (n' r) r) (hT : ∀ r ∈ Icc a b, HasDerivAt T (T' r) r)
    (hn0 : ∀ r ∈ Icc a b, 0 < n r) (hT0 : ∀ r ∈ Icc a b, 0 < T r)
    (hflux : ∀ r ∈ Icc a b, impurityFlux D Z H (nZ r) (nZ' r) (n r) (n' r) (T r) (T' r) = 0)
    {r : ℝ} (hr : r ∈ Icc a b) :
    nZ r = nZ a * ((n r / n a) ^ Z * (T r / T a) ^ (Z * H)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hr.1.trans hr.2)
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun s => nZ s * (n s ^ (-Z) * T s ^ (-(Z * H)))) 0 s := by
    have h1 := hn0 s hs
    have h2 := hT0 s hs
    have h3 : nZ' s = Z * nZ s * (n' s / n s + H * (T' s / T s)) := by
      have := (mul_eq_zero.mp (hflux s hs)).resolve_left hD
      linarith
    refine ((hnZ s hs).fun_mul (((hn s hs).rpow_const (p := -Z) (Or.inl h1.ne')).fun_mul
      ((hT s hs).rpow_const (p := -(Z * H)) (Or.inl h2.ne')))).congr_deriv ?_
    rw [h3, Real.rpow_sub_one h1.ne', Real.rpow_sub_one h2.ne']
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (a := a) (b := b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) r hr
  have h1 := hn0 r hr
  have h2 := hT0 r hr
  have h3 := hn0 a ha
  have h4 := hT0 a ha
  rw [Real.div_rpow h1.le h3.le, Real.div_rpow h2.le h4.le]
  simp only [Real.rpow_neg h1.le, Real.rpow_neg h2.le, Real.rpow_neg h3.le,
    Real.rpow_neg h4.le] at h
  field_simp at h ⊢
  exact h

/-!

## C. Accumulation and screening

-/

/-- The convection of the impurity is inward if and only if the gradients satisfy
`n' / n + H T' / T < 0`. For decreasing profiles this holds for all `H ≥ 0`, and for a negative `H`
only if the density gradient is stronger than `|H|` times the temperature gradient. -/
lemma impurity_convection_neg_iff (hD : 0 < D) (hZ : 0 < Z) (n n' T T' : ℝ) :
    D * Z * (n' / n + H * (T' / T)) < 0 ↔ n' / n < -H * (T' / T) := by
  have h := mul_lt_mul_iff_right₀ (b := n' / n + H * (T' / T)) (c := 0) (mul_pos hD hZ)
  rw [mul_zero] at h
  rw [h]
  constructor <;> intro h <;> linarith

/-- In a steady state without flux the impurity density at the radius `a` exceeds the value at the
radius `b` if and only if `n T^H` does. The ratio is the power `Z` of the ratio of `n T^H`. -/
lemma impurity_accumulation_iff (hD : D ≠ 0) (hZ : 0 < Z) {a b : ℝ} (hab : a ≤ b)
    (hnZ : ∀ r ∈ Icc a b, HasDerivAt nZ (nZ' r) r)
    (hn : ∀ r ∈ Icc a b, HasDerivAt n (n' r) r) (hT : ∀ r ∈ Icc a b, HasDerivAt T (T' r) r)
    (hn0 : ∀ r ∈ Icc a b, 0 < n r) (hT0 : ∀ r ∈ Icc a b, 0 < T r) (hnZ0 : 0 < nZ a)
    (hflux : ∀ r ∈ Icc a b, impurityFlux D Z H (nZ r) (nZ' r) (n r) (n' r) (T r) (T' r) = 0) :
    nZ b < nZ a ↔ n b * T b ^ H < n a * T a ^ H := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have h1 := hn0 a ha
  have h2 := hT0 a ha
  have h3 := hn0 b hb
  have h4 := hT0 b hb
  have h5 : (n b / n a) ^ Z * (T b / T a) ^ (Z * H) =
      (n b * T b ^ H / (n a * T a ^ H)) ^ Z := by
    rw [mul_div_mul_comm, Real.mul_rpow (by positivity) (by positivity),
      ← Real.div_rpow h4.le h2.le, ← Real.rpow_mul (by positivity), mul_comm H Z]
  rw [impurity_density_eq hD hnZ hn hT hn0 hT0 hflux hb, h5, mul_lt_iff_lt_one_right hnZ0,
    Real.rpow_lt_one_iff_of_pos (by positivity), div_lt_one (by positivity)]
  constructor
  · rintro (h | h)
    · exact absurd h.2 hZ.not_gt
    · exact h.1
  · exact fun h => Or.inr ⟨h, hZ⟩

end Plasma
