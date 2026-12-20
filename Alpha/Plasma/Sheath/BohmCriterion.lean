/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
/-!

# The Bohm criterion for a planar sheath

Cold ions enter a sheath at least at the speed of sound.

## i. Overview

A thin sheath of positive charge separates a plasma from a wall. Ions are singly charged and cold,
and they enter the sheath with the speed `u₀`. Electrons are in equilibrium with a Boltzmann
distribution. The model uses the scaled potential drop `x = -e φ / T_e ≥ 0`, the Mach number
`M = u₀ / √(T_e / m_i)`, and lengths in units of the Debye length.

Conservation of ion flux and ion energy gives the ion density `(1 + 2 x / M²)^(-1/2)` relative to
the density at the entrance. The electron density is `exp (-x)`. The potential drop satisfies
Poisson's equation `x'' = n_i - n_e`, which has a first integral. If the field vanishes at the
entrance, `(x')² / 2` equals the Sagdeev function
`M² (√(1 + 2 x / M²) - 1) + exp (-x) - 1`. This must not be negative.

The Bohm criterion states that the ions enter a sheath at least at the sound speed, `M ≥ 1`. It is
necessary for the Sagdeev function to be nonnegative near the entrance, and it is sufficient for
the function to be positive at every positive potential drop.

## ii. Key results

- `Plasma.sheathIonDensity_of_conservation` : The ion density from conservation of flux and energy.
- `Plasma.sagdeev` : The Sagdeev function of the sheath.
- `Plasma.sheath_first_integral` : The first integral of Poisson's equation.
- `Plasma.sagdeev_pos` : The Sagdeev function is positive if `M ≥ 1`.
- `Plasma.bohm_necessary` : The condition `M ≥ 1` is necessary.

## iii. Table of contents

- A. The densities
- B. The first integral
- C. Sufficiency of the Bohm criterion
- D. Necessity of the Bohm criterion

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29, for the ion sound
  velocity in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Real

/-!

## A. The densities

-/

/-- The ion density in the sheath relative to the entrance, at scaled potential drop `x` and Mach
number `M`. -/
noncomputable def sheathIonDensity (M x : ℝ) : ℝ := 1 / √(1 + 2 * x / M ^ 2)

/-- The ion density follows from conservation of the ion flux, `n u = M`, and of the ion energy,
`u² / 2 - x = M² / 2`. The ion speed `u` is in units of `√(T_e / m_i)` and the density `n` is
relative to the entrance. -/
lemma sheathIonDensity_of_conservation {M x n u : ℝ} (hM : 0 < M) (hu : 0 < u)
    (hflux : n * u = M) (henergy : u ^ 2 / 2 - x = M ^ 2 / 2) : n = sheathIonDensity M x := by
  have h : 1 + 2 * x / M ^ 2 = (u / M) ^ 2 := by
    field_simp
    linarith
  rw [sheathIonDensity, h, sqrt_sq (div_pos hu hM).le, one_div_div, eq_div_iff hu.ne', hflux]

/-- The Sagdeev function of the sheath. -/
noncomputable def sagdeev (M x : ℝ) : ℝ := M ^ 2 * (√(1 + 2 * x / M ^ 2) - 1) + exp (-x) - 1

/-- The Sagdeev function vanishes at the entrance of the sheath. -/
@[simp]
lemma sagdeev_zero (M : ℝ) : sagdeev M 0 = 0 := by simp [sagdeev]

/-!

## B. The first integral

-/

/-- The derivative of the Sagdeev function is the charge density in the sheath. -/
lemma hasDerivAt_sagdeev {M x : ℝ} (hM : 0 < M) (hx : 0 < 1 + 2 * x / M ^ 2) :
    HasDerivAt (sagdeev M) (sheathIonDensity M x - exp (-x)) x := by
  have hin : HasDerivAt (fun x => 1 + 2 * x / M ^ 2) (2 / M ^ 2) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).div_const (M ^ 2)).const_add 1
  have hsqrt := ((hin.sqrt hx.ne').sub_const 1).const_mul (M ^ 2)
  have hexp : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hs : √(1 + 2 * x / M ^ 2) ≠ 0 := (sqrt_pos.mpr hx).ne'
  refine ((hsqrt.add hexp).sub_const 1).congr_deriv ?_
  rw [sheathIonDensity, sub_eq_add_neg]
  congr 1
  field_simp

/-- A first integral of Poisson's equation in the sheath. If the scaled potential drop `x`, as a
function of the distance `ξ`, satisfies `x'' = n_i - n_e`, then `(x')² / 2` minus the Sagdeev
function does not depend on `ξ`. -/
lemma sheath_first_integral {M : ℝ} (hM : 0 < M) {x x' : ℝ → ℝ}
    (hx : ∀ ξ, HasDerivAt x (x' ξ) ξ) (hdom : ∀ ξ, 0 < 1 + 2 * x ξ / M ^ 2)
    (hpoisson : ∀ ξ, HasDerivAt x' (sheathIonDensity M (x ξ) - exp (-x ξ)) ξ) (ξ ξ₀ : ℝ) :
    x' ξ ^ 2 / 2 - sagdeev M (x ξ) = x' ξ₀ ^ 2 / 2 - sagdeev M (x ξ₀) := by
  have hderiv (ξ : ℝ) : HasDerivAt (fun ξ => x' ξ ^ 2 / 2 - sagdeev M (x ξ)) 0 ξ := by
    refine ((((hpoisson ξ).fun_pow 2).div_const 2).sub
      ((hasDerivAt_sagdeev hM (hdom ξ)).comp ξ (hx ξ))).congr_deriv ?_
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun ξ => (hderiv ξ).differentiableAt)
    (fun ξ => (hderiv ξ).deriv) ξ ξ₀

/-!

## C. Sufficiency of the Bohm criterion

-/

/-- If the ions enter at least at the sound speed, there is a positive charge density at every
positive potential drop. -/
lemma exp_neg_lt_sheathIonDensity {M x : ℝ} (hM : 1 ≤ M) (hx : 0 < x) :
    exp (-x) < sheathIonDensity M x := by
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hpos : 0 < 1 + 2 * x / M ^ 2 := by positivity
  have hle : 1 + 2 * x / M ^ 2 ≤ 1 + 2 * x := by
    gcongr
    exact div_le_self (by positivity) hM2
  have hlt : √(1 + 2 * x / M ^ 2) < exp x := by
    rw [sqrt_lt' (exp_pos x), ← exp_natCast_mul]
    have h := add_one_lt_exp (x := 2 * x) (by positivity)
    push_cast
    linarith
  rw [sheathIonDensity, exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (sqrt_pos.mpr hpos) hlt

/-- The Sagdeev function is positive at every positive potential drop if the ions enter at least at
the sound speed. -/
lemma sagdeev_pos {M x : ℝ} (hM : 1 ≤ M) (hx : 0 < x) : 0 < sagdeev M x := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hdom (y : ℝ) (hy : 0 ≤ y) : 0 < 1 + 2 * y / M ^ 2 := by positivity
  have hmono : StrictMonoOn (sagdeev M) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y hy => ?_) fun y hy => ?_
    · exact (hasDerivAt_sagdeev hM0 (hdom y hy)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hy
      rw [(hasDerivAt_sagdeev hM0 (hdom y (le_of_lt hy))).deriv, sub_pos]
      exact exp_neg_lt_sheathIonDensity hM hy
  have h := hmono Set.self_mem_Ici hx.le hx
  rwa [sagdeev_zero] at h

/-!

## D. Necessity of the Bohm criterion

-/

/-- An upper bound for `√(1 + 2 y)` by its Taylor polynomial of third degree. -/
lemma sqrt_one_add_two_mul_le {y : ℝ} (hy : 0 ≤ y) :
    √(1 + 2 * y) ≤ 1 + y - y ^ 2 / 2 + y ^ 3 / 2 := by
  have hnonneg : 0 ≤ 1 + y - y ^ 2 / 2 + y ^ 3 / 2 := by
    nlinarith [mul_nonneg hy (sq_nonneg (y - 1 / 2))]
  refine sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
  have h : (1 + y - y ^ 2 / 2 + y ^ 3 / 2) ^ 2 - (1 + 2 * y) =
      y ^ 4 / 4 * ((y - 1) ^ 2 + 4) := by ring
  have hr : 0 ≤ y ^ 4 / 4 * ((y - 1) ^ 2 + 4) := by positivity
  linarith

/-- For small potential drops the Sagdeev function has the leading term `(1 - 1 / M²) x² / 2`. This
is the corresponding upper bound. -/
lemma sagdeev_le {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    sagdeev M x ≤ (1 - 1 / M ^ 2) * x ^ 2 / 2 + x ^ 3 / (2 * M ^ 4) := by
  have hy : 0 ≤ x / M ^ 2 := by positivity
  have hs := sqrt_one_add_two_mul_le hy
  rw [← mul_div_assoc] at hs
  have hexp : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    have hq : 1 + x + x ^ 2 / 2 ≤ exp x := quadratic_le_exp_of_nonneg hx
    have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
      have hfac : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
      nlinarith [mul_le_mul_of_nonneg_left hq hfac, pow_nonneg hx 4]
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    exact hprod
  have hmul : M ^ 2 * (√(1 + 2 * x / M ^ 2) - 1) ≤
      M ^ 2 * (x / M ^ 2 - (x / M ^ 2) ^ 2 / 2 + (x / M ^ 2) ^ 3 / 2) := by
    gcongr
    linarith
  have hid : M ^ 2 * (x / M ^ 2 - (x / M ^ 2) ^ 2 / 2 + (x / M ^ 2) ^ 3 / 2) =
      x - x ^ 2 / (2 * M ^ 2) + x ^ 3 / (2 * M ^ 4) := by
    field_simp
  have hid2 : (1 - 1 / M ^ 2) * x ^ 2 / 2 = x ^ 2 / 2 - x ^ 2 / (2 * M ^ 2) := by
    field_simp
  rw [sagdeev]
  linarith

/-- The Bohm criterion. If the Sagdeev function is nonnegative for all sufficiently small potential
drops, then the ions enter the sheath at least at the sound speed. -/
lemma bohm_necessary {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (h : ∀ x, 0 < x → x < ε → 0 ≤ sagdeev M x) : 1 ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  have hM2 : M ^ 2 < 1 := pow_lt_one₀ hM.le hlt two_ne_zero
  have hM2pos : 0 < M ^ 2 := by positivity
  set x := min (ε / 2) (M ^ 2 * (1 - M ^ 2) / 2) with hxdef
  have hgap : 0 < M ^ 2 * (1 - M ^ 2) := mul_pos hM2pos (sub_pos.mpr hM2)
  have hx : 0 < x := lt_min (half_pos hε) (half_pos hgap)
  have hxε : x < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hxM : x < M ^ 2 * (1 - M ^ 2) := (min_le_right _ _).trans_lt (half_lt_self hgap)
  have hupper := (h x hx hxε).trans (sagdeev_le hM hx.le)
  have hid : (1 - 1 / M ^ 2) * x ^ 2 / 2 + x ^ 3 / (2 * M ^ 4) =
      x ^ 2 / (2 * M ^ 4) * (x - M ^ 2 * (1 - M ^ 2)) := by
    field_simp
    ring
  rw [hid] at hupper
  have hneg : x ^ 2 / (2 * M ^ 4) * (x - M ^ 2 * (1 - M ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hxM)
  exact absurd hupper (not_le.mpr hneg)

end Plasma
