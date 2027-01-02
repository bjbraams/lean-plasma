/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Magnetohydrodynamics.ExternalKink
public import Alpha.Plasma.Magnetohydrodynamics.NewcombEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The energy of the kink mode at large aspect ratio

The expansion of the energy of a screw pinch in the inverse aspect ratio.

## i. Overview

A long cylindrical column represents a torus of the major radius `R`. It has the period `2 π R`
along the axis and a strong axial field close to `B₀`. The azimuthal field is `B_θ = B₀ r x(r) / R`,
where `x = 1 / q` is the inverse of the safety factor. The mode with `m = n = 1` has the azimuthal
mode number `1` and the axial wave number `-1 / R`.

By the theorem on Newcomb's energy the least potential energy of the plasma for the radial
displacement `ξ(r)` is, up to a constant factor,

`∫₀ᵃ (f ξ'² + g ξ²) dr + h(a) ξ(a)²`.

In the tokamak ordering `a / R` is small, `B_z / B₀` tends to `1` and the pressure gradient is of
the order `B₀² / (μ₀ R²)`. Then `(R / B₀)² f` tends to `r³ (1 - x)²`, `(R / B₀)² g` tends to zero
and `(R / B₀)² h(a)` tends to `a² (1 - x(a)²)`. The limit of the energy is the energy of the plasma
in reduced magnetohydrodynamics together with the edge term from the drop of the current density to
zero. These are the first two parts of the energy from which the stability criterion
`a² / b² < q(a) < 1` of the external kink mode follows. The third part is the energy of the vacuum
field.

The pressure and the current density at the edge are such that there is no surface current. In this
case the potential energy of a plasma that is surrounded by a vacuum has no further surface term.

## ii. Key results

- `Plasma.ScrewPinch.newcombF_kink`, `Plasma.ScrewPinch.newcombG_kink`,
  `Plasma.ScrewPinch.newcombH_kink` : The coefficients in units of `(B₀ / R)²`.
- `Plasma.kinkPlasmaEnergy_add_edge` : The energy of reduced magnetohydrodynamics as a square and an
  edge term.
- `Plasma.tendsto_newcombEnergy_kink` : The limit of large aspect ratio.

## iii. Table of contents

- A. The coefficients for the kink mode
- B. The energy of reduced magnetohydrodynamics
- C. The limit of large aspect ratio

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* W. A. Newcomb, Hydromagnetic stability of a diffuse linear pinch. [ref: newcomb_1960]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Filter Topology

/-!

## A. The coefficients for the kink mode

-/

namespace ScrewPinch

variable {P : ScrewPinch} {B₀ R r y : ℝ}

/-- The coefficient `f` for `m = 1` and `k = -1 / R` in units of `(B₀ / R)²`, where `y` is the
inverse safety factor at the radius `r`. -/
lemma newcombF_kink (hB : B₀ ≠ 0) (hR : R ≠ 0) (hr : r ≠ 0) (hθ : P.Bθ r = B₀ * r * y / R) :
    (R / B₀) ^ 2 * P.newcombF (-1 / R) 1 r =
      r ^ 3 * (y - P.Bz r / B₀) ^ 2 / (1 + (r / R) ^ 2) := by
  have h : (-1 / R) ^ 2 * r ^ 2 + 1 ^ 2 = 1 + (r / R) ^ 2 := by ring
  have h1 : 1 + (r / R) ^ 2 ≠ 0 := by positivity
  rw [newcombF, waveVectorDotField, hθ, h]
  generalize 1 + (r / R) ^ 2 = N at *
  field_simp
  ring

/-- The coefficient `g` for `m = 1` and `k = -1 / R` in units of `(B₀ / R)²`. It contains the factor
`(r / R)²`. -/
lemma newcombG_kink (hB : B₀ ≠ 0) (hR : R ≠ 0) (hr : r ≠ 0) (hθ : P.Bθ r = B₀ * r * y / R) :
    (R / B₀) ^ 2 * P.newcombG (-1 / R) 1 r =
      (r / R) ^ 2 * (2 * (R ^ 2 * P.𝓕.μ₀ * P.p' r / B₀ ^ 2) / (1 + (r / R) ^ 2) +
        r * (y - P.Bz r / B₀) ^ 2 / (1 + (r / R) ^ 2) -
        2 * r * (P.Bz r / B₀ + y) * (y - P.Bz r / B₀) / (1 + (r / R) ^ 2) ^ 2) := by
  have h : (-1 / R) ^ 2 * r ^ 2 + 1 ^ 2 = 1 + (r / R) ^ 2 := by ring
  have h1 : 1 + (r / R) ^ 2 ≠ 0 := by positivity
  rw [newcombG, waveVectorDotField, hθ, h, add_sub_cancel_left]
  generalize 1 + (r / R) ^ 2 = N at *
  field_simp
  ring

/-- The coefficient `h` for `m = 1` and `k = -1 / R` in units of `(B₀ / R)²`. -/
lemma newcombH_kink (hB : B₀ ≠ 0) (hR : R ≠ 0) (hθ : P.Bθ r = B₀ * r * y / R) :
    (R / B₀) ^ 2 * P.newcombH (-1 / R) 1 r =
      r ^ 2 * ((P.Bz r / B₀) ^ 2 - y ^ 2) / (1 + (r / R) ^ 2) := by
  have h : (-1 / R) ^ 2 * r ^ 2 + 1 ^ 2 = 1 + (r / R) ^ 2 := by ring
  have h1 : 1 + (r / R) ^ 2 ≠ 0 := by positivity
  rw [newcombH, hθ, h]
  generalize 1 + (r / R) ^ 2 = N at *
  field_simp

/-- The bound `a³ (X + C)²` of the coefficient `f` for `m = 1` and `k = -1 / R` in units of
`(B₀ / R)²`. Here `X` is a bound of the inverse safety factor, and `C` is a bound of the axial field
in units of `B₀`. -/
private lemma abs_newcombF_kink_le {a X C : ℝ} (hB : B₀ ≠ 0) (hR : R ≠ 0) (hr : r ∈ Set.Ioc 0 a)
    (hθ : P.Bθ r = B₀ * r * y / R) (hy : |y| ≤ X) (hz : |P.Bz r / B₀| ≤ C) :
    |(R / B₀) ^ 2 * P.newcombF (-1 / R) 1 r| ≤ a ^ 3 * (X + C) ^ 2 := by
  have hN : 1 ≤ 1 + (r / R) ^ 2 := by linarith [sq_nonneg (r / R)]
  have ha : 0 ≤ a := hr.1.le.trans hr.2
  have h1 : |y - P.Bz r / B₀| ≤ X + C := (abs_sub _ _).trans (add_le_add hy hz)
  rw [newcombF_kink hB hR hr.1.ne' hθ, abs_div, abs_of_pos (by linarith : 0 < 1 + (r / R) ^ 2)]
  refine (div_le_self (abs_nonneg _) hN).trans ?_
  rw [abs_mul, abs_pow, abs_pow, abs_of_pos hr.1]
  exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 3) (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    (by positivity) (by positivity)

/-- The bound `(r / R)² (2 C + 3 a (X + C)²)` of the coefficient `g` for `m = 1` and `k = -1 / R` in
units of `(B₀ / R)²`. Here `X` is a bound of the inverse safety factor, and `C` is a bound of the
axial field in units of `B₀` and of `R² μ₀ p' / B₀²`. -/
private lemma abs_newcombG_kink_le {a X C : ℝ} (hB : B₀ ≠ 0) (hR : R ≠ 0) (hr : r ∈ Set.Ioc 0 a)
    (hθ : P.Bθ r = B₀ * r * y / R) (hy : |y| ≤ X) (hz : |P.Bz r / B₀| ≤ C)
    (hp : |R ^ 2 * P.𝓕.μ₀ * P.p' r / B₀ ^ 2| ≤ C) :
    |(R / B₀) ^ 2 * P.newcombG (-1 / R) 1 r| ≤
      (r / R) ^ 2 * (2 * C + 3 * a * (X + C) ^ 2) := by
  have hN1 : 1 ≤ 1 + (r / R) ^ 2 := by linarith [sq_nonneg (r / R)]
  have hN2 : 1 ≤ (1 + (r / R) ^ 2) ^ 2 := one_le_pow₀ hN1
  have hr0 : 0 ≤ r := hr.1.le
  have hra : r ≤ a := hr.2
  have ha : 0 ≤ a := hr0.trans hra
  have hdiv {s N : ℝ} (hN : 1 ≤ N) : |s / N| ≤ |s| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < N)]
    exact div_le_self (abs_nonneg s) hN
  have e1 : |y - P.Bz r / B₀| ≤ X + C := (abs_sub _ _).trans (add_le_add hy hz)
  have e2 : |P.Bz r / B₀ + y| ≤ X + C := (abs_add_le _ _).trans (by linarith)
  have hXC : 0 ≤ X + C := (abs_nonneg _).trans e1
  -- The three terms of `g`.
  have t1 : |2 * (R ^ 2 * P.𝓕.μ₀ * P.p' r / B₀ ^ 2) / (1 + (r / R) ^ 2)| ≤ 2 * C := by
    refine (hdiv hN1).trans ?_
    rw [abs_mul, abs_two]
    linarith
  have t2 : |r * (y - P.Bz r / B₀) ^ 2 / (1 + (r / R) ^ 2)| ≤ a * (X + C) ^ 2 := by
    refine (hdiv hN1).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hr.1]
    gcongr
  have t3 : |2 * r * (P.Bz r / B₀ + y) * (y - P.Bz r / B₀) / (1 + (r / R) ^ 2) ^ 2| ≤
      2 * a * (X + C) ^ 2 := by
    refine (hdiv hN2).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hr.1, sq, ← mul_assoc]
    gcongr
  rw [newcombG_kink hB hR hr.1.ne' hθ, abs_mul, abs_of_nonneg (sq_nonneg (r / R))]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  linarith

end ScrewPinch

/-!

## B. The energy of reduced magnetohydrodynamics

-/

variable {a : ℝ} {x x' x'' ξ ξ' : ℝ → ℝ}

/-- The energy of the plasma in reduced magnetohydrodynamics and the edge term are together a
nonnegative integral and the term `a² (1 - x(a)²) ξ(a)²`. -/
lemma kinkPlasmaEnergy_add_edge (ha : 0 < a) (hx : ∀ r, HasDerivAt x (x' r) r)
    (hx' : ∀ r, HasDerivAt x' (x'' r) r) (hx'' : Continuous x'')
    (hξ : ∀ r, HasDerivAt ξ (ξ' r) r) (hξ' : Continuous ξ') :
    kinkPlasmaEnergy a x x' x'' ξ ξ' + a ^ 2 * (1 - x a) * kinkCurrent x x' a * ξ a ^ 2 =
      (∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2) +
        a ^ 2 * (1 - x a ^ 2) * ξ a ^ 2 := by
  have hne : a ^ 2 ≠ (2 * a) ^ 2 := by nlinarith
  have h := kinkEnergy_eq hne hx hx' hx'' hξ hξ'
  have h1 : (2 * a) ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [kinkEnergy, ← eq_sub_iff_add_eq] at h
  rw [h, wallFactor, add_sub_assoc]
  congr 1
  field_simp
  ring

/-!

## C. The limit of large aspect ratio

-/

/-- The denominator `1 + (r / R)²` in the coefficients tends to one for `R → ∞`. -/
private lemma tendsto_one_add_div_sq (r : ℝ) :
    Tendsto (fun R : ℝ => 1 + (r / R) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa using (h.pow 2).const_add 1

/-- The coefficient `f` in units of `(B₀ / R)²` tends to `r³ (1 - x)²` for `R → ∞`. -/
private lemma tendsto_newcombF_kink {P : ℝ → ScrewPinch} {B₀ r y : ℝ} (hB : B₀ ≠ 0) (hr : r ≠ 0)
    (hθ : ∀ R, (P R).Bθ r = B₀ * r * y / R)
    (hz : Tendsto (fun R => (P R).Bz r / B₀) atTop (𝓝 1)) :
    Tendsto (fun R => (R / B₀) ^ 2 * (P R).newcombF (-1 / R) 1 r) atTop
      (𝓝 (r ^ 3 * (1 - y) ^ 2)) := by
  have h := (((hz.const_sub y).pow 2).const_mul (r ^ 3)).div (tendsto_one_add_div_sq r)
    one_ne_zero
  rw [div_one, ← neg_sub 1 y, neg_sq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with R hR
  exact (ScrewPinch.newcombF_kink hB hR hr (hθ R)).symm

/-- The coefficient `g` in units of `(B₀ / R)²` tends to zero for `R → ∞`. -/
private lemma tendsto_newcombG_kink {P : ℝ → ScrewPinch} {B₀ C r y : ℝ} (hB : B₀ ≠ 0)
    (hr : 0 < r) (hθ : ∀ R, (P R).Bθ r = B₀ * r * y / R)
    (hzC : ∀ᶠ R in atTop, |(P R).Bz r / B₀| ≤ C)
    (hpC : ∀ᶠ R in atTop, |R ^ 2 * (P R).𝓕.μ₀ * (P R).p' r / B₀ ^ 2| ≤ C) :
    Tendsto (fun R => (R / B₀) ^ 2 * (P R).newcombG (-1 / R) 1 r) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' (a := fun R => (r / R) ^ 2 * (2 * C + 3 * r * (|y| + C) ^ 2)) ?_
    (by simpa using (h.pow 2).mul_const (2 * C + 3 * r * (|y| + C) ^ 2))
  filter_upwards [eventually_ne_atTop 0, hzC, hpC] with R hR h1 h2
  exact ScrewPinch.abs_newcombG_kink_le hB hR ⟨hr, le_rfl⟩ (hθ R) le_rfl h1 h2

/-- The coefficient `h` in units of `(B₀ / R)²` tends to `r² (1 - x²)` for `R → ∞`. -/
private lemma tendsto_newcombH_kink {P : ℝ → ScrewPinch} {B₀ r y : ℝ} (hB : B₀ ≠ 0)
    (hθ : ∀ R, (P R).Bθ r = B₀ * r * y / R)
    (hz : Tendsto (fun R => (P R).Bz r / B₀) atTop (𝓝 1)) :
    Tendsto (fun R => (R / B₀) ^ 2 * (P R).newcombH (-1 / R) 1 r) atTop
      (𝓝 (r ^ 2 * (1 - y ^ 2))) := by
  have h := (((hz.pow 2).sub_const (y ^ 2)).const_mul (r ^ 2)).div (tendsto_one_add_div_sq r)
    one_ne_zero
  rw [div_one, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with R hR
  exact (ScrewPinch.newcombH_kink hB hR (hθ R)).symm

/-- The integral with the coefficients `f` and `g` in units of `(B₀ / R)²` tends for `R → ∞` to the
integral of `r³ (1 - x)² ξ'²`. -/
private lemma tendsto_integral_newcomb_kink {P : ℝ → ScrewPinch} {B₀ C : ℝ} (ha : 0 < a)
    (hB : B₀ ≠ 0) (cx : Continuous x) (cξ : Continuous ξ) (hξ' : Continuous ξ')
    (hθ : ∀ R, ∀ r ∈ Set.Ioc 0 a, (P R).Bθ r = B₀ * r * x r / R)
    (hz : ∀ r ∈ Set.Ioc 0 a, Tendsto (fun R => (P R).Bz r / B₀) atTop (𝓝 1))
    (hzC : ∀ᶠ R in atTop, ∀ r ∈ Set.Ioc 0 a, |(P R).Bz r / B₀| ≤ C)
    (hpC : ∀ᶠ R in atTop, ∀ r ∈ Set.Ioc 0 a, |R ^ 2 * (P R).𝓕.μ₀ * (P R).p' r / B₀ ^ 2| ≤ C) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..a, ((R / B₀) ^ 2 * (P R).newcombF (-1 / R) 1 r * ξ' r ^ 2 +
        (R / B₀) ^ 2 * (P R).newcombG (-1 / R) 1 r * ξ r ^ 2)) atTop
      (𝓝 (∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2)) := by
  obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (cx.continuousOn (s := Set.Icc 0 a))
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn (cξ.continuousOn (s := Set.Icc 0 a))
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hξ'.continuousOn (s := Set.Icc 0 a))
  have hsq {s M : ℝ} (hs : ‖s‖ ≤ M) : |s ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have huI : Set.uIoc 0 a = Set.Ioc 0 a := Set.uIoc_of_le ha.le
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ =>
    a ^ 3 * (X + C) ^ 2 * Z ^ 2 + a ^ 2 * (2 * C + 3 * a * (X + C) ^ 2) * Y ^ 2) ?_ ?_ (by simp) ?_
  · filter_upwards [eventually_ne_atTop 0] with R hR
    rw [huI]
    have hk : -1 / R ≠ 0 := div_ne_zero (by norm_num) hR
    have hsub : Set.Ioc 0 a ⊆ Set.Ioi 0 := fun r hr => hr.1
    have c1 := ((P R).continuousOn_newcombF (m := 1) hk).mono hsub
    have c2 := ((P R).continuousOn_newcombG (m := 1) hk).mono hsub
    exact ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop 1, hzC, hpC] with R hR h1 h2
    refine ae_of_all _ fun r hr => ?_
    rw [huI] at hr
    have hR0 : R ≠ 0 := by linarith
    have hrI : r ∈ Set.Icc 0 a := ⟨hr.1.le, hr.2⟩
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 r hr)
    have hrRa : (r / R) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hr.1.le (by linarith)) ((div_le_self hr.1.le hR).trans hr.2) 2
    have hf := ScrewPinch.abs_newcombF_kink_le hB hR0 hr (hθ R r hr) (hX r hrI) (h1 r hr)
    have hg := (ScrewPinch.abs_newcombG_kink_le hB hR0 hr (hθ R r hr) (hX r hrI) (h1 r hr)
      (h2 r hr)).trans (mul_le_mul_of_nonneg_right hrRa (by positivity))
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hf (hsq (hZ r hrI)) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hg (hsq (hY r hrI)) (abs_nonneg _) (by positivity)
  · refine ae_of_all _ fun r hr => ?_
    rw [huI] at hr
    simpa using ((tendsto_newcombF_kink hB hr.1.ne' (fun R => hθ R r hr) (hz r hr)).mul_const
      (ξ' r ^ 2)).add ((tendsto_newcombG_kink hB hr.1 (fun R => hθ R r hr)
        (hzC.mono fun R h => h r hr) (hpC.mono fun R h => h r hr)).mul_const (ξ r ^ 2))

/-- The least potential energy of the plasma for a displacement `ξ` with `m = n = 1`, in units of
`(B₀ / R)²`, tends for `R → ∞` to the energy of reduced magnetohydrodynamics with its edge term. The
screw pinches `P R` have the same inverse safety factor `x`, their axial field tends to `B₀` and
`R² μ₀ p' / B₀²` is bounded. -/
lemma tendsto_newcombEnergy_kink {P : ℝ → ScrewPinch} {B₀ C : ℝ} (ha : 0 < a) (hB : B₀ ≠ 0)
    (hx : ∀ r, HasDerivAt x (x' r) r) (hx' : ∀ r, HasDerivAt x' (x'' r) r) (hx'' : Continuous x'')
    (hξ : ∀ r, HasDerivAt ξ (ξ' r) r) (hξ' : Continuous ξ')
    (hθ : ∀ R, ∀ r ∈ Set.Ioc 0 a, (P R).Bθ r = B₀ * r * x r / R)
    (hz : ∀ r ∈ Set.Ioc 0 a, Tendsto (fun R => (P R).Bz r / B₀) atTop (𝓝 1))
    (hzC : ∀ᶠ R in atTop, ∀ r ∈ Set.Ioc 0 a, |(P R).Bz r / B₀| ≤ C)
    (hpC : ∀ᶠ R in atTop, ∀ r ∈ Set.Ioc 0 a, |R ^ 2 * (P R).𝓕.μ₀ * (P R).p' r / B₀ ^ 2| ≤ C) :
    Tendsto (fun R => (R / B₀) ^ 2 *
      (radialEnergy ((P R).newcombF (-1 / R) 1) ((P R).newcombG (-1 / R) 1) ξ ξ' 0 a +
        (P R).newcombH (-1 / R) 1 a * ξ a ^ 2)) atTop
      (𝓝 (kinkPlasmaEnergy a x x' x'' ξ ξ' +
        a ^ 2 * (1 - x a) * kinkCurrent x x' a * ξ a ^ 2)) := by
  rw [kinkPlasmaEnergy_add_edge ha hx hx' hx'' hξ hξ']
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun r => (hx r).continuousAt
  have cξ : Continuous ξ := continuous_iff_continuousAt.mpr fun r => (hξ r).continuousAt
  have haI : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  refine ((tendsto_integral_newcomb_kink ha hB cx cξ hξ' hθ hz hzC hpC).add
    ((tendsto_newcombH_kink hB (fun R => hθ R a haI) (hz a haI)).mul_const (ξ a ^ 2))).congr
      fun R => ?_
  simp only [mul_assoc, ← mul_add]
  rw [intervalIntegral.integral_const_mul, ← mul_add, radialEnergy]

end Plasma
