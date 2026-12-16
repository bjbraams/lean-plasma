/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Magnetohydrodynamics.ExternalKink
public import Plasma.Magnetohydrodynamics.NewcombEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The energy of the kink mode at large aspect ratio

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
      (r / R) ^ 2 * (2 * (R ^ 2 * P.μ₀ * P.p' r / B₀ ^ 2) / (1 + (r / R) ^ 2) +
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
    (hpC : ∀ᶠ R in atTop, ∀ r ∈ Set.Ioc 0 a, |R ^ 2 * (P R).μ₀ * (P R).p' r / B₀ ^ 2| ≤ C) :
    Tendsto (fun R => (R / B₀) ^ 2 *
      (radialEnergy ((P R).newcombF (-1 / R) 1) ((P R).newcombG (-1 / R) 1) ξ ξ' 0 a +
        (P R).newcombH (-1 / R) 1 a * ξ a ^ 2)) atTop
      (𝓝 (kinkPlasmaEnergy a x x' x'' ξ ξ' +
        a ^ 2 * (1 - x a) * kinkCurrent x x' a * ξ a ^ 2)) := by
  rw [kinkPlasmaEnergy_add_edge ha hx hx' hx'' hξ hξ']
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun r => (hx r).continuousAt
  have cξ : Continuous ξ := continuous_iff_continuousAt.mpr fun r => (hξ r).continuousAt
  obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (cx.continuousOn (s := Set.Icc 0 a))
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn (cξ.continuousOn (s := Set.Icc 0 a))
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hξ'.continuousOn (s := Set.Icc 0 a))
  simp only [Real.norm_eq_abs] at hX hY hZ
  have hIoc {r : ℝ} (hr : r ∈ Set.Ioc 0 a) : r ∈ Set.Icc 0 a := ⟨hr.1.le, hr.2⟩
  have hrR (r : ℝ) : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  have hN (r : ℝ) : Tendsto (fun R : ℝ => 1 + (r / R) ^ 2) atTop (𝓝 1) := by
    simpa using ((hrR r).pow 2).const_add 1
  -- A bound for `g`.
  set K := 2 * C + 3 * a * (X + C) ^ 2 with hK
  have hg {R r : ℝ} (hR : 1 ≤ R) (hr : r ∈ Set.Ioc 0 a) (h1 : |(P R).Bz r / B₀| ≤ C)
      (h2 : |R ^ 2 * (P R).μ₀ * (P R).p' r / B₀ ^ 2| ≤ C) :
      |(R / B₀) ^ 2 * (P R).newcombG (-1 / R) 1 r| ≤ (r / R) ^ 2 * K := by
    have hN1 : 1 ≤ 1 + (r / R) ^ 2 := by linarith [sq_nonneg (r / R)]
    have hN2 : 1 ≤ (1 + (r / R) ^ 2) ^ 2 := one_le_pow₀ hN1
    have hx1 := hX r (hIoc hr)
    have hdiv {s N : ℝ} (hN : 1 ≤ N) : |s / N| ≤ |s| := by
      rw [abs_div, abs_of_pos (by linarith : 0 < N)]
      exact div_le_self (abs_nonneg s) hN
    have e1 : |x r - (P R).Bz r / B₀| ≤ X + C := (abs_sub _ _).trans (add_le_add hx1 h1)
    have e2 : |(P R).Bz r / B₀ + x r| ≤ X + C := (abs_add_le _ _).trans (by linarith)
    have hXC : 0 ≤ X + C := (abs_nonneg _).trans e1
    have t1 : |2 * (R ^ 2 * (P R).μ₀ * (P R).p' r / B₀ ^ 2) / (1 + (r / R) ^ 2)| ≤ 2 * C := by
      refine (hdiv hN1).trans ?_
      rw [abs_mul, abs_two]
      linarith
    have t2 : |r * (x r - (P R).Bz r / B₀) ^ 2 / (1 + (r / R) ^ 2)| ≤ a * (X + C) ^ 2 := by
      refine (hdiv hN1).trans ?_
      rw [abs_mul, abs_pow, abs_of_pos hr.1]
      exact mul_le_mul hr.2 (pow_le_pow_left₀ (abs_nonneg _) e1 2) (by positivity) ha.le
    have t3 : |2 * r * ((P R).Bz r / B₀ + x r) * (x r - (P R).Bz r / B₀) /
        (1 + (r / R) ^ 2) ^ 2| ≤ 2 * a * (X + C) ^ 2 := by
      refine (hdiv hN2).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hr.1, sq, ← mul_assoc]
      have := hr.1.le
      have := hr.2
      gcongr
    rw [ScrewPinch.newcombG_kink hB (by linarith) hr.1.ne' (hθ R r hr), abs_mul,
      abs_of_nonneg (sq_nonneg (r / R))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
      t3).trans ?_)
    rw [hK]
    linarith
  have hlarge : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have huI : Set.uIoc 0 a = Set.Ioc 0 a := Set.uIoc_of_le ha.le
  have key : Tendsto (fun R => ∫ r in (0 : ℝ)..a, (R / B₀) ^ 2 *
      ((P R).newcombF (-1 / R) 1 r * ξ' r ^ 2 + (P R).newcombG (-1 / R) 1 r * ξ r ^ 2)) atTop
      (𝓝 (∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => a ^ 3 * (X + C) ^ 2 * Z ^ 2 + a ^ 2 * K * Y ^ 2) ?_ ?_ (by simp) ?_
    · filter_upwards [hlarge] with R hR
      rw [huI]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      have hsub : Set.Ioc 0 a ⊆ Set.Ioi 0 := fun r hr => hr.1
      have c1 := (P R).continuousOn_Bθ.mono hsub
      have c2 := (P R).continuousOn_Bz.mono hsub
      have c3 := (P R).continuousOn_p'.mono hsub
      have n1 : ∀ r ∈ Set.Ioc 0 a, r ≠ 0 := fun r hr => hr.1.ne'
      have n2 : ∀ r ∈ Set.Ioc 0 a, (-1 / R) ^ 2 * r ^ 2 + 1 ^ 2 ≠ 0 := fun r _ => by positivity
      have n3 : ∀ r ∈ Set.Ioc 0 a, ((-1 / R) ^ 2 * r ^ 2 + 1 ^ 2) ^ 2 ≠ 0 := fun r _ => by
        positivity
      unfold ScrewPinch.newcombF ScrewPinch.newcombG ScrewPinch.waveVectorDotField
      fun_prop (disch := assumption)
    · filter_upwards [hlarge, hzC, hpC] with R hR h1 h2
      refine ae_of_all _ fun r hr => ?_
      rw [huI] at hr
      have hR0 : R ≠ 0 := by linarith
      have hN1 : 1 ≤ 1 + (r / R) ^ 2 := by linarith [sq_nonneg (r / R)]
      have e1 : |x r - (P R).Bz r / B₀| ≤ X + C :=
        (abs_sub _ _).trans (add_le_add (hX r (hIoc hr)) (h1 r hr))
      have hf : |(R / B₀) ^ 2 * (P R).newcombF (-1 / R) 1 r| ≤ a ^ 3 * (X + C) ^ 2 := by
        rw [ScrewPinch.newcombF_kink hB hR0 hr.1.ne' (hθ R r hr), abs_div,
          abs_of_pos (by linarith : 0 < 1 + (r / R) ^ 2)]
        refine (div_le_self (abs_nonneg _) hN1).trans ?_
        rw [abs_mul, abs_pow, abs_pow, abs_of_pos hr.1]
        exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 3) (pow_le_pow_left₀ (abs_nonneg _) e1 2)
          (by positivity) (by positivity)
      have hC : 0 ≤ C := (abs_nonneg _).trans (h1 r hr)
      have hrRa : (r / R) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hr.1.le (by linarith)) ((div_le_self hr.1.le hR).trans hr.2) 2
      have hg1 := (hg hR hr (h1 r hr) (h2 r hr)).trans
        (mul_le_mul_of_nonneg_right hrRa (by positivity : 0 ≤ K))
      have s1 : |ξ' r ^ 2| ≤ Z ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ r (hIoc hr)) 2
      have s2 : |ξ r ^ 2| ≤ Y ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY r (hIoc hr)) 2
      rw [Real.norm_eq_abs, mul_add, ← mul_assoc, ← mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hf s1 (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul hg1 s2 (abs_nonneg _) (by positivity)
    · refine ae_of_all _ fun r hr => ?_
      rw [huI] at hr
      have l1 : Tendsto (fun R => r ^ 3 * (x r - (P R).Bz r / B₀) ^ 2 / (1 + (r / R) ^ 2)) atTop
          (𝓝 (r ^ 3 * (x r - 1) ^ 2 / 1)) :=
        ((((hz r hr).const_sub (x r)).pow 2).const_mul (r ^ 3)).div (hN r) one_ne_zero
      have l2 : Tendsto (fun R => (R / B₀) ^ 2 * (P R).newcombG (-1 / R) 1 r) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun R => (r / R) ^ 2 * K) ?_
          (by simpa using ((hrR r).pow 2).mul_const K)
        filter_upwards [hlarge, hzC, hpC] with R hR h1 h2
        exact hg hR hr (h1 r hr) (h2 r hr)
      have l3 := (l1.mul_const (ξ' r ^ 2)).add (l2.mul_const (ξ r ^ 2))
      have e : r ^ 3 * (x r - 1) ^ 2 / 1 * ξ' r ^ 2 + 0 * ξ r ^ 2 =
          r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2 := by ring
      rw [e] at l3
      refine l3.congr' ?_
      filter_upwards [hlarge] with R hR
      rw [← ScrewPinch.newcombF_kink hB (by linarith) hr.1.ne' (hθ R r hr)]
      ring
  have haI : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  have l4 : Tendsto (fun R => (R / B₀) ^ 2 * (P R).newcombH (-1 / R) 1 a) atTop
      (𝓝 (a ^ 2 * (1 ^ 2 - x a ^ 2) / 1)) := by
    refine ((((hz a haI).pow 2).sub_const (x a ^ 2)).const_mul (a ^ 2)).div (hN a) one_ne_zero
      |>.congr' ?_
    filter_upwards [hlarge] with R hR
    rw [ScrewPinch.newcombH_kink hB (by linarith) (hθ R a haI)]
    rfl
  have l5 := key.add (l4.mul_const (ξ a ^ 2))
  rw [one_pow, div_one] at l5
  refine l5.congr fun R => ?_
  rw [intervalIntegral.integral_const_mul, radialEnergy]
  ring

end Plasma
