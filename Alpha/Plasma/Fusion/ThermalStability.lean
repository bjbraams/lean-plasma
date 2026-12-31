/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!

# The thermal stability of a burning plasma

The condition for a steady burning plasma to return to its temperature.

## i. Overview

The temperature of a uniform plasma at fixed density changes in time by `dT/dt = G(T)`, where `G`
is the net heating power divided by the heat capacity. An equilibrium is a zero of `G`. It is
stable if the derivative of `G` is negative there: the temperature returns to its equilibrium value
at an exponential rate after a small change.

For an ignited plasma in which the fusion power balances the transport losses, with reactivity
`S T` and confinement time `τ T`, the condition for stability is that the sum of the logarithmic
derivatives of `S` and `τ` with respect to the temperature is less than one. At low temperature
the reactivity increases rapidly with the temperature and an ignited plasma is unstable, unless
the confinement time decreases sufficiently with the temperature.

## ii. Key results

- `Plasma.abs_sub_le_of_deriv_neg` : Exponential return to a stable equilibrium.
- `Plasma.netHeatingRate` : The net heating of an ignited plasma.
- `Plasma.deriv_netHeatingRate_neg_iff` : The condition for thermal stability.

## iii. Table of contents

- A. A scalar evolution equation
- B. An ignited plasma

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, on thermal stability. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

open Filter Set Topology

/-!

## A. A scalar evolution equation

-/

/-- Near a zero `T₀` of `G` with negative derivative `a` the function `G` has the sign opposite to
that of `y - T₀`, with the bound `(y - T₀) G(y) ≤ -c (y - T₀)²` for every `c < -a`. -/
private lemma exists_sub_mul_le_of_deriv_neg {G : ℝ → ℝ} {T₀ a c : ℝ} (hG : HasDerivAt G a T₀)
    (h₀ : G T₀ = 0) (hca : c < -a) :
    ∃ δ > 0, ∀ y, |y - T₀| < δ → (y - T₀) * G y ≤ -c * (y - T₀) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hG.isLittleO.def (sub_pos.mpr hca))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h2 := h (by rwa [Real.dist_eq])
  simp only [h₀, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h2
  have h3 : (y - T₀) * (G y - (y - T₀) * a) ≤ |y - T₀| * |G y - (y - T₀) * a| := by
    rw [← abs_mul]
    exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (y - T₀)), sq_abs (y - T₀)]

/-- Near a zero of `G` with negative derivative `a` a solution of `dT/dt = G(T)` returns to the
equilibrium at least at any rate `c < -a`. -/
lemma abs_sub_le_of_deriv_neg {G : ℝ → ℝ} {T₀ a c : ℝ} (hG : HasDerivAt G a T₀) (h₀ : G T₀ = 0)
    (hc : 0 < c) (hca : c < -a) :
    ∃ δ > 0, ∀ T : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt T (G (T t)) t) → |T 0 - T₀| < δ →
      ∀ t, 0 ≤ t → |T t - T₀| ≤ |T 0 - T₀| * Real.exp (-c * t) := by
  -- The sign of the right-hand side near the equilibrium.
  obtain ⟨δ, hδ, hsign⟩ := exists_sub_mul_le_of_deriv_neg hG h₀ hca
  refine ⟨δ, hδ, fun T hT h0 t ht => ?_⟩
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun t => (T t - T₀) ^ 2) (2 * ((T t - T₀) * G (T t))) t := by
    refine (((hT t ht).sub_const T₀).fun_pow 2).congr_deriv ?_
    ring
  -- The solution does not leave the neighbourhood.
  have hstay (t : ℝ) (ht : 0 ≤ t) : |T t - T₀| < δ := by
    obtain ⟨r, hr0, hrδ⟩ := exists_between h0
    have hr : 0 < r := (abs_nonneg _).trans_lt hr0
    have h1 : (T t - T₀) ^ 2 ≤ r ^ 2 := by
      refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (B := fun _ => r ^ 2)
        (B' := fun _ => 0) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd t ht.1).hasDerivWithinAt) ?_ (fun t => hasDerivAt_const t _)
        (fun s _ hs => ?_) ⟨ht, le_rfl⟩
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hr0.le 2
      · have h2 : |T s - T₀| = r := by rw [← abs_of_pos hr, ← sq_eq_sq_iff_abs_eq_abs]; exact hs
        have h3 := hsign (T s) (h2 ▸ hrδ)
        rw [hs] at h3
        nlinarith [pow_pos hr 2]
    exact (abs_le_of_sq_le_sq h1 hr.le).trans_lt hrδ
  have hanti : AntitoneOn (fun t => (T t - T₀) ^ 2 * Real.exp (2 * c * t)) (Ici 0) := by
    have hd2 (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => (T t - T₀) ^ 2 * Real.exp (2 * c * t))
        (2 * ((T t - T₀) * G (T t) + c * (T t - T₀) ^ 2) * Real.exp (2 * c * t)) t := by
      have h2 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c)
      refine ((hd t ht).fun_mul h2.exp).congr_deriv ?_
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) (fun t ht =>
        (hd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd2 t (interior_subset ht)).deriv]
    have h3 := hsign (T t) (hstay t (interior_subset ht))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have h4 := hanti self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h4
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, ← Real.exp_natCast_mul]
  have h5 : Real.exp (2 * c * t) * Real.exp ((2 : ℕ) * (-c * t)) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  calc (T t - T₀) ^ 2 = (T t - T₀) ^ 2 * Real.exp (2 * c * t) *
        Real.exp ((2 : ℕ) * (-c * t)) := by rw [mul_assoc, h5, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-!

## B. An ignited plasma

-/

/-- The rate of change `(n S(T) E / 4 - 3 T / τ(T)) / 3` of the temperature of an ignited
equimolar plasma of density `n`, where `S` is the reactivity, `E` the energy deposited per reaction
and `τ` the confinement time. The temperature is in units of energy. The thermal energy density is
`3 n T`. Radiation is neglected. -/
noncomputable def netHeatingRate (n E : ℝ) (S τ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (n * S T * E / 4 - 3 * T / τ T) / 3

/-- At an ignited equilibrium the net heating decreases with the temperature if and only if the sum
of the logarithmic derivatives of the reactivity and the confinement time is less than one. -/
lemma deriv_netHeatingRate_neg_iff {n E T S' τ' : ℝ} {S τ : ℝ → ℝ} (hS : 0 < S T)
    (hτ : 0 < τ T) (hS' : HasDerivAt S S' T) (hτ' : HasDerivAt τ τ' T)
    (heq : netHeatingRate n E S τ T = 0) :
    deriv (netHeatingRate n E S τ) T < 0 ↔ T * S' / S T + T * τ' / τ T < 1 := by
  have hd : HasDerivAt (netHeatingRate n E S τ)
      ((n * S' * E / 4 - (3 * τ T - 3 * T * τ') / τ T ^ 2) / 3) T := by
    have h1 : HasDerivAt (fun T : ℝ => 3 * T) 3 T := by
      simpa using (hasDerivAt_id T).const_mul 3
    refine ((((hS'.const_mul n).mul_const E).div_const 4).fun_sub
      (h1.fun_div hτ' hτ.ne')).div_const 3 |>.congr_deriv ?_
    ring
  have hbal : n * E / 4 = 3 * T / (τ T * S T) := by
    rw [netHeatingRate, div_eq_zero_iff, or_iff_left three_ne_zero, sub_eq_zero] at heq
    field_simp at heq ⊢
    linarith
  have hval : (n * S' * E / 4 - (3 * τ T - 3 * T * τ') / τ T ^ 2) / 3 =
      (T * S' / S T + T * τ' / τ T - 1) / τ T := by
    have h1 : n * S' * E / 4 = S' * (n * E / 4) := by ring
    rw [h1, hbal]
    field_simp
    ring
  rw [hd.deriv, hval, div_neg_iff]
  constructor
  · rintro (h | h)
    · exact absurd hτ h.2.not_gt
    · linarith [h.1]
  · exact fun h => Or.inr ⟨by linarith, hτ⟩

end Plasma
