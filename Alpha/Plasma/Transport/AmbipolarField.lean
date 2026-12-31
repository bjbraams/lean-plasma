/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
import Alpha.Plasma.Fusion.ThermalStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# The ambipolar electric field

The radial electric field that equalizes the fluxes of electrons and ions.

## i. Overview

The densities `nₛ` of the species in a volume bounded by a magnetic surface change by the fluxes
`Γₛ` through the surface. With the enclosed volume `V(r)` and its derivative `V'` the balance is
`∂(V' nₛ)/∂t + ∂(V' Γₛ)/∂r = V' Sₛ`. If the sources conserve charge, the charge density changes only
by the radial current `∑ₛ qₛ Γₛ`. In a steady state with a regular axis the radial current is zero
on every surface.

In a stellarator the fluxes depend on the radial electric field `E`, and the condition
`∑ₛ qₛ Γₛ(E) = 0` determines `E`. Every solution is a root of the radial current. In an axisymmetric
system the radial current vanishes to leading order for every `E`. The transport is then
intrinsically ambipolar and the condition does not determine the field.

If the radial current changes its sign, it has a root. The field relaxes according to
`κ dE/dt = -∑ₛ qₛ Γₛ(E)`, where `κ > 0` is the polarizability of the plasma. A root with an
increasing radial current is stable and a root with a decreasing radial current is unstable.

## ii. Key results

- `Plasma.hasDerivAt_chargeDensity` : The balance of charge.
- `Plasma.radialCurrent_eq_zero` : The radial current is zero in a steady state.
- `Plasma.IsAmbipolarRoot`, `Plasma.IsIntrinsicallyAmbipolar` : The two notions.
- `Plasma.exists_isAmbipolarRoot` : Existence of a root.
- `Plasma.ambipolarRoot_stable`, `Plasma.ambipolarRoot_unstable` : The stability of a root.

## iii. Table of contents

- A. The balance of charge
- B. Roots of the radial current
- C. Stability of the roots

## iv. References

* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

variable {ι : Type*} [Fintype ι]

/-!

## A. The balance of charge

-/

/-- The radial current `∑ₛ qₛ Γₛ` for the charges `q` and the particle fluxes `Γ`. -/
def radialCurrent (q Γ : ι → ℝ) : ℝ := ∑ s, q s * Γ s

/-- The balance of charge on a magnetic surface. If the density of each species in the volume
element `V'` changes by the divergence of its flux and by sources that conserve charge, then the
charge density changes by the divergence of the radial current. -/
lemma hasDerivAt_chargeDensity {q : ι → ℝ} {n Γ S : ι → ℝ → ℝ → ℝ} {V' : ℝ → ℝ} {t r : ℝ}
    (hn : ∀ s, DifferentiableAt ℝ (fun t => n s t r) t)
    (hΓ : ∀ s, DifferentiableAt ℝ (fun r => V' r * Γ s t r) r)
    (h : ∀ s, V' r * deriv (fun t => n s t r) t + deriv (fun r => V' r * Γ s t r) r =
      V' r * S s t r)
    (hS : ∑ s, q s * S s t r = 0) :
    V' r * deriv (fun t => ∑ s, q s * n s t r) t +
      deriv (fun r => V' r * radialCurrent q fun s => Γ s t r) r = 0 := by
  have h1 : deriv (fun t => ∑ s, q s * n s t r) t = ∑ s, q s * deriv (fun t => n s t r) t :=
    (HasDerivAt.fun_sum fun s _ => (hn s).hasDerivAt.const_mul (q s)).deriv
  have h2 : deriv (fun r => V' r * radialCurrent q fun s => Γ s t r) r =
      ∑ s, q s * deriv (fun r => V' r * Γ s t r) r := by
    have h3 : (fun r => V' r * radialCurrent q fun s => Γ s t r) =
        fun r => ∑ s, q s * (V' r * Γ s t r) := by
      funext r
      rw [radialCurrent, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
    rw [h3]
    exact (HasDerivAt.fun_sum fun s _ => (hΓ s).hasDerivAt.const_mul (q s)).deriv
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc ∑ s, (V' r * (q s * deriv (fun t => n s t r) t) + q s * deriv (fun r => V' r * Γ s t r) r)
      = ∑ s, V' r * (q s * S s t r) :=
        Finset.sum_congr rfl fun s _ => by linear_combination q s * h s
    _ = 0 := by rw [← Finset.mul_sum, hS, mul_zero]

/-- In a steady state the radial current is zero on every surface with `V' ≠ 0`, because `V'` is
zero on the axis `r = 0`. -/
lemma radialCurrent_eq_zero {q : ι → ℝ} {Γ : ι → ℝ → ℝ} {V' : ℝ → ℝ}
    (hd : Differentiable ℝ fun r => V' r * radialCurrent q fun s => Γ s r)
    (h : ∀ r, deriv (fun r => V' r * radialCurrent q fun s => Γ s r) r = 0) (h0 : V' 0 = 0) {r : ℝ}
    (hr : V' r ≠ 0) : radialCurrent q (fun s => Γ s r) = 0 := by
  have h1 := is_const_of_deriv_eq_zero hd h r 0
  rw [h0, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hr

/-!

## B. Roots of the radial current

-/

/-- The radial electric field `E` is a root of the radial current. -/
def IsAmbipolarRoot (q : ι → ℝ) (Γ : ι → ℝ → ℝ) (E : ℝ) : Prop :=
  radialCurrent q (fun s => Γ s E) = 0

/-- The radial current is zero for every radial electric field. -/
def IsIntrinsicallyAmbipolar (q : ι → ℝ) (Γ : ι → ℝ → ℝ) : Prop := ∀ E, IsAmbipolarRoot q Γ E

/-- A radial current that changes its sign has a root. -/
lemma exists_isAmbipolarRoot {q : ι → ℝ} {Γ : ι → ℝ → ℝ} (hΓ : ∀ s, Continuous (Γ s)) {a b : ℝ}
    (hab : a ≤ b) (ha : radialCurrent q (fun s => Γ s a) ≤ 0)
    (hb : 0 ≤ radialCurrent q (fun s => Γ s b)) : ∃ E ∈ Set.Icc a b, IsAmbipolarRoot q Γ E := by
  have hc : Continuous fun E => radialCurrent q fun s => Γ s E :=
    continuous_finsetSum _ fun s _ => (hΓ s).const_mul (q s)
  exact intermediate_value_Icc hab hc.continuousOn ⟨ha, hb⟩

/-!

## C. Stability of the roots

-/

/-- The rate of change `-∑ₛ qₛ Γₛ(E) / κ` of the radial electric field in a plasma with the
polarizability `κ`. -/
noncomputable def ambipolarRate (κ : ℝ) (q : ι → ℝ) (Γ : ι → ℝ → ℝ) (E : ℝ) : ℝ :=
  -radialCurrent q (fun s => Γ s E) / κ

/-- A root with an increasing radial current is stable. A field close to the root approaches it
exponentially. -/
lemma ambipolarRoot_stable {κ : ℝ} {q : ι → ℝ} {Γ : ι → ℝ → ℝ} {E₀ j' c : ℝ}
    (h₀ : IsAmbipolarRoot q Γ E₀) (hj : HasDerivAt (fun E => radialCurrent q fun s => Γ s E) j' E₀)
    (hc : 0 < c) (hcj : c < j' / κ) :
    ∃ δ > 0, ∀ E : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt E (ambipolarRate κ q Γ (E t)) t) →
      |E 0 - E₀| < δ → ∀ t, 0 ≤ t → |E t - E₀| ≤ |E 0 - E₀| * Real.exp (-c * t) := by
  refine abs_sub_le_of_deriv_neg (G := ambipolarRate κ q Γ) (a := -j' / κ)
    (hj.fun_neg.div_const κ) ?_ hc ?_
  · rw [ambipolarRate, h₀, neg_zero, zero_div]
  · rwa [neg_div, neg_neg]

/-- A root with a decreasing radial current is unstable. A field that differs from the root leaves a
fixed neighbourhood. -/
lemma ambipolarRoot_unstable {κ : ℝ} {q : ι → ℝ} {Γ : ι → ℝ → ℝ} {E₀ j' : ℝ} (hκ : 0 < κ)
    (h₀ : IsAmbipolarRoot q Γ E₀) (hj : HasDerivAt (fun E => radialCurrent q fun s => Γ s E) j' E₀)
    (hj' : j' < 0) :
    ∃ δ > 0, ∀ E : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt E (ambipolarRate κ q Γ (E t)) t) →
      E 0 ≠ E₀ → ∃ t ≥ 0, δ ≤ |E t - E₀| := by
  set a := -j' / κ
  have ha : 0 < a := div_pos (neg_pos.mpr hj') hκ
  have hG : HasDerivAt (ambipolarRate κ q Γ) a E₀ := hj.fun_neg.div_const κ
  have hG0 : ambipolarRate κ q Γ E₀ = 0 := by rw [ambipolarRate, h₀, neg_zero, zero_div]
  have h1 := (hasDerivAt_iff_isLittleO.mp hG).def (half_pos ha)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨δ, hδ, fun E hE hne => ?_⟩
  by_contra! hstay
  -- The square of the distance grows at least like `exp (a t)`.
  set y : ℝ → ℝ := fun t => (E t - E₀) ^ 2 * Real.exp (-(a * t))
  have hy (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y ((2 * (E t - E₀) * ambipolarRate κ q Γ (E t) -
      a * (E t - E₀) ^ 2) * Real.exp (-(a * t))) t := by
    have h2 := (((hE t ht).sub_const E₀).fun_pow 2).fun_mul
      ((hasDerivAt_id t).const_mul a).fun_neg.exp
    refine h2.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have hmono : MonotoneOn y (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hy t ht).continuousAt.continuousWithinAt) (fun t ht =>
        (hy t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hy t (interior_subset ht)).deriv]
    rw [interior_Ici] at ht
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have h3 := hball (by rw [Real.dist_eq]; exact hstay t (Set.mem_Ioi.mp ht).le)
    rw [hG0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have h4 : |E t - E₀| * |ambipolarRate κ q Γ (E t) - (E t - E₀) * a| ≤
        |E t - E₀| * (a / 2 * |E t - E₀|) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    rw [← abs_mul, mul_left_comm, ← sq, sq_abs] at h4
    nlinarith [(abs_le.mp h4).1]
  have hy0 : 0 < (E 0 - E₀) ^ 2 := by
    have := sub_ne_zero.mpr hne
    positivity
  have hlow (t : ℝ) (ht : 0 ≤ t) : (E 0 - E₀) ^ 2 * Real.exp (a * t) < δ ^ 2 := by
    have h5 := hmono Set.self_mem_Ici ht ht
    have h6 : (E 0 - E₀) ^ 2 ≤ (E t - E₀) ^ 2 * Real.exp (-(a * t)) := by simpa [y] using h5
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (a * t)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h7
    exact h7.trans_lt (sq_lt_sq' (by linarith [(abs_lt.mp (hstay t ht)).1])
      (abs_lt.mp (hstay t ht)).2)
  set t := δ ^ 2 / (E 0 - E₀) ^ 2 / a
  have ht : 0 ≤ t := by positivity
  have h8 := hlow t ht
  have h9 : δ ^ 2 / (E 0 - E₀) ^ 2 + 1 ≤ Real.exp (a * t) := by
    rw [show a * t = δ ^ 2 / (E 0 - E₀) ^ 2 from mul_div_cancel₀ _ ha.ne']
    exact Real.add_one_le_exp _
  have h10 := mul_le_mul_of_nonneg_left h9 hy0.le
  rw [mul_add, mul_div_cancel₀ _ hy0.ne'] at h10
  linarith

end Plasma
