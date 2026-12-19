/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
/-!

# A quantitative theorem on zeros near an approximate zero

A bound for the derivative gives a unique zero and its distance.

## i. Overview

Let `h` be differentiable on a closed ball with center `x` and let its derivative differ from the
nonzero number `a` by at most `q |a|`, where `q < 1`. If `|h x|` is at most `(1 - q) |a|` times the
radius, then `h` has exactly one zero in the ball. The distance from the zero to the first Newton
approximation `x - h x / a` is at most `q` times the distance from the zero to `x`.

The last estimate separates a small component of the displacement from a larger one. Let for example
`h = f + g`, where `f` has the zero `x` and `g` is much smaller. The displacement of the zero by `g`
is then `-g x / a` with a relative error `q`, however small `g x` is.

## ii. Key results

- `exists_unique_zero_of_norm_sub_sub_le` : existence, uniqueness and the two estimates for a
  Lipschitz continuous perturbation of a linear function.
- `exists_unique_zero_of_norm_deriv_sub_le` : The same for a differentiable function.

## iii. Table of contents

- A. Existence and uniqueness of a zero

## iv. References

* None.
-/

public section

open Metric Set

/-!

## A. Existence and uniqueness of a zero

-/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Let the difference of the function `h` and the linear function `a z` with `a ≠ 0` be Lipschitz
continuous on a closed ball with center `x` and radius `r`, with a constant `q |a|`, where `q < 1`.
If `h x` is small, then `h` has exactly one zero in the ball. The zero is close to `x - h x / a`. -/
lemma exists_unique_zero_of_norm_sub_sub_le {h : 𝕜 → 𝕜} {x a : 𝕜} {r q : ℝ} (hr : 0 ≤ r)
    (ha : a ≠ 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ z ∈ closedBall x r, ∀ w ∈ closedBall x r, ‖h z - h w - a * (z - w)‖ ≤ q * ‖a‖ * ‖z - w‖)
    (h0 : ‖h x‖ ≤ (1 - q) * ‖a‖ * r) :
    ∃ z ∈ closedBall x r, h z = 0 ∧ (∀ w ∈ closedBall x r, h w = 0 → w = z) ∧
      ‖z - x‖ ≤ ‖h x‖ / ((1 - q) * ‖a‖) ∧ ‖z - (x - h x / a)‖ ≤ q * ‖z - x‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hq : 0 < 1 - q := sub_pos.mpr hq1
  set T : 𝕜 → 𝕜 := fun z => z - h z / a with hT
  have hLip : ∀ z ∈ closedBall x r, ∀ w ∈ closedBall x r, ‖T z - T w‖ ≤ q * ‖z - w‖ :=
    fun z hz w hw => by
      have h1 : T z - T w = -((h z - h w - a * (z - w)) / a) := by
        simp only [hT]
        field_simp
        ring
      rw [h1, norm_neg, norm_div, div_le_iff₀ ha']
      linarith [hb z hz w hw]
  have hx : x ∈ closedBall x r := mem_closedBall_self hr
  have hTx : ‖T x - x‖ ≤ (1 - q) * r := by
    have h1 : T x - x = -(h x / a) := by simp [hT]
    rw [h1, norm_neg, norm_div, div_le_iff₀ ha']
    linarith
  have hmaps : MapsTo T (closedBall x r) (closedBall x r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖T z - x‖ ≤ ‖T z - T x‖ + ‖T x - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ q * ‖z - x‖ + (1 - q) * r :=
          add_le_add (hLip z (by rwa [mem_closedBall, dist_eq_norm]) x hx) hTx
      _ ≤ q * r + (1 - q) * r := by gcongr
      _ = r := by ring
  have : CompleteSpace (closedBall x r) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall x r) := ⟨⟨x, hx⟩⟩
  have hcon : ContractingWith ⟨q, hq0⟩ (hmaps.restrict T _ _) :=
    ⟨by exact_mod_cast hq1, LipschitzWith.of_dist_le_mul fun z w => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hLip z z.2 w w.2⟩
  set z := hcon.fixedPoint with hz
  have hfix : T z = z := congrArg Subtype.val hcon.fixedPoint_isFixedPt
  have hzero {w : 𝕜} : T w = w ↔ h w = 0 := by simp [hT, ha]
  have hzx : ‖(z : 𝕜) - (x - h x / a)‖ ≤ q * ‖(z : 𝕜) - x‖ := by
    have h1 : (z : 𝕜) - (x - h x / a) = T z - T x := by rw [hfix]
    rw [h1]
    exact hLip z z.2 x hx
  refine ⟨z, z.2, hzero.mp hfix, fun w hw hw0 => ?_, ?_, hzx⟩
  · have h1 : hmaps.restrict T _ _ ⟨w, hw⟩ = ⟨w, hw⟩ := Subtype.ext (hzero.mpr hw0)
    exact congrArg Subtype.val (hcon.fixedPoint_unique h1)
  · have h2 : ‖(z : 𝕜) - x‖ ≤ ‖(z : 𝕜) - (x - h x / a)‖ + ‖h x / a‖ := by
      have h3 : (z : 𝕜) - x = (z - (x - h x / a)) - h x / a := by ring
      rw [h3]
      exact norm_sub_le _ _
    rw [norm_div] at h2
    rw [le_div_iff₀ (mul_pos hq ha')]
    have h4 : (1 - q) * ‖(z : 𝕜) - x‖ ≤ ‖h x‖ / ‖a‖ := by linarith
    rw [le_div_iff₀ ha'] at h4
    linarith

/-- A differentiable function `h` on a closed ball with center `x` and radius `r` whose derivative
is approximately equal to the number `a ≠ 0` and whose value at `x` is small has exactly one zero in
the ball. The zero is close to `x - h x / a`. -/
lemma exists_unique_zero_of_norm_deriv_sub_le {h h' : 𝕜 → 𝕜} {x a : 𝕜} {r q : ℝ} (hr : 0 ≤ r)
    (ha : a ≠ 0) (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : ∀ z ∈ closedBall x r, HasDerivAt h (h' z) z)
    (hb : ∀ z ∈ closedBall x r, ‖h' z - a‖ ≤ q * ‖a‖) (h0 : ‖h x‖ ≤ (1 - q) * ‖a‖ * r) :
    ∃ z ∈ closedBall x r, h z = 0 ∧ (∀ w ∈ closedBall x r, h w = 0 → w = z) ∧
      ‖z - x‖ ≤ ‖h x‖ / ((1 - q) * ‖a‖) ∧ ‖z - (x - h x / a)‖ ≤ q * ‖z - x‖ := by
  refine exists_unique_zero_of_norm_sub_sub_le hr ha hq0 hq1 (fun z hz w hw => ?_) h0
  have h1 : ∀ y ∈ closedBall x r,
      HasDerivWithinAt (fun y => h y - a * y) (h' y - a) (closedBall x r) y := fun y hy => by
    have h2 := (hasDerivAt_id y).const_mul a
    rw [mul_one] at h2
    exact ((hd y hy).fun_sub h2).hasDerivWithinAt
  have h3 := (convex_closedBall x r).norm_image_sub_le_of_norm_hasDerivWithin_le h1 hb hw hz
  rwa [show h z - h w - a * (z - w) = h z - a * z - (h w - a * w) by ring]
