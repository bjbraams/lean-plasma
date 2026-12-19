/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!

# Maps whose increments are parallel to the increments of the argument

A map with increments parallel to those of the argument is affine.

## i. Overview

Let `g` be a map of a vector space of dimension at least two into itself, such that `g v - g w` is
a multiple of `v - w` for all `v` and `w`. The multiple may depend on `v` and `w`. Then `g` is a
dilation followed by a translation, `g v = a + c • v`. No continuity is required.

## ii. Key results

- `exists_eq_add_smul_of_parallel_increments` : The map has the form `v ↦ a + c • v`.
- `parallel_increments_iff` : The equivalence.

## iii. Table of contents

- A. A single map

## iv. References

* None.
-/

public section

/-!

## A. A single map

-/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `c v • v` has increments parallel to the increments of `v`, then the values of `c` at two
linearly independent vectors are equal. -/
private lemma coeff_eq_of_linearIndependent {h : V → V} {c : V → K} (hc : ∀ v, h v = c v • v)
    (hh : ∀ v w, ∃ k : K, h v - h w = k • (v - w)) {v w : V}
    (hvw : LinearIndependent K ![v, w]) : c v = c w := by
  obtain ⟨k, hk⟩ := hh v w
  rw [hc, hc] at hk
  have h1 : (c v - k) • v + (k - c w) • w = 0 := by
    rw [← sub_eq_zero] at hk
    rw [← hk]
    module
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.mp hvw _ _ h1
  rw [sub_eq_zero] at h2 h3
  rw [h2, h3]

/-- In dimension at least two a map whose increments are parallel to the increments of its argument
has the form `v ↦ a + c • v`. -/
lemma exists_eq_add_smul_of_parallel_increments (hV : 1 < Module.rank K V) {g : V → V}
    (hg : ∀ v w, ∃ k : K, g v - g w = k • (v - w)) : ∃ (a : V) (c : K), ∀ v, g v = a + c • v := by
  have h0 (v : V) : ∃ k : K, g v - g 0 = k • v := by simpa using hg v 0
  choose c hc using h0
  have hinc (v w : V) : ∃ k : K, (g v - g 0) - (g w - g 0) = k • (v - w) := by
    simpa using hg v w
  have key {v w : V} (hvw : LinearIndependent K ![v, w]) : c v = c w :=
    coeff_eq_of_linearIndependent (h := fun v => g v - g 0) hc hinc hvw
  have hnt : Nontrivial V := by
    rw [← rank_pos_iff_nontrivial (R := K)]
    exact zero_lt_one.trans hV
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_rank hV he
  refine ⟨g 0, c e, fun v => ?_⟩
  suffices h : c v • v = c e • v by rw [← h, ← hc, add_sub_cancel]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  congr 1
  by_cases hev : LinearIndependent K ![e, v]
  · exact (key hev).symm
  · -- Here `v` lies on the line through `e`, and `u` is independent of both.
    obtain ⟨k, rfl⟩ : ∃ k : K, k • e = v := by
      by_contra hne
      exact hev ((LinearIndependent.pair_iff' he).mpr fun a ha => hne ⟨a, ha⟩)
    have hk : k ≠ 0 := fun h => hv (by rw [h, zero_smul])
    have h1 : LinearIndependent K ![k • e, u] := by
      rw [LinearIndependent.pair_iff] at hu ⊢
      intro s t hst
      rw [smul_smul] at hst
      obtain ⟨h2, h3⟩ := hu _ _ hst
      exact ⟨(mul_eq_zero.mp h2).resolve_right hk, h3⟩
    rw [key h1, ← key hu]

/-- In dimension at least two the increments of a map are parallel to the increments of its argument
if and only if the map has the form `v ↦ a + c • v`. -/
lemma parallel_increments_iff (hV : 1 < Module.rank K V) {g : V → V} :
    (∀ v w, ∃ k : K, g v - g w = k • (v - w)) ↔ ∃ (a : V) (c : K), ∀ v, g v = a + c • v := by
  refine ⟨exists_eq_add_smul_of_parallel_increments hV, ?_⟩
  rintro ⟨a, c, h⟩ v w
  exact ⟨c, by rw [h, h]; module⟩
