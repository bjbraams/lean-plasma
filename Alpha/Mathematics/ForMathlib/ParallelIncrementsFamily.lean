/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.ParallelIncrements
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!

# Families of maps with parallel increments

Maps with mutually parallel increments have a common dilation factor.

## i. Overview

Consider a family of maps `g i : V → V` on a vector space of dimension at least two, indexed by the
vertices of a connected graph. If `g i v - g i w` is a multiple of `v - w` for every `i`, and
`g i v - g j w` is a multiple of `v - w` for all `v ≠ w` when `i` and `j` are adjacent, then all
members of the family are the same affine map `v ↦ a + c • v`.

## ii. Key results

- `eq_zero_of_forall_exists_smul` : A vector that is a multiple of every nonzero vector is zero.
- `exists_eq_add_smul_of_parallel_increments_family` : The common affine map.

## iii. Table of contents

- A. Families of maps

## iv. References

* None.
-/

public section

/-!

## A. Families of maps

-/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In dimension at least two, a vector that is a multiple of every nonzero vector is zero. -/
lemma eq_zero_of_forall_exists_smul (hV : 1 < Module.rank K V) {x : V}
    (h : ∀ u : V, u ≠ 0 → ∃ k : K, x = k • u) : x = 0 := by
  by_contra hx
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hx
  rw [LinearIndependent.pair_iff] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simpa using hy 0 1 (by simp)
  obtain ⟨k, hk⟩ := h y hy0
  have h1 := hy 1 (-k) (by rw [one_smul, neg_smul, ← hk, add_neg_cancel])
  exact one_ne_zero h1.1

/-- Two affine maps `v ↦ a + c • v` and `v ↦ b + d • v` agree if the difference of their values at
two different vectors is a multiple of the difference of the vectors. -/
lemma eq_and_eq_of_parallel_increments (hV : 1 < Module.rank K V) [NeZero (2 : K)] {a b : V}
    {c d : K} (h : ∀ v w : V, v ≠ w → ∃ k : K, a + c • v - (b + d • w) = k • (v - w)) :
    a = b ∧ c = d := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have key (s : V) : (2 : K) • (a - b) + (c - d) • s = 0 := by
    refine eq_zero_of_forall_exists_smul hV fun u hu => ?_
    have hne : (2 : K)⁻¹ • (s + u) ≠ (2 : K)⁻¹ • (s - u) := by
      intro h0
      have h3 := smul_right_injective V (inv_ne_zero h2) h0
      have h4 : (2 : K) • u = 0 := by
        have : s + u - (s - u) = 0 := sub_eq_zero.mpr h3
        rw [two_smul]
        rw [← this]
        abel
      exact hu ((smul_eq_zero.mp h4).resolve_left h2)
    obtain ⟨k, hk⟩ := h _ _ hne
    obtain ⟨l, hl⟩ := h _ _ hne.symm
    refine ⟨k - l, ?_⟩
    have hd : (2 : K)⁻¹ • (s + u) - (2 : K)⁻¹ • (s - u) = u := by
      rw [← smul_sub, show s + u - (s - u) = (2 : K) • u by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have hd' : (2 : K)⁻¹ • (s - u) - (2 : K)⁻¹ • (s + u) = -u := by
      rw [← neg_sub, hd]
    rw [hd] at hk
    rw [hd'] at hl
    have hs : s = (2 : K)⁻¹ • (s + u) + (2 : K)⁻¹ • (s - u) := by
      rw [← smul_add, show s + u + (s - u) = (2 : K) • s by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [sub_smul k l u, ← hk, show l • u = -(l • -u) by simp, ← hl]
    nth_rw 1 [hs]
    module
  have hab : a = b := by
    have h0 := key 0
    rw [smul_zero, add_zero] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left h2)
  refine ⟨hab, ?_⟩
  have : Nontrivial V := (rank_pos_iff_nontrivial (R := K)).mp (zero_lt_one.trans hV)
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  have h1 := key s
  rw [hab, sub_self, smul_zero, zero_add] at h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hs)

/-- The members of a family of maps indexed by the vertices of a connected graph are the same affine
map if their increments, and the increments between adjacent members, are parallel to the increments
of the argument. -/
lemma exists_eq_add_smul_of_parallel_increments_family (hV : 1 < Module.rank K V)
    [NeZero (2 : K)] {ι : Type*} {G : SimpleGraph ι} (hG : G.Connected) {g : ι → V → V}
    (hself : ∀ i v w, v ≠ w → ∃ k : K, g i v - g i w = k • (v - w))
    (hcross : ∀ i j, G.Adj i j → ∀ v w, v ≠ w → ∃ k : K, g i v - g j w = k • (v - w)) :
    ∃ (a : V) (c : K), ∀ i v, g i v = a + c • v := by
  have hself' (i : ι) (v w : V) : ∃ k : K, g i v - g i w = k • (v - w) := by
    rcases eq_or_ne v w with rfl | hvw
    · exact ⟨0, by simp⟩
    · exact hself i v w hvw
  choose a c hac using fun i => exists_eq_add_smul_of_parallel_increments hV (hself' i)
  have hadj (i j : ι) (hij : G.Adj i j) : a i = a j ∧ c i = c j :=
    eq_and_eq_of_parallel_increments hV fun v w hvw => by
      rw [← hac i v, ← hac j w]
      exact hcross i j hij v w hvw
  obtain ⟨i₀⟩ := hG.nonempty
  refine ⟨a i₀, c i₀, fun i v => ?_⟩
  have hall : a i₀ = a i ∧ c i₀ = c i := by
    obtain ⟨p⟩ := hG.preconnected i₀ i
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ ih => exact ⟨(hadj _ _ h).1.trans ih.1, (hadj _ _ h).2.trans ih.2⟩
  rw [hall.1, hall.2]
  exact hac i v
