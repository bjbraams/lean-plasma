/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
/-!

# The closure of a form and its operator

The form of a closed linear map `S` determines the self-adjoint operator `S† S`.

## i. Overview

Let `S` be a closed linear map from a dense subspace of a real Hilbert space `E` to a real Hilbert
space `F`. The form `⟪S x, S y⟫` on the domain of `S` is then a closed nonnegative form. The
operator `S† S` is self-adjoint by a theorem of von Neumann, which is in TauCeti. This file shows
that it represents the form: `x` is in the domain of `S† S` with the value `f` if and only if
`⟪S x, S y⟫ = ⟪f, y⟫` for all `y` in the domain of `S`.

In applications `S` is the closure of a map that is given on a space `D` of smooth functions by two
linear maps `i : D → E` and `T : D → F`. The closure is single-valued if there are enough vectors
`k` in `F` for which `⟪T φ, k⟫` is bounded by the norm of `i φ`.

## ii. Key results

- `LinearPMap.mem_graph_adjointComp_iff_inner` : The representation of the form.
- `LinearPMap.mem_graph_adjointComp_zero_iff` : The operator and `S` have the same kernel.
- `closedExtension` : The closure of a map that is given by two linear maps.
- `graph_closedExtension` : A sufficient condition for the closure to be single-valued.
- `mem_graph_adjointComp_closedExtension_iff` : It is sufficient to test with vectors of `D`.

## iii. Table of contents

- A. The closure and the self-adjoint operator

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace LinearPMap

/-!

## A. The closure and the self-adjoint operator

-/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

namespace LinearPMap

variable [CompleteSpace E] {S : E →ₗ.[ℝ] F}

/-- The operator `S† S` represents the form `⟪S x, S y⟫`. -/
lemma mem_graph_adjointComp_iff_inner (hS : Dense (S.domain : Set E)) {x f : E} :
    (x, f) ∈ S.adjointComp.graph ↔
      ∃ x' : S.domain, (x' : E) = x ∧ ∀ y : S.domain, ⟪S x', S y⟫_ℝ = ⟪f, (y : E)⟫_ℝ := by
  rw [mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨⟨z, S.adjointComp_domain_le z.2⟩, rfl, fun y => (inner_adjointComp hS z y.2).symm⟩
  · rintro ⟨x', rfl, h⟩
    have h1 : S x' ∈ S†.domain := mem_adjoint_domain_of_exists _ ⟨f, fun y => (h y).symm⟩
    refine ⟨⟨x', mem_adjointComp_domain.mpr ⟨x'.2, h1⟩⟩, rfl, ?_⟩
    rw [adjointComp_apply]
    exact adjoint_apply_eq hS _ fun y => (h y).symm

/-- The operators `S† S` and `S` have the same kernel. -/
lemma mem_graph_adjointComp_zero_iff (hS : Dense (S.domain : Set E)) {x : E} :
    (x, (0 : E)) ∈ S.adjointComp.graph ↔ (x, (0 : F)) ∈ S.graph := by
  rw [mem_graph_adjointComp_iff_inner hS, mem_graph_iff]
  refine exists_congr fun x' => and_congr_right fun _ => ⟨fun h => ?_, fun h y => ?_⟩
  · have := h x'
    rwa [inner_zero_left, inner_self_eq_zero] at this
  · rw [h, inner_zero_left, inner_zero_left]

end LinearPMap

section Extension

variable {D : Type*} [AddCommGroup D] [Module ℝ D] (i : D →ₗ[ℝ] E) (T : D →ₗ[ℝ] F)

/-- The closure of the set of pairs `(i φ, T φ)`, as a partially defined linear map. -/
noncomputable def closedExtension : E →ₗ.[ℝ] F :=
  (LinearMap.range (i.prod T)).topologicalClosure.toLinearPMap

variable {i T}

/-- If the vectors `k` for which `⟪T φ, k⟫` is bounded by a multiple of the norm of `i φ` separate
the points of `F`, then the closure of the set of pairs `(i φ, T φ)` is the graph of a map. -/
lemma graph_closedExtension
    (h : ∀ g : F, (∀ k : F, (∃ C : ℝ, ∀ φ, |⟪T φ, k⟫_ℝ| ≤ C * ‖i φ‖) → ⟪g, k⟫_ℝ = 0) → g = 0) :
    (closedExtension i T).graph = (LinearMap.range (i.prod T)).topologicalClosure := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨x, g⟩ hx (rfl : x = 0)
  refine h g fun k ⟨C, hC⟩ => ?_
  have h1 : IsClosed {p : E × F | |⟪p.2, k⟫_ℝ| ≤ C * ‖p.1‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : ((LinearMap.range (i.prod T) : Submodule ℝ (E × F)) : Set (E × F)) ⊆
      {p : E × F | |⟪p.2, k⟫_ℝ| ≤ C * ‖p.1‖} := by
    rintro _ ⟨φ, rfl⟩
    exact hC φ
  have h3 := closure_minimal h2 h1 hx
  simpa using h3

variable [CompleteSpace E]
  (hgr : (closedExtension i T).graph = (LinearMap.range (i.prod T)).topologicalClosure)

include hgr

omit [CompleteSpace E] in
/-- The closure of the set of pairs is a closed map. -/
lemma isClosed_closedExtension : (closedExtension i T).IsClosed := by
  rw [LinearPMap.IsClosed, hgr]
  exact Submodule.isClosed_topologicalClosure _

omit [CompleteSpace E] in
/-- The closed map extends the given map. -/
lemma mem_graph_closedExtension (φ : D) : (i φ, T φ) ∈ (closedExtension i T).graph := by
  rw [hgr]
  exact Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

omit [CompleteSpace E] in
/-- The domain of the closed map is dense if the range of `i` is dense. -/
lemma dense_domain_closedExtension (hi : DenseRange i) :
    Dense ((closedExtension i T).domain : Set E) := by
  refine hi.mono ?_
  rintro _ ⟨φ, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (mem_graph_closedExtension hgr φ)

/-- The operator of the closed form is determined by test vectors in `D`. -/
lemma mem_graph_adjointComp_closedExtension_iff (hi : DenseRange i) {x f : E} :
    (x, f) ∈ (closedExtension i T).adjointComp.graph ↔
      ∃ k, (x, k) ∈ (closedExtension i T).graph ∧ ∀ φ, ⟪k, T φ⟫_ℝ = ⟪f, i φ⟫_ℝ := by
  rw [LinearPMap.mem_graph_adjointComp_iff_inner (dense_domain_closedExtension hgr hi)]
  constructor
  · rintro ⟨x', rfl, h⟩
    refine ⟨_, LinearPMap.mem_graph _ x', fun φ => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).mp (mem_graph_closedExtension hgr φ)
    change _ = i φ at hy
    change _ = T φ at hy'
    rw [← hy', h y, hy]
  · rintro ⟨k, hk, h⟩
    obtain ⟨x', hx, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hk
    refine ⟨x', hx, fun y => ?_⟩
    have h1 : IsClosed {p : E × F | ⟪closedExtension i T x', p.2⟫_ℝ = ⟪f, p.1⟫_ℝ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : ((LinearMap.range (i.prod T) : Submodule ℝ (E × F)) : Set (E × F)) ⊆
        {p : E × F | ⟪closedExtension i T x', p.2⟫_ℝ = ⟪f, p.1⟫_ℝ} := by
      rintro _ ⟨φ, rfl⟩
      exact h φ
    have h3 := LinearPMap.mem_graph _ y
    rw [hgr] at h3
    exact closure_minimal h2 h1 h3

/-- If the form of `φ` with test vectors is given by the inner product with a vector `f`, then `i φ`
is in the domain of the operator and has the value `f`. -/
lemma mem_graph_adjointComp_of_forall (hi : DenseRange i) {φ : D} {f : E}
    (h : ∀ ψ, ⟪T φ, T ψ⟫_ℝ = ⟪f, i ψ⟫_ℝ) :
    (i φ, f) ∈ (closedExtension i T).adjointComp.graph :=
  (mem_graph_adjointComp_closedExtension_iff hgr hi).mpr
    ⟨T φ, mem_graph_closedExtension hgr φ, h⟩

end Extension
