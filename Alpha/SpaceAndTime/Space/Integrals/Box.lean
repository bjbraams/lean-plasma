/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhyslibAlpha.Electromagnetism.BoxChargeConservation
/-!

# Integrals over a box in space

The divergence theorem for a box and its consequences.

## i. Overview

A box consists of the points with coordinates between those of two opposite corners. The integral of
the divergence of a vector field over a box is the sum of the fluxes through the faces. It is zero
if the fluxes through opposite faces cancel, in particular for periodic vector fields and for vector
fields that are tangential at the faces.

The divergence theorem is `Space.integral_div_box` of PhyslibAlpha, which holds in any dimension.
This module gives a name to the flux through the faces and adds the consequences.

## ii. Key results

- `Space.pointOfCoord` : The point with given coordinates.
- `Space.boxFlux` : The flux through the faces of a box.
- `Space.integral_box_div_eq_boxFlux` : The divergence theorem for a box.
- `Space.integral_box_div_eq_zero` : The integral of a divergence is zero if fluxes cancel.

## iii. Table of contents

- A. Points and coordinates
- B. The integral of a divergence
- C. Fields tangent to the faces

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 5, equation (28), for
  the divergence theorem. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Space

open Space MeasureTheory

/-!

## A. Points and coordinates

-/

/-- The point of space with coordinates `y`. -/
def pointOfCoord (y : Fin 3 → ℝ) : Space := ⟨y⟩

/-- The coordinates of a point. -/
@[simp]
lemma pointOfCoord_apply (y : Fin 3 → ℝ) (i : Fin 3) : pointOfCoord y i = y i := rfl

/-- The point is a smooth function of its coordinates. -/
lemma contDiff_pointOfCoord {k : WithTop ℕ∞} : ContDiff ℝ k pointOfCoord :=
  mk_contDiff

/-!

## B. The integral of a divergence

-/

/-- The flux of a vector field `v` out of the box with the corners `a` and `b`, the sum over the
directions of the integrals of the normal component over two opposite faces. -/
noncomputable def boxFlux (v : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v (pointOfCoord (i.insertNth (b i) z)) i) -
    ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), v (pointOfCoord (i.insertNth (a i) z)) i)

/-- The divergence theorem for a box. -/
lemma integral_box_div_eq_boxFlux {v : Space → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, ContDiff ℝ 1 fun x => v x i) {a b : Fin 3 → ℝ} (hab : a ≤ b) :
    ∫ y in Set.Icc a b, (∇ ⬝ v) (pointOfCoord y) = boxFlux v a b :=
  integral_div_box v (contDiff_euclidean.mpr hv) a b hab

/-- The integral of the divergence of a vector field `v` over a box is zero if the fluxes through
opposite faces are equal. Here the normal components of `v` are compared at points `y` of the box
with the coordinate `y i` replaced by `a i` and `b i`. -/
lemma integral_box_div_eq_zero {v : Space → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, ContDiff ℝ 1 fun x => v x i) {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hface : ∀ i, ∀ y ∈ Set.Icc a b, v (pointOfCoord (Function.update y i (a i))) i =
      v (pointOfCoord (Function.update y i (b i))) i) :
    ∫ y in Set.Icc a b, (∇ ⬝ v) (pointOfCoord y) = 0 := by
  rw [integral_box_div_eq_boxFlux hv hab, boxFlux]
  refine Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc
    fun z hz => ?_)
  have hmem : i.insertNth (a i) z ∈ Set.Icc a b := by
    rw [Fin.insertNth_mem_Icc]
    exact ⟨⟨le_rfl, hab i⟩, hz⟩
  have h := hface i _ hmem
  rw [Fin.update_insertNth, Fin.update_insertNth] at h
  exact h.symm

/-- The point with one coordinate increased is a translate along the axis. -/
lemma pointOfCoord_update (y : Fin 3 → ℝ) (i : Fin 3) (c d : ℝ) :
    pointOfCoord (Function.update y i d) =
      pointOfCoord (Function.update y i c) + (d - c) • basis i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · have h0 : (basis i : Space) j = 0 := by rw [basis_apply, ite_eq_right (Ne.symm hj)]
    simpa [hj] using Or.inr h0

/-!

## C. Fields tangent to the faces

-/

/-- A vector field is tangent to the faces of the box with the corners `a` and `b`. The points of
the faces are obtained from the points `y` of the box by a change of one coordinate. -/
def IsTangentToBox (v : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Set.Icc a b, v (pointOfCoord (Function.update y i (a i))) i = 0 ∧
    v (pointOfCoord (Function.update y i (b i))) i = 0

/-- The product of a function and a tangent field is tangent. -/
lemma IsTangentToBox.smul {a b : Fin 3 → ℝ} {v : Space → EuclideanSpace ℝ (Fin 3)}
    (hv : IsTangentToBox v a b)
    (χ : Space → ℝ) : IsTangentToBox (fun x => χ x • v x) a b := fun i y hy => by
  simp only [PiLp.smul_apply, (hv i y hy).1, (hv i y hy).2, smul_zero, and_self]

end Space
