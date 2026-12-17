/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Physlib.SpaceAndTime.Space.Derivatives.Div
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-!

# Integrals over a box in space

The divergence theorem for a box and its consequences.

## i. Overview

A box consists of the points with coordinates between those of two opposite corners. The integral of
the divergence of a vector field over a box is the sum of the fluxes through the faces. It is zero
if the fluxes through opposite faces cancel, in particular for periodic vector fields and for vector
fields that are tangential at the faces.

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
noncomputable def pointOfCoord (y : Fin 3 → ℝ) : Space := ∑ i, y i • basis i

/-- The coordinates of a point. -/
@[simp]
lemma pointOfCoord_apply (y : Fin 3 → ℝ) (i : Fin 3) : pointOfCoord y i = y i := by
  fin_cases i <;> simp [pointOfCoord, Fin.sum_univ_three, basis_apply]

/-- The point is a smooth function of its coordinates. -/
lemma contDiff_pointOfCoord {k : WithTop ℕ∞} : ContDiff ℝ k pointOfCoord :=
  ContDiff.sum fun _ _ => by fun_prop

/-- A differentiable function on space is differentiable as a function of the coordinates, with the
same partial derivatives. -/
private lemma hasFDerivAt_comp_pointOfCoord {g : Space → ℝ} (hg : Differentiable ℝ g)
    (y : Fin 3 → ℝ) : ∃ g' : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => g (pointOfCoord y)) g' y ∧
      ∀ i, g' (Pi.single i 1) = ∂[i] g (pointOfCoord y) := by
  have hl : HasFDerivAt pointOfCoord (∑ i, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) i).smulRight (basis i : Space)) y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.smul_const _
  refine ⟨_, (hg _).hasFDerivAt.comp y hl, fun i => ?_⟩
  rw [Space.deriv_eq, ContinuousLinearMap.comp_apply]
  congr 1
  fin_cases i <;> simp [Fin.sum_univ_three]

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
    ∫ y in Set.Icc a b, (∇ ⬝ v) (pointOfCoord y) = boxFlux v a b := by
  choose g' hg' hgi using fun i y =>
    hasFDerivAt_comp_pointOfCoord ((hv i).differentiable one_ne_zero) y
  have hdiv (y : Fin 3 → ℝ) : (∇ ⬝ v) (pointOfCoord y) = ∑ i, g' i y (Pi.single i 1) := by
    simp only [hgi, Space.div]
  have hcdiv : Continuous fun y => (∇ ⬝ v) (pointOfCoord y) := by
    have hi (i : Fin 3) : Continuous fun x => ∂[i] (fun x => v x i) x := by
      simp only [Space.deriv_eq]
      exact ((hv i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    simp only [Space.div]
    exact continuous_finsetSum _ fun i _ =>
      (hi i).comp (contDiff_pointOfCoord (k := 0)).continuous
  simp only [hdiv]
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i y => v (pointOfCoord y) i) g' ∅ Set.countable_empty
    (fun i => ((hv i).continuous.comp (contDiff_pointOfCoord (k := 0)).continuous).continuousOn)
    (fun y _ i => hg' i y)
    ((hcdiv.congr hdiv).continuousOn.integrableOn_compact isCompact_Icc)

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
