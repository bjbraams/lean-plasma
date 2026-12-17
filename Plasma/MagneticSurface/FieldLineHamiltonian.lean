/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import ForMathlib.VolumePreservingFlow
public import Plasma.MagneticSurface.StraightFieldLine
public import Plasma.Reconnection.MagneticIsland
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-!

# Magnetic field lines as a Hamiltonian system

The equations of the field lines in the form of Hamilton's equations.

## i. Overview

A magnetic field with the vector potential `Φ ∇θ + ψ ∇ζ` is `∇Φ ⨯ ∇θ + ∇ψ ⨯ ∇ζ`. Here `ψ` may depend
on all three coordinates `Φ`, `θ` and `ζ`, so that magnetic surfaces need not exist. With the
toroidal angle `ζ` as the time the field lines satisfy the canonical equations

`dθ/dζ = ∂H/∂Φ`, `dΦ/dζ = -∂H/∂θ`

with the Hamiltonian `H = -ψ`. The poloidal angle is the coordinate and the toroidal flux is the
momentum. The map that takes a point of a poloidal plane to the next intersections of its field line
with such a plane preserves the area `dθ dΦ`, which is the toroidal flux.

Let the Hamiltonian be `H₀(Φ) + h cos (m θ - n ζ)` with a single helical perturbation and let
`ι = H₀'`. At a resonant surface `m ι(Φ_s) = n`. With the helical angle `α = m θ - n ζ` the function
`∫ (ι - ι(Φ_s)) dΦ + h cos α` is constant on the field lines. Up to terms of third order in
`x = Φ - Φ_s` it is `ι'(Φ_s) x² / 2 + h cos α`, the function that describes a chain of magnetic
islands.

## ii. Key results

- `Plasma.hamiltonian_fieldLine` : The canonical equations of the field lines.
- `Plasma.measurePreserving_fieldLineMap` : The map of the field lines preserves flux.
- `Plasma.helicalInvariant_eq` : The invariant for a single helical perturbation.
- `Plasma.abs_helicalInvariant_sub_island_le` : Its approximation by the island function.

## iii. Table of contents

- A. The canonical equations
- B. Conservation of flux
- C. A single helical perturbation

## iv. References

* A. H. Boozer, Physics of magnetically confined plasmas. [ref: boozer_2004]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Space InnerProductSpace Matrix MeasureTheory

/-!

## A. The canonical equations

-/

/-- The magnetic field `∇Φ ⨯ ∇θ + ∇ψ ⨯ ∇ζ` in terms of the gradients of the coordinates, where
`ψΦ`, `ψθ` and `ψζ` are the partial derivatives of `ψ`. -/
noncomputable def canonicalField (ψΦ ψθ ψζ : ℝ) (gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  gΦ ⨯ₑ₃ gθ + (ψΦ • gΦ + ψθ • gθ + ψζ • gζ) ⨯ₑ₃ gζ

variable (ψΦ ψθ ψζ : ℝ) (gΦ gθ gζ : EuclideanSpace ℝ (Fin 3))

/-- If `ψ` depends only on the flux then the field has the straight-field-line form. -/
lemma canonicalField_eq_straightField (ι : ℝ) :
    canonicalField (-ι) 0 0 gΦ gθ gζ = straightField ι gΦ gθ gζ := by
  rw [canonicalField, straightField_eq_flux, zero_smul, zero_smul, add_zero, add_zero]

/-- The rate of change of the toroidal angle along the field is the inverse Jacobian. -/
lemma inner_canonicalField_toroidal :
    ⟪canonicalField ψΦ ψθ ψζ gΦ gθ gζ, gζ⟫_ℝ = inverseJacobian gΦ gθ gζ := by
  simp only [canonicalField, inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- With the toroidal angle as the time the field lines satisfy the canonical equations with the
Hamiltonian `H = -ψ`: the rate of `θ` is `∂H/∂Φ` and the rate of `Φ` is `-∂H/∂θ`. -/
lemma hamiltonian_fieldLine (hJ : inverseJacobian gΦ gθ gζ ≠ 0) :
    ⟪canonicalField ψΦ ψθ ψζ gΦ gθ gζ, gθ⟫_ℝ / ⟪canonicalField ψΦ ψθ ψζ gΦ gθ gζ, gζ⟫_ℝ = -ψΦ ∧
      ⟪canonicalField ψΦ ψθ ψζ gΦ gθ gζ, gΦ⟫_ℝ / ⟪canonicalField ψΦ ψθ ψζ gΦ gθ gζ, gζ⟫_ℝ =
        ψθ := by
  rw [inner_canonicalField_toroidal, div_eq_iff hJ, div_eq_iff hJ]
  constructor <;>
  · simp only [canonicalField, inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring

/-!

## B. Conservation of flux

-/

/-- The canonical vector field `(∂H/∂Φ, -∂H/∂θ)` of a function `H` of the pair `(θ, Φ)`. -/
noncomputable def canonicalVelocity (H : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0))

/-- The canonical vector field has no divergence. -/
lemma trace_fderiv_canonicalVelocity {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (z : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (canonicalVelocity H) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h1 (w : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ H z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ H) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 : HasFDerivAt (canonicalVelocity H) _ z := (h1 (0, 1)).prodMk (h1 (1, 0)).neg
  have hsymm : IsSymmSndFDerivAt ℝ H z := hH.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [h2.fderiv, LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hsymm.eq (1, 0) (0, 1)]

/-- The map `X ζ` that takes the values of `(θ, Φ)` on the poloidal plane `0` along the field lines
to their values on the plane `ζ` preserves the area `dθ dΦ`. For a Hamiltonian of period `2 π` the
map `X (2 π)` is the return map to a poloidal plane. -/
lemma measurePreserving_fieldLineMap {H : ℝ → ℝ × ℝ → ℝ} (hH : ∀ ζ, ContDiff ℝ 2 (H ζ))
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 2 ↿X) (h0 : ∀ z, X 0 z = z)
    (hflow : ∀ ζ z, HasDerivAt (fun ζ => X ζ z) (canonicalVelocity (H ζ) (X ζ z)) ζ) (ζ : ℝ)
    (hbij : Function.Bijective (X ζ)) : MeasurePreserving (X ζ) volume volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure
  refine measurePreserving_flow volume hX h0 hflow (fun ζ => ?_)
    (fun ζ z => trace_fderiv_canonicalVelocity (hH ζ) z) ζ hbij
  have h1 (w : ℝ × ℝ) : Differentiable ℝ fun z => fderiv ℝ (H ζ) z w :=
    (((hH ζ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero
  exact (h1 (0, 1)).prodMk (h1 (1, 0)).neg

/-!

## C. A single helical perturbation

-/

/-- The function `H₀(Φ) - H₀(Φ_s) - ι_s (Φ - Φ_s) + h cos α` of the flux `Φ` and the helical angle
`α` for the Hamiltonian `H₀ + h cos α` and the rotational transform `ι_s` of the resonant surface
`Φ_s`. -/
noncomputable def helicalInvariant (H₀ : ℝ → ℝ) (ιs Φs h Φ α : ℝ) : ℝ :=
  H₀ Φ - H₀ Φs - ιs * (Φ - Φs) + h * Real.cos α

/-- On a field line with the Hamiltonian `H₀(Φ) + h cos (m θ - n ζ)` the function
`helicalInvariant` is constant if `m ι_s = n`. -/
lemma helicalInvariant_eq {H₀ ι : ℝ → ℝ} (hH : ∀ Φ, HasDerivAt H₀ (ι Φ) Φ) {m n ιs Φs h : ℝ}
    (hres : m * ιs = n) {θ Φ : ℝ → ℝ} (hθ : ∀ ζ, HasDerivAt θ (ι (Φ ζ)) ζ)
    (hΦ : ∀ ζ, HasDerivAt Φ (m * h * Real.sin (m * θ ζ - n * ζ)) ζ) (ζ ζ' : ℝ) :
    helicalInvariant H₀ ιs Φs h (Φ ζ) (m * θ ζ - n * ζ) =
      helicalInvariant H₀ ιs Φs h (Φ ζ') (m * θ ζ' - n * ζ') := by
  have key (ζ : ℝ) : HasDerivAt
      (fun ζ => helicalInvariant H₀ ιs Φs h (Φ ζ) (m * θ ζ - n * ζ)) 0 ζ := by
    have hα : HasDerivAt (fun ζ => m * θ ζ - n * ζ) (m * ι (Φ ζ) - n) ζ := by
      simpa using ((hθ ζ).const_mul m).fun_sub ((hasDerivAt_id ζ).const_mul n)
    refine (((((hH (Φ ζ)).comp ζ (hΦ ζ)).sub_const (H₀ Φs)).fun_sub
      (((hΦ ζ).sub_const Φs).const_mul ιs)).fun_add (hα.cos.const_mul h)).congr_deriv ?_
    rw [← hres]
    ring
  exact is_const_of_deriv_eq_zero (fun ζ => (key ζ).differentiableAt) (fun ζ => (key ζ).deriv) ζ ζ'

/-- Near the resonant surface the invariant is the island function with the coefficients `ι'` and
`-h`, up to a term of third order in the distance to the surface. The constant `C` bounds the second
derivative of the rotational transform in the sense of the remainder of its Taylor polynomial. -/
lemma abs_helicalInvariant_sub_island_le {H₀ ι : ℝ → ℝ} (hH : ∀ Φ, HasDerivAt H₀ (ι Φ) Φ)
    {Φs ι' C x : ℝ} (hC : ∀ y, |y| ≤ |x| → |ι (Φs + y) - ι Φs - ι' * y| ≤ C * y ^ 2) (h α : ℝ) :
    |helicalInvariant H₀ (ι Φs) Φs h (Φs + x) α - islandFunction ι' (-h) x α| ≤ C * |x| ^ 3 := by
  have hC0 : 0 ≤ C * x ^ 2 := (abs_nonneg _).trans (hC x le_rfl)
  set g : ℝ → ℝ := fun y => H₀ (Φs + y) - ι Φs * y - ι' * y ^ 2 / 2 with hg
  have hd (y : ℝ) : HasDerivAt g (ι (Φs + y) - ι Φs - ι' * y) y := by
    have h1 : HasDerivAt (fun y => H₀ (Φs + y)) (ι (Φs + y)) y := (hH (Φs + y)).comp_const_add Φs y
    refine ((h1.fun_sub ((hasDerivAt_id y).const_mul (ι Φs))).fun_sub
      (((hasDerivAt_pow 2 y).const_mul ι').div_const 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have hbound : ∀ y ∈ Set.Icc (-|x|) |x|, ‖ι (Φs + y) - ι Φs - ι' * y‖ ≤ C * x ^ 2 := by
    intro y hy
    have h1 : |y| ≤ |x| := abs_le.mpr hy
    refine (hC y h1).trans ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have : y = 0 := by simpa using h1
      simp [this]
    · have hCn : 0 ≤ C := nonneg_of_mul_nonneg_left hC0 (by positivity)
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr h1) hCn
  have h2 := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hbound
    (x := 0) (y := x) ⟨by simp, abs_nonneg x⟩ ⟨neg_abs_le x, le_abs_self x⟩
  have h3 : helicalInvariant H₀ (ι Φs) Φs h (Φs + x) α - islandFunction ι' (-h) x α =
      g x - g 0 := by
    simp only [helicalInvariant, islandFunction, hg, add_zero, mul_zero]
    ring
  rw [h3]
  refine h2.trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, ← sq_abs]
  ring

end Plasma
