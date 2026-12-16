/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Plasma.ParticleMotion.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!

# The motion of a particle as a curve in a vector space

## i. Overview

Estimates for the motion of a particle over an interval of time use the mean value inequality for
functions of a real variable. This module describes a path in space by its position vector as a
function of a real time coordinate. The derivative of the position vector is the velocity, and in a
static magnetic field without electric field the derivative of the velocity is
`(q / m) v × B(x)`. It also gives the derivative and a bound for the cross product of two vectors.

## ii. Key results

- `Space.norm_cross_le` : The norm of a cross product is at most the product of the norms.
- `Space.hasDerivAt_cross` : The product rule for the cross product.
- `Plasma.positionCurve` : The position vector as a function of a real time coordinate.
- `Plasma.hasDerivAt_positionCurve` : Its derivative is the velocity.
- `Plasma.Species.IsTrajectory.hasDerivAt_velocityCurve` : The equation of motion in a static
  magnetic field.

## iii. Table of contents

- A. The cross product
- B. Paths in space
- C. The equation of motion

## iv. References

* None.
-/

@[expose] public section

namespace Space

open Matrix InnerProductSpace

/-!

## A. The cross product

-/

/-- The norm of a cross product is at most the product of the norms. -/
lemma norm_cross_le (v w : EuclideanSpace ℝ (Fin 3)) : ‖v ⨯ₑ₃ w‖ ≤ ‖v‖ * ‖w‖ := by
  have h := inner_cross_cross v w v w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_self_nonneg ⟪v, w⟫_ℝ]

/-- The product rule for the cross product of two functions of a real variable. -/
lemma hasDerivAt_cross {u w : ℝ → EuclideanSpace ℝ (Fin 3)} {u' w' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => u t ⨯ₑ₃ w t) (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') t := by
  have hui (i : Fin 3) : HasDerivAt (fun t => u t i) (u' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu
  have hwi (i : Fin 3) : HasDerivAt (fun t => w t i) (w' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
  refine hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivWithinAt_univ.mp
    (hasFDerivWithinAt_euclidean.mpr fun i => hasFDerivWithinAt_univ.mpr ?_))
  refine HasDerivAt.hasFDerivAt (f := fun t => (u t ⨯ₑ₃ w t) i)
    (f' := (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') i) ?_ |>.congr_fderiv ?_
  · fin_cases i
    · simp only [Fin.zero_eta, cross_apply_zero, PiLp.add_apply]
      exact (((hui 1).fun_mul (hwi 2)).fun_sub ((hui 2).fun_mul (hwi 1))).congr_deriv (by ring)
    · simp only [Fin.mk_one, cross_apply_one, PiLp.add_apply]
      exact (((hui 2).fun_mul (hwi 0)).fun_sub ((hui 0).fun_mul (hwi 2))).congr_deriv (by ring)
    · simp only [Fin.reduceFinMk, cross_apply_two, PiLp.add_apply]
      exact (((hui 0).fun_mul (hwi 1)).fun_sub ((hui 1).fun_mul (hwi 0))).congr_deriv (by ring)
  · ext
    simp

end Space

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## B. Paths in space

-/

/-- The position vector of the path `x` as a function of a real time coordinate. -/
noncomputable def positionCurve (x : Time → Space) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Space.basis.repr (x ⟨t⟩)

/-- The path in terms of its position vector. -/
lemma basis_repr_symm_positionCurve (x : Time → Space) (t : ℝ) :
    Space.basis.repr.symm (positionCurve x t) = x ⟨t⟩ := by
  rw [positionCurve, LinearIsometryEquiv.symm_apply_apply]

/-- The derivative of the position vector is the velocity. -/
lemma hasDerivAt_positionCurve {x : Time → Space} (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (positionCurve x) (∂ₜᵥ x ⟨t⟩) t := by
  have h1 : HasDerivAt (fun τ : ℝ => x ⟨τ⟩) (∂ₜ x ⟨t⟩) t :=
    Time.hasDerivAt_comp_toRealCLE_symm x t (hx _)
  have h2 := (Space.basis (d := 3)).repr.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  ext i
  rw [derivVec_space hx, deriv_space hx]
  simp [Space.basis_repr_apply]

/-- The derivative with respect to a real time coordinate of a differentiable function of time. -/
lemma hasDerivAt_mk {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    (hf : Differentiable ℝ f) (t : ℝ) : HasDerivAt (fun τ : ℝ => f ⟨τ⟩) (∂ₜ f ⟨t⟩) t :=
  Time.hasDerivAt_comp_toRealCLE_symm f t (hf _)

/-!

## C. The equation of motion

-/

/-- In a static magnetic field the velocity satisfies `dv/dt = (q / m) v × B(x)`. -/
lemma Species.IsTrajectory.hasDerivAt_velocityCurve {s : Species} {x : Time → Space}
    {B : Space → EuclideanSpace ℝ (Fin 3)}
    (h : s.IsTrajectory (s.lorentzForce 0 (fun _ => B)) x) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ∂ₜᵥ x ⟨τ⟩)
      ((s.charge / s.mass) • (∂ₜᵥ x ⟨t⟩ ⨯ₑ₃ B (x ⟨t⟩))) t := by
  refine (hasDerivAt_mk h.differentiable_velocity t).congr_deriv ?_
  have h1 := h.newton ⟨t⟩
  simp only [lorentzForce, Pi.zero_apply, zero_add] at h1
  rw [← inv_smul_smul₀ s.mass_ne_zero (∂ₜ (∂ₜᵥ x) ⟨t⟩), h1, smul_smul, inv_mul_eq_div]

end Plasma
