/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.VectorCalculus.CrossProduct
public import Plasma.ClassicalMechanics.ChargedParticle.TrajectoryCurve
public import Plasma.ClassicalMechanics.ChargedParticle.Gyrofrequency
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
/-!

# The adiabatic invariance of the magnetic moment

A bound on the change of the magnetic moment in a slowly varying field.

## i. Overview

A particle with velocity `v` in a magnetic field `B` has the magnetic moment
`μ = m |v ⨯ b|² / (2 |B|)`, where `b = B / |B|`. In a field that varies in space `μ` is not
constant. Its rate of change is of the order of `μ V / L`, where `V` is the speed and `L` is the
length scale of the field, but the main part of that rate oscillates with the gyration and has
average zero because the field has no divergence.

The oscillating part is the derivative along the gyration of an explicit function of position and
velocity. If that function is added to `μ`, the rate of change of the sum is smaller by a factor of
the order of `ρ / L`, where `ρ = V / |Ω|` is the gyroradius. The sum is the corrected moment. For a
particle that obeys the Lorentz equation in a static magnetic field without electric field this
module proves
`|M(t₂) - M(t₁)| ≤ 26 (m V² / B₀) (ρ / L) (V (t₂ - t₁) / L)`.
Here the field has a strength of at least `B₀` on the path, and its first and second derivatives are
at most `B₀ / L` and `B₀ / L²`. The constant does not depend on the field or on the particle. The
moment itself then varies by at most `(m V² / B₀) (ρ / L) (5 + 26 V (t₂ - t₁) / L)`. It is
conserved uniformly to first order in `ρ / L` over any fixed number of transit times `L / V`, and to
leading order over times that are short compared with `(L / ρ) (L / V)`.

The result concerns the Lorentz equation. It is separate from the exact conservation of the
magnetic moment in the reduced guiding-center equations.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.magneticMoment` : The magnetic moment `m |v ⨯ b|² / (2 |B|)`.
- `ClassicalMechanics.momentCorrection` : The correction, before multiplication by `m² / q`.
- `ClassicalMechanics.ChargedParticle.correctedMagneticMoment` : The corrected moment.
- `ClassicalMechanics.abs_momentCorrection_le` : A bound for the correction.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.abs_correctedMagneticMoment_sub_le` : The
  corrected moment varies
  slowly along a solution of the Lorentz equation.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.abs_magneticMoment_sub_le` : The variation of the
  moment itself.

## iii. Table of contents

- A. The moment and its correction
- B. Algebraic identities and bounds
- C. The rate of change of the corrected moment
- D. The corrected moment of a particle
- E. The variation along a solution of the Lorentz equation

## iv. References

* M. Kruskal, Asymptotic theory of Hamiltonian and other systems with all solutions nearly
  periodic. [ref: kruskal_1962]
* T. G. Northrop, The Adiabatic Motion of Charged Particles. [ref: northrop_1963]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The moment and its correction

-/

/-- The perpendicular energy per unit mass divided by the field strength, for a particle with
velocity `v` in a field `f`. It is equal to `|v ⨯ b|² / (2 |f|)` with `b = f / |f|`. -/
noncomputable def perpEnergyRatio (f v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v‖ ^ 2 / 2 * ‖f‖⁻¹ - ⟪v, f⟫_ℝ ^ 2 / 2 * ‖f‖⁻¹ ^ 3

/-- The function of the velocity whose derivative along the gyration cancels the rate of change of
the perpendicular energy divided by the field strength. The field is `f` and its derivative in the
direction `w` is `a w`. -/
noncomputable def momentCorrection (f : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(3 / 4 * ⟪v, f⟫_ℝ ^ 2 * ‖f‖⁻¹ ^ 7 * ⟪v ⨯ₑ₃ f, a f⟫_ℝ +
    (‖v‖ ^ 2 / 2 * ‖f‖⁻¹ ^ 5 - 3 / 4 * ⟪v, f⟫_ℝ ^ 2 * ‖f‖⁻¹ ^ 7) * ⟪f, a (v ⨯ₑ₃ f)⟫_ℝ +
    1 / 4 * ⟪v, f⟫_ℝ * ‖f‖⁻¹ ^ 5 * (⟪v, a (v ⨯ₑ₃ f)⟫_ℝ + ⟪v ⨯ₑ₃ f, a v⟫_ℝ))

/-!

## B. Algebraic identities and bounds

-/

/-- The trace of a linear map in terms of its action on the vectors `f`, `v` and `v ⨯ f`. -/
private lemma trace_identity (f v : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ‖v ⨯ₑ₃ f‖ ^ 2 * ∑ i, a (EuclideanSpace.single i 1) i =
      ‖v‖ ^ 2 * ⟪f, a f⟫_ℝ - ⟪v, f⟫_ℝ * (⟪f, a v⟫_ℝ + ⟪v, a f⟫_ℝ) + ‖f‖ ^ 2 * ⟪v, a v⟫_ℝ +
        ⟪v ⨯ₑ₃ f, a (v ⨯ₑ₃ f)⟫_ℝ := by
  have ha (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : a w i =
      w 0 * a (EuclideanSpace.single 0 1) i + w 1 * a (EuclideanSpace.single 1 1) i +
        w 2 * a (EuclideanSpace.single 2 1) i := by
    have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) +
        w 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      apply ext_three <;> simp
    conv_lhs => rw [hw]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [← real_inner_self_eq_norm_sq, inner_eq_three, Fin.sum_univ_three]
  rw [ha f 0, ha f 1, ha f 2, ha v 0, ha v 1, ha v 2, ha (v ⨯ₑ₃ f) 0, ha (v ⨯ₑ₃ f) 1,
    ha (v ⨯ₑ₃ f) 2]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The norm of the cross product. -/
private lemma norm_cross_sq (v f : EuclideanSpace ℝ (Fin 3)) :
    ‖v ⨯ₑ₃ f‖ ^ 2 = ‖v‖ ^ 2 * ‖f‖ ^ 2 - ⟪v, f⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross_cross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v f]
  ring

/-- A product is bounded by the product of the bounds. -/
private lemma abs_mul_le_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

/-- A sum is bounded by the sum of the bounds. -/
private lemma abs_add_le_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le x y).trans (add_le_add hx hy)

/-- A difference is bounded by the sum of the bounds. -/
private lemma abs_sub_le_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
  (abs_sub x y).trans (add_le_add hx hy)

/-- The bound for an inner product with the image of a vector under a linear map. -/
private lemma abs_inner_map_le {x y : EuclideanSpace ℝ (Fin 3)}
    {a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {X Y A : ℝ}
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (ha : ‖a‖ ≤ A) : |⟪x, a y⟫_ℝ| ≤ X * (A * Y) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul hx ((a.le_opNorm y).trans
    (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha))) (norm_nonneg _)
    ((norm_nonneg _).trans hx))

/-- The correction is at most `(5 / 2) |v|³ |a| / |f|³`, where `a` is the derivative of the
field. -/
lemma abs_momentCorrection_le {f v : EuclideanSpace ℝ (Fin 3)}
    {a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hf : f ≠ 0) :
    |momentCorrection f a v| ≤ 5 / 2 * (‖v‖ ^ 3 * ‖a‖ * ‖f‖⁻¹ ^ 3) := by
  have hz : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hc : ‖v ⨯ₑ₃ f‖ ≤ ‖v‖ * ‖f‖ := norm_cross_le v f
  have hs : |⟪v, f⟫_ℝ| ≤ ‖v‖ * ‖f‖ := abs_real_inner_le_norm v f
  have hs2 : |⟪v, f⟫_ℝ ^ 2| ≤ (‖v‖ * ‖f‖) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hn (c : ℝ) (hc : 0 ≤ c) : |c| ≤ c := (abs_of_nonneg hc).le
  rw [momentCorrection, abs_neg]
  refine (abs_add_le_add (abs_add_le_add
    (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (hn (3 / 4) (by norm_num)) hs2)
      (hn (‖f‖⁻¹ ^ 7) (by positivity))) (abs_inner_map_le hc le_rfl le_rfl))
    (abs_mul_le_mul (abs_sub_le_add (hn (‖v‖ ^ 2 / 2 * ‖f‖⁻¹ ^ 5) (by positivity))
      (abs_mul_le_mul (abs_mul_le_mul (hn (3 / 4) (by norm_num)) hs2)
      (hn (‖f‖⁻¹ ^ 7) (by positivity)))) (abs_inner_map_le le_rfl hc le_rfl)))
    (abs_mul_le_mul (abs_mul_le_mul
      (abs_mul_le_mul (hn (1 / 4) (by norm_num)) hs)
      (hn (‖f‖⁻¹ ^ 5) (by positivity))) (abs_add_le_add (abs_inner_map_le le_rfl hc le_rfl)
        (abs_inner_map_le hc le_rfl le_rfl)))).trans (le_of_eq ?_)
  field_simp
  ring

/-!

## C. The rate of change of the corrected moment

-/

/-- The derivative of the inverse of the norm along a differentiable curve. -/
private lemma hasDerivAt_inv_norm {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (hf0 : f t ≠ 0) :
    HasDerivAt (fun t => ‖f t‖⁻¹) (-(‖f t‖⁻¹ ^ 3 * ⟪f t, f'⟫_ℝ)) t := by
  have hz : 0 < ‖f t‖ := norm_pos_iff.mpr hf0
  have h1 : HasDerivAt (fun t => ‖f t‖) (⟪f t, f'⟫_ℝ / ‖f t‖) t := by
    have h2 := (hf.norm_sq).sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_deriv ?_
    field_simp
  refine (h1.fun_inv hz.ne').congr_deriv ?_
  field_simp

/-- The rate of change of the corrected moment per unit mass, multiplied by `ω`. The field is `f`,
its spatial derivative is `a`, the rate of change of `a` along the path is `α` and the velocity is
`v`. These are the terms that remain in the product rule after the cancellation of the order zero in
`1 / ω`. -/
private noncomputable def correctedMomentRate (f v : EuclideanSpace ℝ (Fin 3))
    (a α : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -((3 / 4 * (2 * ⟪v, f⟫_ℝ * ⟪v, a v⟫_ℝ) * ‖f‖⁻¹ ^ 7 -
      3 / 4 * ⟪v, f⟫_ℝ ^ 2 * (7 * ‖f‖⁻¹ ^ 9 * ⟪f, a v⟫_ℝ)) * ⟪v ⨯ₑ₃ f, a f⟫_ℝ +
    3 / 4 * ⟪v, f⟫_ℝ ^ 2 * ‖f‖⁻¹ ^ 7 *
      (⟪v ⨯ₑ₃ a v, a f⟫_ℝ + ⟪v ⨯ₑ₃ f, a (a v)⟫_ℝ + ⟪v ⨯ₑ₃ f, α f⟫_ℝ) +
    (-(‖v‖ ^ 2 / 2 * (5 * ‖f‖⁻¹ ^ 7 * ⟪f, a v⟫_ℝ)) -
      (3 / 4 * (2 * ⟪v, f⟫_ℝ * ⟪v, a v⟫_ℝ) * ‖f‖⁻¹ ^ 7 -
      3 / 4 * ⟪v, f⟫_ℝ ^ 2 * (7 * ‖f‖⁻¹ ^ 9 * ⟪f, a v⟫_ℝ))) * ⟪f, a (v ⨯ₑ₃ f)⟫_ℝ +
    (‖v‖ ^ 2 / 2 * ‖f‖⁻¹ ^ 5 - 3 / 4 * ⟪v, f⟫_ℝ ^ 2 * ‖f‖⁻¹ ^ 7) *
      (⟪a v, a (v ⨯ₑ₃ f)⟫_ℝ + ⟪f, a (v ⨯ₑ₃ a v)⟫_ℝ + ⟪f, α (v ⨯ₑ₃ f)⟫_ℝ) +
    (1 / 4 * ⟪v, a v⟫_ℝ * ‖f‖⁻¹ ^ 5 -
      1 / 4 * ⟪v, f⟫_ℝ * (5 * ‖f‖⁻¹ ^ 7 * ⟪f, a v⟫_ℝ)) *
      (⟪v, a (v ⨯ₑ₃ f)⟫_ℝ + ⟪v ⨯ₑ₃ f, a v⟫_ℝ) +
    1 / 4 * ⟪v, f⟫_ℝ * ‖f‖⁻¹ ^ 5 * (⟪v, a (v ⨯ₑ₃ a v)⟫_ℝ + ⟪v ⨯ₑ₃ a v, a v⟫_ℝ +
      (⟪v, α (v ⨯ₑ₃ f)⟫_ℝ + ⟪v ⨯ₑ₃ f, α v⟫_ℝ)))

/-- The bound for the rate of change of the corrected moment in terms of bounds for the speed and
for the first two derivatives of the field. -/
private lemma abs_correctedMomentRate_le {f v : EuclideanSpace ℝ (Fin 3)} {V A H : ℝ}
    {a α : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hf0 : f ≠ 0)
    (hV : ‖v‖ ≤ V) (hA : ‖a‖ ≤ A) (hH : ‖α‖ ≤ H) :
    |correctedMomentRate f v a α| ≤
      47 / 2 * (V ^ 4 * A ^ 2 * ‖f‖⁻¹ ^ 4) + 5 / 2 * (V ^ 3 * H * ‖f‖⁻¹ ^ 3) := by
  have hz : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  rw [correctedMomentRate]
  set c := v ⨯ₑ₃ f
  set e := v ⨯ₑ₃ a v
  have hVn : 0 ≤ V := (norm_nonneg _).trans hV
  have hAn : 0 ≤ A := (norm_nonneg _).trans hA
  have hHn : 0 ≤ H := (norm_nonneg _).trans hH
  have hcn : ‖c‖ ≤ V * ‖f‖ := (norm_cross_le _ _).trans (by gcongr)
  have hav : ‖a (v)‖ ≤ A * V := ((a).le_opNorm _).trans (by gcongr)
  have hen : ‖e‖ ≤ V * (A * V) := (norm_cross_le _ _).trans (by gcongr)
  have hsn : |⟪v, f⟫_ℝ| ≤ V * ‖f‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have hs2 : |⟪v, f⟫_ℝ ^ 2| ≤ (V * ‖f‖) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
  have hn (c : ℝ) (hc : 0 ≤ c) : |c| ≤ c := (abs_of_nonneg hc).le
  have hzn (n : ℕ) : |‖f‖⁻¹ ^ n| ≤ ‖f‖⁻¹ ^ n := hn _ (by positivity)
  have hN2 : |‖v‖ ^ 2 / 2| ≤ V ^ 2 / 2 := (hn _ (by positivity)).trans (by gcongr)
  have hσ : |⟪v, a (v)⟫_ℝ| ≤ V * (A * V) := abs_inner_map_le hV hV hA
  have hζ : |⟪f, a (v)⟫_ℝ| ≤ ‖f‖ * (A * V) := abs_inner_map_le le_rfl hV hA
  have h34 := hn (3 / 4) (by norm_num)
  have h14 := hn (1 / 4) (by norm_num)
  have hX := abs_sub_le_add (abs_mul_le_mul (abs_mul_le_mul h34
      (abs_mul_le_mul (abs_mul_le_mul (hn 2 (by norm_num)) hsn) hσ)) (hzn 7))
    (abs_mul_le_mul (abs_mul_le_mul h34 hs2)
      (abs_mul_le_mul (abs_mul_le_mul (hn 7 (by norm_num)) (hzn 9)) hζ))
  have hY := abs_mul_le_mul (abs_mul_le_mul h34 hs2) (hzn 7)
  have hW := abs_mul_le_mul (abs_mul_le_mul (hn 5 (by norm_num)) (hzn 7)) hζ
  rw [abs_neg]
  refine (abs_add_le_add (abs_add_le_add (abs_add_le_add (abs_add_le_add (abs_add_le_add
    (abs_mul_le_mul hX (abs_inner_map_le hcn le_rfl hA))
    (abs_mul_le_mul hY (abs_add_le_add (abs_add_le_add (abs_inner_map_le hen le_rfl hA)
      (abs_inner_map_le hcn hav hA)) (abs_inner_map_le hcn le_rfl hH))))
    (abs_mul_le_mul (abs_sub_le_add ((abs_neg _).trans_le (abs_mul_le_mul hN2 hW)) hX)
      (abs_inner_map_le le_rfl hcn hA)))
    (abs_mul_le_mul (abs_sub_le_add (abs_mul_le_mul hN2 (hzn 5)) hY)
      (abs_add_le_add (abs_add_le_add (abs_inner_map_le hav hcn hA)
        (abs_inner_map_le le_rfl hen hA)) (abs_inner_map_le le_rfl hcn hH))))
    (abs_mul_le_mul (abs_sub_le_add (abs_mul_le_mul (abs_mul_le_mul h14 hσ) (hzn 5))
      (abs_mul_le_mul (abs_mul_le_mul h14 hsn) hW))
      (abs_add_le_add (abs_inner_map_le hV hcn hA) (abs_inner_map_le hcn hV hA))))
    (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul h14 hsn) (hzn 5))
      (abs_add_le_add (abs_add_le_add (abs_inner_map_le hV hen hA)
        (abs_inner_map_le hen hV hA)) (abs_add_le_add (abs_inner_map_le hV hcn hH)
          (abs_inner_map_le hcn hV hH))))).trans (le_of_eq ?_)
  field_simp
  ring

/-- The rate of change of the corrected moment per unit mass. The field on the path is `f` and its
spatial derivative on the path is `a`. The terms of order zero in `1 / ω` cancel because the trace
of `a` vanishes. -/
private lemma exists_hasDerivAt_correctedMoment
    {f v : ℝ → EuclideanSpace ℝ (Fin 3)} {ω t V A H : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {α : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) (hf0 : f t ≠ 0)
    (hf : HasDerivAt f (a t (v t)) t) (hv : HasDerivAt v (ω • (v t ⨯ₑ₃ f t)) t)
    (ha : HasDerivAt a α t) (htr : ∑ i, a t (EuclideanSpace.single i 1) i = 0)
    (hV : ‖v t‖ ≤ V) (hA : ‖a t‖ ≤ A) (hH : ‖α‖ ≤ H) :
    ∃ r, HasDerivAt (fun t => perpEnergyRatio (f t) (v t) +
        ω⁻¹ * momentCorrection (f t) (a t) (v t)) (ω⁻¹ * r) t ∧
      |r| ≤ 47 / 2 * (V ^ 4 * A ^ 2 * ‖f t‖⁻¹ ^ 4) + 5 / 2 * (V ^ 3 * H * ‖f t‖⁻¹ ^ 3) := by
  have hz : 0 < ‖f t‖ := norm_pos_iff.mpr hf0
  have hβ := hasDerivAt_inv_norm hf hf0
  have hN : HasDerivAt (fun t => ‖v t‖ ^ 2) 0 t := by
    refine hv.norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm, inner_cross_left_self]
    ring
  have hs : HasDerivAt (fun t => ⟪v t, f t⟫_ℝ) ⟪v t, a t (v t)⟫_ℝ t := by
    refine (hv.inner ℝ hf).congr_deriv ?_
    rw [real_inner_smul_left, inner_cross_right_self]
    ring
  have hc := hasDerivAt_cross hv hf
  set c := v t ⨯ₑ₃ f t with hcdef
  set e := v t ⨯ₑ₃ a t (v t) with hedef
  have hd : c ⨯ₑ₃ f t = ⟪v t, f t⟫_ℝ • f t - ‖f t‖ ^ 2 • v t := by
    rw [hcdef, cross_cross_eq, real_inner_self_eq_norm_sq]
  rw [cross_smul_left, hd] at hc
  have hP := hc.inner ℝ (ha.clm_apply hf)
  have hQ := hf.inner ℝ (ha.clm_apply hc)
  have hR := (hv.inner ℝ (ha.clm_apply hc)).fun_add (hc.inner ℝ (ha.clm_apply hv))
  have hJ := (((hN.div_const 2).fun_mul hβ).fun_sub (((hs.fun_pow 2).div_const 2).fun_mul
    (hβ.fun_pow 3))).fun_add (((((((hs.fun_pow 2).const_mul (3 / 4)).fun_mul
      (hβ.fun_pow 7)).fun_mul hP).fun_add ((((hN.div_const 2).fun_mul (hβ.fun_pow 5)).fun_sub
      (((hs.fun_pow 2).const_mul (3 / 4)).fun_mul (hβ.fun_pow 7))).fun_mul hQ)).fun_add
      (((hs.const_mul (1 / 4)).fun_mul (hβ.fun_pow 5)).fun_mul hR)).fun_neg.const_mul ω⁻¹)
  refine ⟨correctedMomentRate (f t) (v t) (a t) α, hJ.congr_deriv ?_,
    abs_correctedMomentRate_le hf0 hV hA hH⟩
  have htrace := trace_identity (f t) (v t) (a t)
  rw [htr, mul_zero, ← hcdef] at htrace
  have hcac : ⟪c, a t c⟫_ℝ = -(‖v t‖ ^ 2 * ⟪f t, a t (f t)⟫_ℝ) +
      ⟪v t, f t⟫_ℝ * (⟪f t, a t (v t)⟫_ℝ + ⟪v t, a t (f t)⟫_ℝ) -
        ‖f t‖ ^ 2 * ⟪v t, a t (v t)⟫_ℝ := by linarith
  simp only [correctedMomentRate, ← hcdef, ← hedef, map_add, map_sub, map_smul, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hcac]
  push_cast
  field_simp
  ring

/-!

## D. The corrected moment of a particle

-/

/-- The derivative of a vector field at the position `x`, as a linear map of displacements. -/
noncomputable def fieldDerivative (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (fderiv ℝ B x).comp
    (Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The derivative of a vector field as a linear map of displacements has the same norm. -/
lemma norm_fieldDerivative_le (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    ‖fieldDerivative B x‖ ≤ ‖fderiv ℝ B x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  refine ((fderiv ℝ B x).le_opNorm _).trans_eq ?_
  congr 1
  exact (Space.basis (d := 3)).repr.symm.norm_map w

/-- The trace of the derivative of a vector field is its divergence. -/
lemma sum_fieldDerivative {B : Space → EuclideanSpace ℝ (Fin 3)} (hB : Differentiable ℝ B)
    (x : Space) : ∑ i, fieldDerivative B x (EuclideanSpace.single i 1) i = (∇ ⬝ B) x := by
  rw [Space.div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Space.basis (d := 3)).repr.symm (EuclideanSpace.single i 1) = Space.basis i :=
    (Space.basis (d := 3)).repr_symm_single i
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := B x)).comp x (hB x).hasFDerivAt
  have h3 : fderiv ℝ (fun y => B y i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ B x) :=
    h2.fderiv
  rw [Space.deriv_eq, h3]
  exact congrArg (fun y => fderiv ℝ B x y i) h1

/-- The derivative of a vector field along a curve `y` with velocity `w` changes at a rate `α` that
is at most the norm of the second derivative of the field times the speed. -/
private lemma exists_hasDerivAt_fieldDerivative {B : Space → EuclideanSpace ℝ (Fin 3)}
    (hB : ContDiff ℝ 2 B) {y : ℝ → Space} {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hy : HasDerivAt y ((Space.basis (d := 3)).repr.symm w) t) :
    ∃ α, HasDerivAt (fun τ => fieldDerivative B (y τ)) α t ∧
      ‖α‖ ≤ ‖fderiv ℝ (fderiv ℝ B) (y t)‖ * ‖w‖ := by
  have hB' : Differentiable ℝ (fderiv ℝ B) :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set ι := (Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hιn (w : EuclideanSpace ℝ (Fin 3)) : ‖ι w‖ = ‖w‖ :=
    (Space.basis (d := 3)).repr.symm.norm_map w
  have hy' : HasDerivAt y (ι w) t := hy
  have h3 := (hB' (y t)).hasFDerivAt.comp_hasDerivAt t hy'
  refine ⟨(fderiv ℝ (fderiv ℝ B) (y t) (ι w)).comp ι,
    (h3.clm_comp (hasDerivAt_const t ι)).congr_deriv (by simp), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hιn, ← hιn w]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

/-- The derivative of the position along a differentiable path is the velocity. -/
private lemma hasDerivAt_position {x : Time → Space} (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => x ⟨τ⟩) ((Space.basis (d := 3)).repr.symm (∂ₜᵥ x ⟨t⟩)) t := by
  set ι := (Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine (ι.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_positionCurve hx t)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun τ => (basis_repr_symm_positionCurve x τ).symm

namespace ChargedParticle

variable (s : ChargedParticle)

/-- The magnetic moment `m |v ⨯ b|² / (2 |B|)` of a particle with velocity `v` at the position `x`,
where `b = B / |B|` is the direction of the field. -/
noncomputable def magneticMoment (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.mass * ‖v ⨯ₑ₃ (‖B x‖⁻¹ • B x)‖ ^ 2 / (2 * ‖B x‖)

/-- The corrected magnetic moment. The correction is of the order of the gyroradius divided by the
length scale of the field. -/
noncomputable def correctedMagneticMoment (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.magneticMoment B x v +
    s.mass ^ 2 / s.charge * momentCorrection (B x) (fieldDerivative B x) v

/-- The magnetic moment is the mass times the perpendicular energy per unit mass divided by the
field strength. -/
lemma magneticMoment_eq_perpEnergyRatio {B : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hB : B x ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    s.magneticMoment B x v = s.mass * perpEnergyRatio (B x) v := by
  have hz : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  rw [magneticMoment, perpEnergyRatio, cross_smul_right, norm_smul, mul_pow, norm_cross_sq,
    norm_inv, norm_norm]
  field_simp

/-!

## E. The variation along a solution of the Lorentz equation

-/

variable {s} {x : Time → Space} {B : Space → EuclideanSpace ℝ (Fin 3)}

/-- The bound for the rate of change of the corrected moment per unit mass, for a field strength
`z ≥ B₀` and derivatives of the field that are at most `B₀ / L` and `B₀ / L²`. -/
private lemma momentRate_bound_le {B₀ L V z : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hV : 0 ≤ V)
    (hz : B₀ ≤ z) :
    47 / 2 * (V ^ 4 * (B₀ / L) ^ 2 * z⁻¹ ^ 4) + 5 / 2 * (V ^ 3 * (B₀ / L ^ 2 * V) * z⁻¹ ^ 3) ≤
      26 * (V ^ 4 / (B₀ ^ 2 * L ^ 2)) := by
  have hz0 : 0 < z := hB₀.trans_le hz
  have hzB : z⁻¹ ≤ B₀⁻¹ := inv_anti₀ hB₀ hz
  calc _ ≤ 47 / 2 * (V ^ 4 * (B₀ / L) ^ 2 * B₀⁻¹ ^ 4) +
        5 / 2 * (V ^ 3 * (B₀ / L ^ 2 * V) * B₀⁻¹ ^ 3) := by gcongr
    _ = _ := by field_simp; ring

/-- The corrected magnetic moment along a solution of the Lorentz equation in a static magnetic
field. The strength of the field on the path is at least `B₀`, and its first and second derivatives
are at most `B₀ / L` and `B₀ / L²`. In the time `t₂ - t₁` the corrected moment changes by at most
`26 (m V² / B₀) (ρ / L) (V (t₂ - t₁) / L)`, where `V` is the speed and `ρ` is the gyroradius of a
particle of speed `V` in the field `B₀`. -/
lemma IsTrajectory.abs_correctedMagneticMoment_sub_le
    (h : s.IsTrajectory (s.lorentzForce 0 (fun _ => B)) x) (hq : s.charge ≠ 0)
    (hB : ContDiff ℝ 2 B) (hdiv : ∀ y, (∇ ⬝ B) y = 0) {B₀ L V : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L)
    {t₁ t₂ : Time} (ht : t₁.val ≤ t₂.val) (hV : ‖∂ₜᵥ x t₁‖ = V)
    (h0 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val → B₀ ≤ ‖B (x t)‖)
    (h1 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val → ‖fderiv ℝ B (x t)‖ ≤ B₀ / L)
    (h2 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val →
      ‖fderiv ℝ (fderiv ℝ B) (x t)‖ ≤ B₀ / L ^ 2) :
    |s.correctedMagneticMoment B (x t₂) (∂ₜᵥ x t₂) -
        s.correctedMagneticMoment B (x t₁) (∂ₜᵥ x t₁)| ≤
      26 * (s.mass * V ^ 2 / B₀) * (s.gyroradius B₀ V / L) * (V * (t₂.val - t₁.val) / L) := by
  have hm := s.mass_pos
  have hω : s.charge / s.mass ≠ 0 := div_ne_zero hq hm.ne'
  have hVn : 0 ≤ V := hV ▸ norm_nonneg _
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hpos := hasDerivAt_position h.differentiable_position
  have hfield (t : ℝ) : HasDerivAt (fun τ : ℝ => B (x ⟨τ⟩))
      (fieldDerivative B (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)) t :=
    (hBd _).hasFDerivAt.comp_hasDerivAt t (hpos t)
  have hspeed (t : Time) : ‖∂ₜᵥ x t‖ = V := (h.norm_velocity_eq_of_magnetic t t₁).trans hV
  have key (t : ℝ) (htI : t ∈ Set.Icc t₁.val t₂.val) : ∃ r,
      HasDerivAt (fun τ : ℝ => s.correctedMagneticMoment B (x ⟨τ⟩) (∂ₜᵥ x ⟨τ⟩)) r t ∧
        |r| ≤ 26 * (s.mass * V ^ 2 / B₀) * (s.gyroradius B₀ V / L) * (V / L) := by
    have hb := h0 ⟨t⟩ htI
    have hbpos : 0 < ‖B (x ⟨t⟩)‖ := hB₀.trans_le hb
    have hA : ‖fieldDerivative B (x ⟨t⟩)‖ ≤ B₀ / L :=
      (norm_fieldDerivative_le _ _).trans (h1 ⟨t⟩ htI)
    obtain ⟨α, hα, hαn⟩ := exists_hasDerivAt_fieldDerivative hB (hpos t)
    have hH : ‖α‖ ≤ B₀ / L ^ 2 * V := by
      refine hαn.trans ?_
      rw [hspeed]
      gcongr
      exact h2 ⟨t⟩ htI
    obtain ⟨r, hr, hrb⟩ := exists_hasDerivAt_correctedMoment (f := fun τ : ℝ => B (x ⟨τ⟩))
      (v := fun τ : ℝ => ∂ₜᵥ x ⟨τ⟩) (a := fun τ : ℝ => fieldDerivative B (x ⟨τ⟩))
      (ω := s.charge / s.mass) hω (norm_pos_iff.mp hbpos) (hfield t)
      (h.hasDerivAt_velocityCurve t) hα ((sum_fieldDerivative hBd _).trans (hdiv _))
      (hspeed _).le hA hH
    refine ⟨s.mass * ((s.charge / s.mass)⁻¹ * r), ?_, ?_⟩
    · refine (hr.const_mul s.mass).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ τ in nhds t, B (x ⟨τ⟩) ≠ 0 :=
        (hfield t).continuousAt.eventually_ne (norm_pos_iff.mp hbpos)
      filter_upwards [hne] with τ hτ
      rw [correctedMagneticMoment, magneticMoment_eq_perpEnergyRatio s hτ]
      field_simp
    · have hr' := hrb.trans (momentRate_bound_le hB₀ hL hVn hb)
      rw [abs_mul, abs_mul, abs_of_pos hm, abs_inv, abs_div, abs_of_pos hm, gyroradius,
        gyrofrequency, abs_div, abs_mul, abs_of_pos hm, abs_of_pos hB₀]
      have hq' : 0 < |s.charge| := abs_pos.mpr hq
      calc _ ≤ s.mass * ((|s.charge| / s.mass)⁻¹ * (26 * (V ^ 4 / (B₀ ^ 2 * L ^ 2)))) := by gcongr
        _ = _ := by field_simp
  choose! r hr hrb using key
  have hmean := (convex_Icc t₁.val t₂.val).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t htI => (hr t htI).hasDerivWithinAt) (fun t htI => hrb t htI)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hmean
  refine hmean.trans_eq ?_
  ring

/-- The adiabatic invariance of the magnetic moment for the Lorentz equation. Under the assumptions
of `abs_correctedMagneticMoment_sub_le` the magnetic moment itself changes in the time `t₂ - t₁` by
at most `(m V² / B₀) (ρ / L) (5 + 26 V (t₂ - t₁) / L)`. -/
lemma IsTrajectory.abs_magneticMoment_sub_le
    (h : s.IsTrajectory (s.lorentzForce 0 (fun _ => B)) x) (hq : s.charge ≠ 0)
    (hB : ContDiff ℝ 2 B) (hdiv : ∀ y, (∇ ⬝ B) y = 0) {B₀ L V : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L)
    {t₁ t₂ : Time} (ht : t₁.val ≤ t₂.val) (hV : ‖∂ₜᵥ x t₁‖ = V)
    (h0 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val → B₀ ≤ ‖B (x t)‖)
    (h1 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val → ‖fderiv ℝ B (x t)‖ ≤ B₀ / L)
    (h2 : ∀ t : Time, t.val ∈ Set.Icc t₁.val t₂.val →
      ‖fderiv ℝ (fderiv ℝ B) (x t)‖ ≤ B₀ / L ^ 2) :
    |s.magneticMoment B (x t₂) (∂ₜᵥ x t₂) - s.magneticMoment B (x t₁) (∂ₜᵥ x t₁)| ≤
      s.mass * V ^ 2 / B₀ * (s.gyroradius B₀ V / L) * (5 + 26 * (V * (t₂.val - t₁.val) / L)) := by
  have hm := s.mass_pos
  have hVn : 0 ≤ V := hV ▸ norm_nonneg _
  have hq' : 0 < |s.charge| := abs_pos.mpr hq
  have hcorr (t : Time) (htI : t.val ∈ Set.Icc t₁.val t₂.val) :
      |s.mass ^ 2 / s.charge * momentCorrection (B (x t)) (fieldDerivative B (x t)) (∂ₜᵥ x t)| ≤
        5 / 2 * (s.mass * V ^ 2 / B₀ * (s.gyroradius B₀ V / L)) := by
    have hb := h0 t htI
    have hbpos : 0 < ‖B (x t)‖ := hB₀.trans_le hb
    have hzB : ‖B (x t)‖⁻¹ ≤ B₀⁻¹ := inv_anti₀ hB₀ hb
    have hA : ‖fieldDerivative B (x t)‖ ≤ B₀ / L := (norm_fieldDerivative_le _ _).trans (h1 t htI)
    have hc := abs_momentCorrection_le (v := ∂ₜᵥ x t) (a := fieldDerivative B (x t))
      (norm_pos_iff.mp hbpos)
    rw [h.norm_velocity_eq_of_magnetic t t₁, hV] at hc
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hm 2), gyroradius, gyrofrequency, abs_div, abs_mul,
      abs_of_pos hm, abs_of_pos hB₀]
    calc _ ≤ s.mass ^ 2 / |s.charge| * (5 / 2 * (V ^ 3 * (B₀ / L) * B₀⁻¹ ^ 3)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = _ := by field_simp
  have h3 := h.abs_correctedMagneticMoment_sub_le hq hB hdiv hB₀ hL ht hV h0 h1 h2
  have h4 := abs_le.mp (hcorr t₁ (Set.left_mem_Icc.mpr ht))
  have h5 := abs_le.mp (hcorr t₂ (Set.right_mem_Icc.mpr ht))
  rw [correctedMagneticMoment, correctedMagneticMoment] at h3
  have h6 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

end ChargedParticle

end ClassicalMechanics
