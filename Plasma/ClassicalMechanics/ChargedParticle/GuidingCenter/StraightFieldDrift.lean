/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.GuidingCenter.AdiabaticMoment
public import Plasma.ClassicalMechanics.ChargedParticle.GuidingCenter.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Plasma.VectorCalculus.TimeDerivative
/-!

# The accuracy of the gradient drift in a straight magnetic field

A bound on the error of the gradient drift.

## i. Overview

In a magnetic field `β(x) b` with a fixed direction `b` the strength `β` does not vary along `b`,
because the field has no divergence. A particle in such a field gyrates about a guiding center that
moves with the constant parallel velocity `u` and the gradient drift
`μ / (q β) b ⨯ ∇β`. The reduced guiding-center equations contain this motion exactly.

This module compares a solution of the reduced equations with a solution of the Lorentz equation
that has the same initial gyrocenter, parallel velocity and magnetic moment. Let the field satisfy
`β ≥ B₀`, `|∇β| ≤ B₀ / L` and `|∇∇β| ≤ B₀ / L²`, let `V` bound the speed of the particle, and let
`ρ = V / |Ω₀|` be the gyroradius in the field `B₀`, with `ρ ≤ L`. Then the distance between the
particle and the guiding center of the reduced equations at time `t` is at most
`4 ρ exp((3 / 2) (ρ / L) (V t / L))`.

The drift velocity is of the order of `(ρ / L) V`. The error therefore remains of the order of the
gyroradius during the time `L² / (ρ V)` in which the drift moves the guiding center by the length
`L`. The proof uses a corrected gyrocenter whose velocity agrees with the drift formula up to terms
of the order of `(ρ / L)² V`.

The curvature of the field lines, variation of the strength along the field and electric fields
are not included.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.derivVec_straight` : The reduced
  equations in a straight
  field have constant parallel velocity and the gradient drift.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.dist_guidingCenter_le` : The distance between the
  particle and the
  guiding center of the reduced equations.

## iii. Table of contents

- A. The corrected gyrocenter
- B. The drift velocity
- C. Comparison of the two motions
- D. The reduced equations in a straight field
- E. The error of the reduced equations

## iv. References

* T. G. Northrop, The Adiabatic Motion of Charged Particles. [ref: northrop_1963]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The corrected gyrocenter

-/

/-- The velocity of the corrected gyrocenter `y + c / Ω + (w ⬝ G) w / (2 Ω³)` of a particle at `y`
with velocity `v`. Here `w` is the perpendicular velocity, `c = v ⨯ b`, and `G` is the gradient of
the gyrofrequency `Ω`. It is the parallel velocity plus the gradient drift plus terms of second
order. -/
private lemma hasDerivAt_correctedGyrocenter {y v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : EuclideanSpace ℝ (Fin 3)} {Ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hb : ‖b‖ = 1) (hΩ : ∀ x, HasFDerivAt Ω (innerSL ℝ (G x)) x)
    (hG : ∀ x, HasFDerivAt G (H x) x) (hGb : ∀ x, ⟪G x, b⟫_ℝ = 0) (h0 : ∀ x, Ω x ≠ 0)
    {t : ℝ} (hy : HasDerivAt y (v t) t) (hv : HasDerivAt v (Ω (y t) • (v t ⨯ₑ₃ b)) t) :
    HasDerivAt (fun t => y t + (Ω (y t))⁻¹ • (v t ⨯ₑ₃ b) +
        (⟪v t - ⟪v t, b⟫_ℝ • b, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • (v t - ⟪v t, b⟫_ℝ • b))
      (⟪v t, b⟫_ℝ • b +
        (‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 / 2) • ((Ω (y t))⁻¹ ^ 2 • (b ⨯ₑ₃ G (y t))) +
        (⟪v t - ⟪v t, b⟫_ℝ • b, H (y t) (v t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3 -
          3 / 2 * ⟪v t - ⟪v t, b⟫_ℝ • b, G (y t)⟫_ℝ ^ 2 * (Ω (y t))⁻¹ ^ 4) •
            (v t - ⟪v t, b⟫_ℝ • b)) t := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hz := h0 (y t)
  have hΩt : HasDerivAt (fun t => Ω (y t)) ⟪G (y t), v t⟫_ℝ t := (hΩ _).comp_hasDerivAt t hy
  have hGt : HasDerivAt (fun t => G (y t)) (H (y t) (v t)) t := (hG _).comp_hasDerivAt t hy
  have hi := hΩt.fun_inv hz
  have hu : HasDerivAt (fun t => ⟪v t, b⟫_ℝ) 0 t := by
    refine (hv.inner ℝ (hasDerivAt_const t b)).congr_deriv ?_
    rw [inner_zero_right, real_inner_smul_left, inner_cross_right_self, mul_zero, add_zero]
  have hw := hv.fun_sub (hu.smul_const b)
  have hc := hasDerivAt_cross hv (hasDerivAt_const t b)
  have hcz : v t ⨯ₑ₃ (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    apply ext_three <;> simp
  rw [cross_smul_left, cross_cross_eq, hbb, hcz, add_zero] at hc
  have hmain := (hy.fun_add (hi.fun_smul hc)).fun_add
    ((((hw.inner ℝ hGt).div_const 2).fun_mul (hi.fun_pow 3)).fun_smul hw)
  refine hmain.congr_deriv ?_
  have hvec : ‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 • (b ⨯ₑ₃ G (y t)) =
      ⟪v t ⨯ₑ₃ b, G (y t)⟫_ℝ • (v t - ⟪v t, b⟫_ℝ • b) -
        ⟪v t - ⟪v t, b⟫_ℝ • b, G (y t)⟫_ℝ • (v t ⨯ₑ₃ b) := by
    have h1 : (v t ⨯ₑ₃ b) ⨯ₑ₃ (v t - ⟪v t, b⟫_ℝ • b) = ‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 • b := by
      rw [cross_cross_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
        real_inner_comm (v t) b]
      module
    rw [← cross_smul_left, ← h1, cross_cross_eq]
  have hvG : ⟪G (y t), v t⟫_ℝ = ⟪v t - ⟪v t, b⟫_ℝ • b, G (y t)⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (G (y t)) b, hGb,
      real_inner_comm (G (y t))]
    ring
  have hmid : (‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 / 2) • ((Ω (y t))⁻¹ ^ 2 • (b ⨯ₑ₃ G (y t))) =
      (1 / 2 * (Ω (y t))⁻¹ ^ 2) • (‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 • (b ⨯ₑ₃ G (y t))) := by
    rw [smul_smul, smul_smul]
    ring_nf
  rw [hmid, hvec, hvG]
  simp only [zero_smul, sub_zero, real_inner_smul_left, one_smul, Nat.reduceSub]
  match_scalars <;> field_simp <;> ring

/-!

## B. The drift velocity

-/

/-- The difference of two inverses. -/
private lemma abs_inv_sub_inv_le {a a' m : ℝ} (hm : 0 < m) (ha : m ≤ |a|) (ha' : m ≤ |a'|) :
    |a⁻¹ - a'⁻¹| ≤ |a - a'| * m⁻¹ ^ 2 := by
  have h1 : a ≠ 0 := abs_pos.mp (hm.trans_le ha)
  have h2 : a' ≠ 0 := abs_pos.mp (hm.trans_le ha')
  have h3 : a⁻¹ - a'⁻¹ = (a' - a) * (a⁻¹ * a'⁻¹) := by field_simp
  rw [h3, abs_mul, abs_sub_comm a' a, abs_mul, abs_inv, abs_inv, pow_two]
  gcongr

/-- The gradient drift divided by `|w|² / 2` at two positions. The second drift is formed with the
gyrofrequency at a third position. -/
private lemma norm_drift_sub_le {Ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {b : EuclideanSpace ℝ (Fin 3)}
    {m L : ℝ} (hb : ‖b‖ = 1) (hm : 0 < m) (hL : 0 < L) (h0 : ∀ x, m ≤ |Ω x|)
    (h1 : ∀ x, ‖G x‖ ≤ m / L) (hΩ : ∀ x y, |Ω x - Ω y| ≤ m / L * ‖x - y‖)
    (hG : ∀ x y, ‖G x - G y‖ ≤ m / L ^ 2 * ‖x - y‖) (x y x₀ X₀ : EuclideanSpace ℝ (Fin 3))
    (hy : Ω y = Ω X₀) :
    ‖(Ω x)⁻¹ ^ 2 • (b ⨯ₑ₃ G x) - ((Ω x₀)⁻¹ * (Ω y)⁻¹) • (b ⨯ₑ₃ G y)‖ ≤
      (3 * ‖x - y‖ + ‖x₀ - X₀‖) / (m * L ^ 2) := by
  have hi (x : EuclideanSpace ℝ (Fin 3)) : |(Ω x)⁻¹| ≤ m⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hm (h0 x)
  have hc (z : EuclideanSpace ℝ (Fin 3)) : ‖b ⨯ₑ₃ z‖ ≤ ‖z‖ := by
    simpa [hb] using norm_cross_le b z
  have hsplit : (Ω x)⁻¹ ^ 2 • (b ⨯ₑ₃ G x) - ((Ω x₀)⁻¹ * (Ω y)⁻¹) • (b ⨯ₑ₃ G y) =
      (Ω x)⁻¹ ^ 2 • (b ⨯ₑ₃ (G x - G y)) +
        (((Ω x)⁻¹ - (Ω y)⁻¹) * ((Ω x)⁻¹ + (Ω y)⁻¹)) • (b ⨯ₑ₃ G y) -
          ((Ω y)⁻¹ * ((Ω x₀)⁻¹ - (Ω y)⁻¹)) • (b ⨯ₑ₃ G y) := by
    have h : b ⨯ₑ₃ (G x - G y) = b ⨯ₑ₃ G x - b ⨯ₑ₃ G y := by
      rw [Space.cross_anticomm, cross_sub_left, neg_sub, Space.cross_anticomm b (G x),
        Space.cross_anticomm b (G y)]
      abel
    rw [h]
    module
  have h3 : |(Ω x)⁻¹ - (Ω y)⁻¹| ≤ m / L * ‖x - y‖ * m⁻¹ ^ 2 :=
    (abs_inv_sub_inv_le hm (h0 x) (h0 y)).trans (by gcongr; exact hΩ x y)
  have h4 : |(Ω x₀)⁻¹ - (Ω y)⁻¹| ≤ m / L * ‖x₀ - X₀‖ * m⁻¹ ^ 2 := by
    rw [hy]
    exact (abs_inv_sub_inv_le hm (h0 _) (h0 _)).trans (by gcongr; exact hΩ _ _)
  have h5 : |(Ω x)⁻¹ + (Ω y)⁻¹| ≤ m⁻¹ + m⁻¹ := (abs_add_le _ _).trans (add_le_add (hi x) (hi y))
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow, abs_mul, abs_mul]
  calc _ ≤ m⁻¹ ^ 2 * (m / L ^ 2 * ‖x - y‖) +
        m / L * ‖x - y‖ * m⁻¹ ^ 2 * (m⁻¹ + m⁻¹) * (m / L) +
          m⁻¹ * (m / L * ‖x₀ - X₀‖ * m⁻¹ ^ 2) * (m / L) := by
        gcongr
        · exact hi x
        · exact (hc _).trans (hG x y)
        · exact (hc _).trans (h1 y)
        · exact hi y
        · exact (hc _).trans (h1 y)
    _ = _ := by field_simp; ring

/-!

## C. Comparison of the two motions

-/

/-- The square of the component of a vector perpendicular to a unit vector. -/
private lemma norm_sub_inner_smul_sq {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, b⟫_ℝ ^ 2 := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
    real_inner_comm v b]
  ring

/-- The component of a vector perpendicular to a unit vector is not larger than the vector. -/
private lemma norm_sub_inner_smul_le {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖v - ⟪v, b⟫_ℝ • b‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_inner_smul_sq hb]
  linarith [sq_nonneg ⟪v, b⟫_ℝ]

/-- A velocity that turns about the fixed direction `b` has a constant component along `b`. -/
private lemma inner_eq_of_gyration {v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : EuclideanSpace ℝ (Fin 3)} {ω : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (ω t • (v t ⨯ₑ₃ b)) t)
    (t t₁ : ℝ) : ⟪v t, b⟫_ℝ = ⟪v t₁, b⟫_ℝ := by
  have h (t : ℝ) : HasDerivAt (fun t => ⟪v t, b⟫_ℝ) 0 t := by
    refine ((hv t).inner ℝ (hasDerivAt_const t b)).congr_deriv ?_
    rw [inner_zero_right, real_inner_smul_left, inner_cross_right_self, mul_zero, add_zero]
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁

/-- A velocity that turns about the fixed direction `b` has a constant magnitude. -/
private lemma norm_eq_of_gyration {v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : EuclideanSpace ℝ (Fin 3)} {ω : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (ω t • (v t ⨯ₑ₃ b)) t)
    (t t₁ : ℝ) : ‖v t‖ = ‖v t₁‖ := by
  have h (t : ℝ) : HasDerivAt (fun t => ‖v t‖ ^ 2) 0 t := by
    refine (hv t).norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm, inner_cross_left_self]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁)

/-- The gyrofrequency is constant on a path whose velocity is a combination of the field direction
`b` and the direction `b ⨯ ∇Ω` of the gradient drift. -/
private lemma gyrofrequency_eq_of_drift {Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : EuclideanSpace ℝ (Fin 3)} {Ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {α β γ : ℝ → ℝ}
    (hΩ : ∀ x, HasFDerivAt Ω (innerSL ℝ (G x)) x) (hGb : ∀ x, ⟪G x, b⟫_ℝ = 0)
    (hY : ∀ t, HasDerivAt Y (α t • b + β t • (γ t • (b ⨯ₑ₃ G (Y t)))) t) (t t₁ : ℝ) :
    Ω (Y t) = Ω (Y t₁) := by
  have h (t : ℝ) : HasDerivAt (fun t => Ω (Y t)) 0 t := by
    refine ((hΩ _).comp_hasDerivAt t (hY t)).congr_deriv ?_
    simp only [innerSL_apply_apply, inner_add_right, real_inner_smul_right, hGb]
    rw [real_inner_comm (b ⨯ₑ₃ G (Y t)) (G (Y t)), inner_cross_right_self]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁

/-- The gyroradius vector of a particle with a speed of at most `V`, where `1 / m` bounds the
inverse gyrofrequency `r`. -/
private lemma norm_gyroradius_vector_le {v b : EuclideanSpace ℝ (Fin 3)} {r m V : ℝ}
    (hb : ‖b‖ = 1) (hv : ‖v‖ ≤ V) (hr : |r| ≤ m⁻¹) : ‖r • (v ⨯ₑ₃ b)‖ ≤ V / m := by
  have h : ‖v ⨯ₑ₃ b‖ ≤ V :=
    (by simpa [hb] using norm_cross_le v b : ‖v ⨯ₑ₃ b‖ ≤ ‖v‖).trans hv
  rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul hr h (norm_nonneg _) ((abs_nonneg _).trans hr)

/-- The second correction of the gyrocenter is at most half the gyroradius `V / m`. Here `w` is the
perpendicular velocity, `g` the gradient of the gyrofrequency and `r` the inverse
gyrofrequency. -/
private lemma norm_second_correction_le {w g : EuclideanSpace ℝ (Fin 3)} {r m L V : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hV : 0 < V) (hw : ‖w‖ ≤ V) (hg : ‖g‖ ≤ m / L) (hr : |r| ≤ m⁻¹)
    (hρ : V / m ≤ L) : ‖(⟪w, g⟫_ℝ / 2 * r ^ 3) • w‖ ≤ 1 / 2 * (V / m) := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_two, abs_pow]
  calc _ ≤ V * (m / L) / 2 * m⁻¹ ^ 3 * V := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hw hg (norm_nonneg _) hV.le)
    _ = 1 / 2 * (V / m) * (V / m / L) := by field_simp
    _ ≤ 1 / 2 * (V / m) * 1 := by
        gcongr
        exact (div_le_one hL).mpr hρ
    _ = _ := mul_one _

/-- The coefficient of the perpendicular velocity `w` in the velocity of the corrected gyrocenter
is of second order. The vector `g` is the gradient of the gyrofrequency, `g'` is the change of this
gradient per unit of time, and `r` is the inverse gyrofrequency. -/
private lemma abs_second_order_coefficient_le {w g g' : EuclideanSpace ℝ (Fin 3)} {r m L V : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hV : 0 < V) (hw : ‖w‖ ≤ V) (hg : ‖g‖ ≤ m / L)
    (hg' : ‖g'‖ ≤ m / L ^ 2 * V) (hr : |r| ≤ m⁻¹) :
    |⟪w, g'⟫_ℝ / 2 * r ^ 3 - 3 / 2 * ⟪w, g⟫_ℝ ^ 2 * r ^ 4| ≤
      V * (m / L ^ 2 * V) / 2 * m⁻¹ ^ 3 + 3 / 2 * (V * (m / L)) ^ 2 * m⁻¹ ^ 4 := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_div, abs_two, abs_pow]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hw hg' (norm_nonneg _) hV.le)
  · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hw hg (norm_nonneg _) hV.le)

/-- The difference between the velocity of the corrected gyrocenter of a particle at `x` and the
velocity of a guiding center at `X`, with the same parallel velocity `p` and the same perpendicular
speed `|w|`. The two motions start at `x₀` and `X₀`, and the distance of `x` and `X` is at most the
distance `d` of the corrected gyrocenter from the guiding center plus `(3 / 2) V / m`. -/
private lemma norm_velocity_sub_le {Ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {b p v w x X x₀ X₀ : EuclideanSpace ℝ (Fin 3)} {m L V d : ℝ} (hb : ‖b‖ = 1)
    (hΩ : ∀ x, HasFDerivAt Ω (innerSL ℝ (G x)) x) (hG : ∀ x, HasFDerivAt G (H x) x)
    (hm : 0 < m) (hL : 0 < L) (hV : 0 < V) (h0 : ∀ x, m ≤ |Ω x|) (h1 : ∀ x, ‖G x‖ ≤ m / L)
    (h2 : ∀ x, ‖H x‖ ≤ m / L ^ 2) (hX : Ω X = Ω X₀) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V)
    (hd : ‖x - X‖ ≤ d + 3 / 2 * (V / m)) (hd₀ : ‖x₀ - X₀‖ ≤ V / m) :
    ‖(p + (‖w‖ ^ 2 / 2) • ((Ω x)⁻¹ ^ 2 • (b ⨯ₑ₃ G x)) + (⟪w, H x v⟫_ℝ / 2 * (Ω x)⁻¹ ^ 3 -
        3 / 2 * ⟪w, G x⟫_ℝ ^ 2 * (Ω x)⁻¹ ^ 4) • w) -
      (p + (‖w‖ ^ 2 / 2) • (((Ω x₀)⁻¹ * (Ω X)⁻¹) • (b ⨯ₑ₃ G X)))‖ ≤
      3 / 2 * (V / m / L) * (V / L) * d + 19 / 4 * (V / m / L) * (V / L) * (V / m) := by
  -- Lipschitz bounds for the gyrofrequency and its gradient
  have hΩL (x y : EuclideanSpace ℝ (Fin 3)) : |Ω x - Ω y| ≤ m / L * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hΩ x).hasFDerivWithinAt) (fun x _ => by rw [innerSL_apply_norm]; exact h1 x)
      (Set.mem_univ y) (Set.mem_univ x)
  have hGL (x y : EuclideanSpace ℝ (Fin 3)) : ‖G x - G y‖ ≤ m / L ^ 2 * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hG x).hasFDerivWithinAt) (fun x _ => h2 x) (Set.mem_univ y) (Set.mem_univ x)
  have h5 := norm_drift_sub_le hb hm hL h0 h1 hΩL hGL x X x₀ X₀ hX
  have hcoef := abs_second_order_coefficient_le (r := (Ω x)⁻¹) hm hL hV hw (h1 x)
    (((H x).le_opNorm v).trans (mul_le_mul (h2 x) hv (norm_nonneg _) (by positivity)))
    (by rw [abs_inv]; exact inv_anti₀ hm (h0 x))
  rw [add_sub_right_comm, add_sub_add_left_eq_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖w‖ ^ 2 / 2)]
  calc _ ≤ V ^ 2 / 2 * ((3 * (d + 3 / 2 * (V / m)) + V / m) / (m * L ^ 2)) +
        (V * (m / L ^ 2 * V) / 2 * m⁻¹ ^ 3 + 3 / 2 * (V * (m / L)) ^ 2 * m⁻¹ ^ 4) * V := by
        gcongr
        exact h5.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The bound from Gronwall's inequality for the distance of the corrected gyrocenter from the
guiding center during the time `τ`, with the distance of at most `(3 / 2) ρ` of the particle from
its corrected gyrocenter added. -/
private lemma gronwallBound_add_le {ρ V L τ : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (hL : 0 < L)
    (hτ : 0 ≤ τ) : gronwallBound (1 / 2 * ρ) (3 / 2 * (ρ / L) * (V / L))
      (19 / 4 * (ρ / L) * (V / L) * ρ) τ + 3 / 2 * ρ ≤
        4 * ρ * Real.exp (3 / 2 * (ρ / L) * (V * τ / L)) := by
  have hexp : 3 / 2 * (ρ / L) * (V / L) * τ = 3 / 2 * (ρ / L) * (V * τ / L) := by ring
  have hquot : 19 / 4 * (ρ / L) * (V / L) * ρ / (3 / 2 * (ρ / L) * (V / L)) = 19 / 6 * ρ := by
    field_simp
    norm_num
  have hE := Real.one_le_exp (x := 3 / 2 * (ρ / L) * (V * τ / L)) (by positivity)
  rw [gronwallBound_of_K_ne_0 (by positivity)]
  simp only [hexp, hquot]
  nlinarith [mul_le_mul_of_nonneg_left hE hρ.le]

/-- The comparison of the two motions for position vectors. -/
private lemma norm_position_sub_le {y v Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : EuclideanSpace ℝ (Fin 3)} {Ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {m L V t₁ t₂ : ℝ} (hb : ‖b‖ = 1) (hΩ : ∀ x, HasFDerivAt Ω (innerSL ℝ (G x)) x)
    (hG : ∀ x, HasFDerivAt G (H x) x) (hGb : ∀ x, ⟪G x, b⟫_ℝ = 0) (hm : 0 < m) (hL : 0 < L)
    (h0 : ∀ x, m ≤ |Ω x|) (h1 : ∀ x, ‖G x‖ ≤ m / L) (h2 : ∀ x, ‖H x‖ ≤ m / L ^ 2)
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (Ω (y t) • (v t ⨯ₑ₃ b)) t)
    (hV : 0 < V) (hvV : ‖v t₁‖ ≤ V) (hρ : V / m ≤ L)
    (hY : ∀ t, HasDerivAt Y (⟪v t₁, b⟫_ℝ • b + (‖v t₁ - ⟪v t₁, b⟫_ℝ • b‖ ^ 2 / 2) •
      (((Ω (y t₁))⁻¹ * (Ω (Y t))⁻¹) • (b ⨯ₑ₃ G (Y t)))) t)
    (hY0 : Y t₁ = y t₁ + (Ω (y t₁))⁻¹ • (v t₁ ⨯ₑ₃ b)) (ht : t₁ ≤ t₂) :
    ‖y t₂ - Y t₂‖ ≤ 4 * (V / m) * Real.exp (3 / 2 * (V / m / L) * (V * (t₂ - t₁) / L)) := by
  have hne (x : EuclideanSpace ℝ (Fin 3)) : Ω x ≠ 0 := abs_pos.mp (hm.trans_le (h0 x))
  have hi (x : EuclideanSpace ℝ (Fin 3)) : |(Ω x)⁻¹| ≤ m⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hm (h0 x)
  -- Constants of the two motions.
  have hu (t : ℝ) : ⟪v t, b⟫_ℝ = ⟪v t₁, b⟫_ℝ := inner_eq_of_gyration hv t t₁
  have hwn (t : ℝ) : ‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 = ‖v t₁ - ⟪v t₁, b⟫_ℝ • b‖ ^ 2 := by
    rw [norm_sub_inner_smul_sq hb, norm_sub_inner_smul_sq hb, norm_eq_of_gyration hv t t₁, hu]
  have hvV' (t : ℝ) : ‖v t‖ ≤ V := (norm_eq_of_gyration hv t t₁).trans_le hvV
  have hwV (t : ℝ) : ‖v t - ⟪v t, b⟫_ℝ • b‖ ≤ V := (norm_sub_inner_smul_le hb _).trans (hvV' t)
  have hY' (t : ℝ) : HasDerivAt Y (⟪v t, b⟫_ℝ • b + (‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 / 2) •
      (((Ω (y t₁))⁻¹ * (Ω (Y t))⁻¹) • (b ⨯ₑ₃ G (Y t)))) t := by
    rw [hwn, hu]
    exact hY t
  -- The size of the gyroradius vector and of the second correction.
  have hgyr (t : ℝ) : ‖(Ω (y t))⁻¹ • (v t ⨯ₑ₃ b)‖ ≤ V / m :=
    norm_gyroradius_vector_le hb (hvV' t) (hi _)
  have hsec (t : ℝ) := norm_second_correction_le hm hL hV (hwV t) (h1 (y t)) (hi (y t)) hρ
  -- The corrected gyrocenter.
  set Z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => y t + (Ω (y t))⁻¹ • (v t ⨯ₑ₃ b) +
    (⟪v t - ⟪v t, b⟫_ℝ • b, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • (v t - ⟪v t, b⟫_ℝ • b) with hZ
  have hyZ (t : ℝ) : ‖y t - Z t‖ ≤ 3 / 2 * (V / m) := by
    simp only [hZ]
    rw [add_assoc, sub_add_cancel_left, norm_neg]
    linarith [norm_add_le_of_le (hgyr t) (hsec t)]
  have hx0 : ‖y t₁ - Y t₁‖ ≤ V / m := by
    rw [hY0, sub_add_cancel_left, norm_neg]
    exact hgyr t₁
  have hstart : ‖Z t₁ - Y t₁‖ ≤ 1 / 2 * (V / m) := by
    simp only [hZ, hY0, add_sub_cancel_left]
    exact hsec t₁
  -- Gronwall's inequality for the distance from the guiding center.
  have hd (t : ℝ) := (hasDerivAt_correctedGyrocenter hb hΩ hG hGb hne (hy t) (hv t)).fun_sub (hY' t)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (a := t₁) (b := t₂)
    (f := fun t => Z t - Y t)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    hstart (fun t _ => norm_velocity_sub_le hb hΩ hG hm hL hV h0 h1 h2
      (gyrofrequency_eq_of_drift hΩ hGb hY t t₁) (hvV' t) (hwV t)
      ((norm_sub_le_norm_sub_add_norm_sub _ (Z t) _).trans (by linarith [hyZ t])) hx0)
    t₂ (Set.right_mem_Icc.mpr ht)
  refine le_trans ?_ (gronwallBound_add_le (by positivity) hV hL (sub_nonneg.mpr ht))
  linarith [norm_sub_le_norm_sub_add_norm_sub (y t₂) (Z t₂) (Y t₂), hyZ t₂]

/-!

## D. The reduced equations in a straight field

-/

namespace ChargedParticle

variable {s : ChargedParticle} {β : Space → ℝ} {b : EuclideanSpace ℝ (Fin 3)}
  {A : Space → EuclideanSpace ℝ (Fin 3)} {X : Time → Space} {u μ θ : Time → ℝ}

/-- The reduced guiding-center equations in the static magnetic field `β(x) b` with constant unit
vector `b` and no electric field. The velocity is the parallel velocity plus the gradient drift
`μ / (q β) b ⨯ ∇β`, and the parallel velocity is constant. -/
lemma IsGuidingCenterMotion.derivVec_straight
    (h : s.IsGuidingCenterMotion (fun _ _ => 0) (fun _ => A) (fun _ _ => b) (fun _ => β) X u μ θ)
    (hq : s.charge ≠ 0) (hA : Differentiable ℝ A) (hβ : Differentiable ℝ β) (hb : ‖b‖ = 1)
    (hAβ : ∀ x, (∇ ⨯ A) x = β x • b) (hβb : ∀ x, ⟪∇ β x, b⟫_ℝ = 0) (h0 : ∀ x, β x ≠ 0)
    (t : Time) :
    ∂ₜᵥ X t = u t • b + (μ t / (s.charge * β (X t))) • (b ⨯ₑ₃ ∇ β (X t)) ∧ ∂ₜ u t = 0 := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hM : s.modifiedMagneticField (fun _ => A) (fun _ _ => b) t (X t) (u t) = β (X t) • b := by
    rw [modifiedMagneticField, magneticFieldOfPotential, hAβ, curl_const]
    simp
  have hct (c : EuclideanSpace ℝ (Fin 3)) : ∂ₜ (fun _ : Time => c) t = 0 := by simp [Time.deriv_eq]
  have hg0 : ∇ (fun _ : Space => (0 : ℝ)) = 0 := grad_const
  have hE : s.modifiedElectricField (fun _ _ => 0) (fun _ => A) (fun _ _ => b) (fun _ => β) t (X t)
      (u t) (μ t) = -((μ t / s.charge) • ∇ β (X t)) := by
    rw [modifiedElectricField, electricFieldOfPotentials, hct, hct, hg0]
    simp
  have hBb : ⟪b, β (X t) • b⟫_ℝ = β (X t) := by rw [real_inner_smul_right, hbb, mul_one]
  obtain ⟨h1, h2⟩ := h.velocity_eq hq (differentiable_const _) (hA.comp differentiable_snd)
    (differentiable_const _) (hβ.comp differentiable_snd) (t := t) hb (by rw [hM, hBb]; exact h0 _)
  rw [hM, hE, hBb] at h1 h2
  constructor
  · have hz := h0 (X t)
    rw [h1, ← smul_neg, cross_smul_left, Space.cross_anticomm b,
      show (-∇ β (X t)) ⨯ₑ₃ b = -(∇ β (X t) ⨯ₑ₃ b) by
        rw [← neg_one_smul ℝ (∇ β (X t)), cross_smul_left, neg_one_smul]]
    match_scalars <;> field_simp
  · rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right, hβb] at h2
    have h3 : s.mass * ∂ₜ u t = 0 := by rw [h2]; simp
    exact (mul_eq_zero.mp h3).resolve_left s.mass_ne_zero

/-!

## E. The error of the reduced equations

-/

/-- The gyroradius in terms of the charge per unit of mass. -/
private lemma gyroradius_eq_div_abs_mul {B : ℝ} (hB : 0 < B) (V : ℝ) :
    s.gyroradius B V = V / (|s.charge / s.mass| * B) := by
  rw [gyroradius, gyrofrequency, abs_div, abs_div, abs_mul, abs_of_pos hB]
  ring_nf

/-- The point in space with a given position vector, as a continuous linear map. -/
private noncomputable def spaceOfVector : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space :=
  (Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The points of a path are given by their position vectors. -/
private lemma spaceOfVector_positionCurve (z : Time → Space) (t : ℝ) :
    spaceOfVector (positionCurve z t) = z ⟨t⟩ :=
  basis_repr_symm_positionCurve z t

/-- The gyrofrequency `k β` as a function of the position vector has the gradient `k ∇β`. -/
private lemma hasFDerivAt_const_mul_spaceOfVector (hβ : Differentiable ℝ β) (k : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun z => k * β (spaceOfVector z))
      (innerSL ℝ (k • ∇ β (spaceOfVector z))) z := by
  refine (((hβ (spaceOfVector z)).hasFDerivAt.comp z
    spaceOfVector.hasFDerivAt).const_mul k).congr_fderiv ?_
  ext w
  have h4 : fderiv ℝ β (spaceOfVector z) (Space.basis.repr.symm w) =
      ⟪∇ β (spaceOfVector z), w⟫_ℝ := by
    rw [← grad_inner_repr_eq, LinearIsometryEquiv.apply_symm_apply]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [← h4]
  rfl

/-- The composition with the map from position vectors to points does not increase the norm of a
linear map. -/
private lemma norm_comp_spaceOfVector_le (f : Space →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ‖f.comp spaceOfVector‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have h : ‖spaceOfVector w‖ = ‖w‖ := (Space.basis (d := 3)).repr.symm.norm_map w
  rw [ContinuousLinearMap.comp_apply, ← h]
  exact f.le_opNorm _

/-- The magnetic moment `m |w|² / (2 β)` in a field of strength `β > 0` in the direction of the
unit vector `b`, where `w` is the velocity perpendicular to `b`. -/
private lemma magneticMoment_smul_direction (hb : ‖b‖ = 1) {x : Space} (hβ : 0 < β x)
    (v : EuclideanSpace ℝ (Fin 3)) : s.magneticMoment (fun y => β y • b) x v =
      s.mass * ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 / (2 * β x) := by
  have hn : ‖β x • b‖ = β x := by rw [norm_smul, hb, mul_one, Real.norm_of_nonneg hβ.le]
  rw [magneticMoment, hn, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, norm_cross_of_norm_eq_one hb]

/-- The velocity of the guiding center in a straight field in terms of the initial position `x₀`
and velocity `v₀` of the particle. The magnetic moment of the guiding center is that of the
particle, and the gyrofrequency is `k β` with `k = q / m`. -/
private lemma IsGuidingCenterMotion.hasDerivAt_positionCurve_straight
    (hX : s.IsGuidingCenterMotion (fun _ _ => 0) (fun _ => A) (fun _ _ => b) (fun _ => β) X u μ θ)
    (hq : s.charge ≠ 0) (hA : Differentiable ℝ A) (hβ : Differentiable ℝ β) (hb : ‖b‖ = 1)
    (hAβ : ∀ y, (∇ ⨯ A) y = β y • b) (hβb : ∀ y, ⟪∇ β y, b⟫_ℝ = 0) (hβ0 : ∀ y, 0 < β y)
    {t₁ : Time} {x₀ : Space} {v₀ : EuclideanSpace ℝ (Fin 3)} (hu0 : u t₁ = ⟪v₀, b⟫_ℝ)
    (hμ0 : μ t₁ = s.magneticMoment (fun y => β y • b) x₀ v₀) (t : ℝ) :
    HasDerivAt (positionCurve X) (⟪v₀, b⟫_ℝ • b + (‖v₀ - ⟪v₀, b⟫_ℝ • b‖ ^ 2 / 2) •
      (((s.charge / s.mass * β x₀)⁻¹ * (s.charge / s.mass * β (X ⟨t⟩))⁻¹) •
        (b ⨯ₑ₃ ((s.charge / s.mass) • ∇ β (X ⟨t⟩))))) t := by
  have hd (t : Time) := hX.derivVec_straight hq hA hβ hb hAβ hβb (fun y => (hβ0 y).ne') t
  have huc : u ⟨t⟩ = u t₁ :=
    Time.eq_of_deriv_eq_zero hX.differentiable_velocity (fun t => (hd t).2) _ t₁
  refine (hasDerivAt_positionCurve hX.differentiable_position t).congr_deriv ?_
  rw [(hd ⟨t⟩).1, huc, hX.magneticMoment_eq hq ⟨t⟩ t₁, hu0, hμ0,
    magneticMoment_smul_direction hb (hβ0 x₀), cross_smul_right, smul_smul, smul_smul]
  congr 2
  have h3 := (hβ0 x₀).ne'
  have h4 := (hβ0 (X ⟨t⟩)).ne'
  have h5 := s.mass_pos.ne'
  field_simp

/-- The position vector of the gyrocenter is the position vector of the particle plus the
gyroradius vector. -/
private lemma basis_repr_gyrocenter (B : ℝ) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    Space.basis.repr (s.gyrocenter b B x v) =
      Space.basis.repr x + (s.charge / s.mass * B)⁻¹ • (v ⨯ₑ₃ b) := by
  rw [gyrocenter, gyrofrequency, div_mul_eq_mul_div]
  ext i
  simp [Space.basis_repr_apply]
  ring

/-- The accuracy of the reduced guiding-center equations in a static magnetic field `β(x) b` with
straight field lines. The particle `x` obeys the Lorentz equation with a speed of at most `V`. The
guiding center `X` obeys the reduced equations and starts at time `t₁` at the gyrocenter of the
particle with the parallel velocity and the magnetic moment of the particle. At each later time
`t₂` their distance is at most `4 ρ exp((3 / 2) (ρ / L) (V (t₂ - t₁) / L))`, where `ρ` is the
gyroradius of a particle of speed `V` in the field `B₀`. -/
lemma IsTrajectory.dist_guidingCenter_le {x : Time → Space} {B₀ L V : ℝ} {t₁ t₂ : Time}
    (hx : s.IsTrajectory (s.lorentzForce 0 (fun _ y => β y • b)) x)
    (hX : s.IsGuidingCenterMotion (fun _ _ => 0) (fun _ => A) (fun _ _ => b) (fun _ => β) X u μ θ)
    (hq : s.charge ≠ 0) (hA : Differentiable ℝ A) (hβ : ContDiff ℝ 2 β) (hb : ‖b‖ = 1)
    (hAβ : ∀ y, (∇ ⨯ A) y = β y • b) (hβb : ∀ y, ⟪∇ β y, b⟫_ℝ = 0) (hB₀ : 0 < B₀) (hL : 0 < L)
    (h0 : ∀ y, B₀ ≤ β y) (h1 : ∀ y, ‖∇ β y‖ ≤ B₀ / L)
    (h2 : ∀ y, ‖fderiv ℝ (∇ β) y‖ ≤ B₀ / L ^ 2) (hV : 0 < V) (hvV : ‖∂ₜᵥ x t₁‖ ≤ V)
    (hρ : s.gyroradius B₀ V ≤ L) (hX0 : X t₁ = s.gyrocenter b (β (x t₁)) (x t₁) (∂ₜᵥ x t₁))
    (hu0 : u t₁ = ⟪∂ₜᵥ x t₁, b⟫_ℝ)
    (hμ0 : μ t₁ = s.magneticMoment (fun y => β y • b) (x t₁) (∂ₜᵥ x t₁))
    (ht : t₁.val ≤ t₂.val) :
    dist (x t₂) (X t₂) ≤ 4 * s.gyroradius B₀ V *
      Real.exp (3 / 2 * (s.gyroradius B₀ V / L) * (V * (t₂.val - t₁.val) / L)) := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have hβpos (y : Space) : 0 < β y := hB₀.trans_le (h0 y)
  have hgd : Differentiable ℝ (∇ β) :=
    (contDiff_grad (n := 1) (by exact_mod_cast hβ)).differentiable (by norm_num)
  have hgyr := s.gyroradius_eq_div_abs_mul hB₀ V
  set k := s.charge / s.mass with hk
  have hk0 : 0 < |k| := abs_pos.mpr (div_ne_zero hq s.mass_pos.ne')
  have hcore := norm_position_sub_le (y := positionCurve x) (v := fun τ => ∂ₜᵥ x ⟨τ⟩)
    (Y := positionCurve X) (b := b) (Ω := fun z => k * β (spaceOfVector z))
    (G := fun z => k • ∇ β (spaceOfVector z))
    (H := fun z => k • (fderiv ℝ (∇ β) (spaceOfVector z)).comp spaceOfVector)
    (m := |k| * B₀) (L := L) (V := V) (t₁ := t₁.val) (t₂ := t₂.val) hb
    (hasFDerivAt_const_mul_spaceOfVector hβd k)
    (fun z => ((hgd _).hasFDerivAt.comp z spaceOfVector.hasFDerivAt).const_smul k)
    (fun z => by rw [real_inner_smul_left, hβb, mul_zero]) (by positivity) hL ?_ ?_ ?_
    (fun t => hasDerivAt_positionCurve hx.differentiable_position t) ?_ hV hvV
    (by rw [← hgyr]; exact hρ) ?_ ?_ ht
  · rw [← hgyr] at hcore
    rw [dist_eq_norm, ← (Space.basis (d := 3)).repr.norm_map, map_sub]
    exact hcore
  · intro z
    rw [abs_mul, abs_of_pos (hβpos _)]
    exact mul_le_mul_of_nonneg_left (h0 _) hk0.le
  · intro z
    rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1 _) hk0.le
  · intro z
    rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_comp_spaceOfVector_le _).trans (h2 _)) hk0.le
  · intro t
    refine (hx.hasDerivAt_velocityCurve t).congr_deriv ?_
    rw [spaceOfVector_positionCurve, cross_smul_right, smul_smul]
  · intro t
    rw [spaceOfVector_positionCurve, spaceOfVector_positionCurve]
    exact hX.hasDerivAt_positionCurve_straight hq hA hβd hb hAβ hβb hβpos hu0 hμ0 t
  · rw [spaceOfVector_positionCurve]
    exact (congrArg Space.basis.repr hX0).trans (basis_repr_gyrocenter _ _ _)

end ChargedParticle

end ClassicalMechanics
