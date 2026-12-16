/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ParticleMotion.AdiabaticMoment
public import Plasma.ParticleMotion.GuidingCenter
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

- `Plasma.Species.IsGuidingCenterMotion.derivVec_straight` : The reduced equations in a straight
  field have constant parallel velocity and the gradient drift.
- `Plasma.Species.IsTrajectory.dist_guidingCenter_le` : The distance between the particle and the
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

namespace Plasma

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
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hne (x : EuclideanSpace ℝ (Fin 3)) : Ω x ≠ 0 := abs_pos.mp (hm.trans_le (h0 x))
  -- Constants of the two motions.
  have hu (t : ℝ) : ⟪v t, b⟫_ℝ = ⟪v t₁, b⟫_ℝ := by
    have h (t : ℝ) : HasDerivAt (fun t => ⟪v t, b⟫_ℝ) 0 t := by
      refine ((hv t).inner ℝ (hasDerivAt_const t b)).congr_deriv ?_
      rw [inner_zero_right, real_inner_smul_left, inner_cross_right_self, mul_zero, add_zero]
    exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁
  have hvn (t : ℝ) : ‖v t‖ ^ 2 = ‖v t₁‖ ^ 2 := by
    have h (t : ℝ) : HasDerivAt (fun t => ‖v t‖ ^ 2) 0 t := by
      refine (hv t).norm_sq.congr_deriv ?_
      rw [real_inner_smul_right, real_inner_comm, inner_cross_left_self]
      ring
    exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁
  have hwsq (t : ℝ) : ‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 = ‖v t‖ ^ 2 - ⟪v t, b⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
      real_inner_comm (v t) b]
    ring
  have hwn (t : ℝ) : ‖v t - ⟪v t, b⟫_ℝ • b‖ ^ 2 = ‖v t₁ - ⟪v t₁, b⟫_ℝ • b‖ ^ 2 := by
    rw [hwsq, hwsq, hvn, hu]
  have hvV' (t : ℝ) : ‖v t‖ ≤ V :=
    (((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hvn t)).trans_le hvV)
  have hwV (t : ℝ) : ‖v t - ⟪v t, b⟫_ℝ • b‖ ≤ V := by
    refine le_trans ?_ (hvV' t)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hwsq]
    linarith [sq_nonneg ⟪v t, b⟫_ℝ]
  have hΩY (t : ℝ) : Ω (Y t) = Ω (Y t₁) := by
    have h (t : ℝ) : HasDerivAt (fun t => Ω (Y t)) 0 t := by
      refine ((hΩ _).comp_hasDerivAt t (hY t)).congr_deriv ?_
      simp only [innerSL_apply_apply, inner_add_right, real_inner_smul_right, hGb]
      rw [real_inner_comm (b ⨯ₑ₃ G (Y t)) (G (Y t)), inner_cross_right_self]
      ring
    exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t₁
  -- Lipschitz bounds for the gyrofrequency and its gradient.
  have hΩL (x y : EuclideanSpace ℝ (Fin 3)) : |Ω x - Ω y| ≤ m / L * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hΩ x).hasFDerivWithinAt) (fun x _ => by rw [innerSL_apply_norm]; exact h1 x)
      (Set.mem_univ y) (Set.mem_univ x)
  have hGL (x y : EuclideanSpace ℝ (Fin 3)) : ‖G x - G y‖ ≤ m / L ^ 2 * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hG x).hasFDerivWithinAt) (fun x _ => h2 x) (Set.mem_univ y) (Set.mem_univ x)
  have hi (x : EuclideanSpace ℝ (Fin 3)) : |(Ω x)⁻¹| ≤ m⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hm (h0 x)
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => v t - ⟪v t, b⟫_ℝ • b with hW
  -- The size of the gyroradius vector and of the second correction.
  have hgyr (t : ℝ) : ‖(Ω (y t))⁻¹ • (v t ⨯ₑ₃ b)‖ ≤ V / m := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
    gcongr
    · exact hi _
    · exact (by simpa [hb] using norm_cross_le (v t) b : ‖v t ⨯ₑ₃ b‖ ≤ ‖v t‖).trans (hvV' t)
  have hsec (t : ℝ) :
      ‖(⟪W t, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • W t‖ ≤ 1 / 2 * (V / m) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_two, abs_pow]
    calc _ ≤ V * (m / L) / 2 * m⁻¹ ^ 3 * V := by
          gcongr
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hwV t) (h1 _) (norm_nonneg _) hV.le)
          · exact hi _
          · exact hwV t
      _ = 1 / 2 * (V / m) * (V / m / L) := by field_simp
      _ ≤ 1 / 2 * (V / m) * 1 := by
          gcongr
          exact (div_le_one hL).mpr hρ
      _ = _ := mul_one _
  set Z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => y t + (Ω (y t))⁻¹ • (v t ⨯ₑ₃ b) +
    (⟪W t, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • W t with hZ
  have hyZ (t : ℝ) : ‖y t - Z t‖ ≤ 3 / 2 * (V / m) := by
    have h : y t - Z t = -((Ω (y t))⁻¹ • (v t ⨯ₑ₃ b) +
        (⟪W t, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • W t) := by
      simp only [hZ]
      abel
    rw [h, norm_neg]
    linarith [norm_add_le ((Ω (y t))⁻¹ • (v t ⨯ₑ₃ b))
      ((⟪W t, G (y t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3) • W t), hgyr t, hsec t]
  have hx0 : ‖y t₁ - Y t₁‖ ≤ V / m := by
    rw [hY0, sub_add_cancel_left, norm_neg]
    exact hgyr t₁
  -- The difference of the velocities.
  have hd (t : ℝ) := (hasDerivAt_correctedGyrocenter hb hΩ hG hGb hne (hy t) (hv t)).fun_sub (hY t)
  have hbound (t : ℝ) : ‖(⟪v t, b⟫_ℝ • b + (‖W t‖ ^ 2 / 2) • ((Ω (y t))⁻¹ ^ 2 • (b ⨯ₑ₃ G (y t))) +
      (⟪W t, H (y t) (v t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3 -
        3 / 2 * ⟪W t, G (y t)⟫_ℝ ^ 2 * (Ω (y t))⁻¹ ^ 4) • W t) -
      (⟪v t₁, b⟫_ℝ • b + (‖W t₁‖ ^ 2 / 2) •
        (((Ω (y t₁))⁻¹ * (Ω (Y t))⁻¹) • (b ⨯ₑ₃ G (Y t))))‖ ≤
      3 / 2 * (V / m / L) * (V / L) * ‖Z t - Y t‖ +
        19 / 4 * (V / m / L) * (V / L) * (V / m) := by
    have h3 : (⟪v t, b⟫_ℝ • b + (‖W t‖ ^ 2 / 2) • ((Ω (y t))⁻¹ ^ 2 • (b ⨯ₑ₃ G (y t))) +
        (⟪W t, H (y t) (v t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3 -
          3 / 2 * ⟪W t, G (y t)⟫_ℝ ^ 2 * (Ω (y t))⁻¹ ^ 4) • W t) -
        (⟪v t₁, b⟫_ℝ • b + (‖W t₁‖ ^ 2 / 2) •
          (((Ω (y t₁))⁻¹ * (Ω (Y t))⁻¹) • (b ⨯ₑ₃ G (Y t)))) =
        (‖W t₁‖ ^ 2 / 2) • ((Ω (y t))⁻¹ ^ 2 • (b ⨯ₑ₃ G (y t)) -
          ((Ω (y t₁))⁻¹ * (Ω (Y t))⁻¹) • (b ⨯ₑ₃ G (Y t))) +
        (⟪W t, H (y t) (v t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3 -
          3 / 2 * ⟪W t, G (y t)⟫_ℝ ^ 2 * (Ω (y t))⁻¹ ^ 4) • W t := by
      have h4 : ‖W t‖ ^ 2 = ‖W t₁‖ ^ 2 := hwn t
      rw [hu t, h4]
      module
    have h5 := norm_drift_sub_le hb hm hL h0 h1 hΩL hGL (y t) (Y t) (y t₁) (Y t₁) (hΩY t)
    have h6 : ‖y t - Y t‖ ≤ ‖Z t - Y t‖ + 3 / 2 * (V / m) := by
      have := norm_add_le (y t - Z t) (Z t - Y t)
      rw [sub_add_sub_cancel] at this
      linarith [hyZ t]
    have hcoef : |⟪W t, H (y t) (v t)⟫_ℝ / 2 * (Ω (y t))⁻¹ ^ 3 -
        3 / 2 * ⟪W t, G (y t)⟫_ℝ ^ 2 * (Ω (y t))⁻¹ ^ 4| ≤
          V * (m / L ^ 2 * V) / 2 * m⁻¹ ^ 3 + 3 / 2 * (V * (m / L)) ^ 2 * m⁻¹ ^ 4 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_two, abs_pow]
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hwV t)
            (((H (y t)).le_opNorm _).trans (mul_le_mul (h2 _) (hvV' t) (norm_nonneg _)
              (by positivity))) (norm_nonneg _) hV.le)
        · exact hi _
      · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hwV t) (h1 _) (norm_nonneg _) hV.le)
        · exact hi _
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖W t₁‖ ^ 2 / 2)]
    calc _ ≤ V ^ 2 / 2 * ((3 * (‖Z t - Y t‖ + 3 / 2 * (V / m)) + V / m) / (m * L ^ 2)) +
          (V * (m / L ^ 2 * V) / 2 * m⁻¹ ^ 3 + 3 / 2 * (V * (m / L)) ^ 2 * m⁻¹ ^ 4) * V := by
          gcongr
          · exact hwV t₁
          · exact h5.trans (by gcongr)
          · exact hwV t
      _ = _ := by field_simp; ring
  have hK : 3 / 2 * (V / m / L) * (V / L) ≠ 0 := by positivity
  have hstart : ‖Z t₁ - Y t₁‖ ≤ 1 / 2 * (V / m) := by
    have h : Z t₁ - Y t₁ = (⟪W t₁, G (y t₁)⟫_ℝ / 2 * (Ω (y t₁))⁻¹ ^ 3) • W t₁ := by
      simp only [hZ, hY0]
      abel
    rw [h]
    exact hsec t₁
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (a := t₁) (b := t₂)
    (f := fun t => Z t - Y t)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    hstart (fun t _ => hbound t) t₂ (Set.right_mem_Icc.mpr ht)
  rw [gronwallBound_of_K_ne_0 hK] at hgr
  have hexp : 3 / 2 * (V / m / L) * (V / L) * (t₂ - t₁) =
      3 / 2 * (V / m / L) * (V * (t₂ - t₁) / L) := by ring
  have hquot : 19 / 4 * (V / m / L) * (V / L) * (V / m) / (3 / 2 * (V / m / L) * (V / L)) =
      19 / 6 * (V / m) := by
    field_simp
    norm_num
  simp only [hexp, hquot] at hgr
  have hfin := norm_add_le (y t₂ - Z t₂) (Z t₂ - Y t₂)
  rw [sub_add_sub_cancel] at hfin
  have hρ0 : 0 < V / m := by positivity
  have hE := Real.one_le_exp (x := 3 / 2 * (V / m / L) * (V * (t₂ - t₁) / L))
    (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hV.le (sub_nonneg.mpr ht)) hL.le))
  nlinarith [hyZ t₂, hgr, hfin, mul_le_mul_of_nonneg_left hE hρ0.le]

/-!

## D. The reduced equations in a straight field

-/

namespace Species

variable {s : Species} {β : Space → ℝ} {b : EuclideanSpace ℝ (Fin 3)}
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
  have hm := s.mass_pos
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have hβpos (y : Space) : 0 < β y := hB₀.trans_le (h0 y)
  have hgd : Differentiable ℝ (∇ β) :=
    (contDiff_grad (n := 1) (by exact_mod_cast hβ)).differentiable (by norm_num)
  set k := s.charge / s.mass with hk
  have hk0 : 0 < |k| := abs_pos.mpr (div_ne_zero hq hm.ne')
  set ι := (Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap with hι
  have hιn (w : EuclideanSpace ℝ (Fin 3)) : ‖ι w‖ = ‖w‖ :=
    (Space.basis (d := 3)).repr.symm.norm_map w
  have hιp (z : Time → Space) (t : ℝ) : ι (positionCurve z t) = z ⟨t⟩ :=
    basis_repr_symm_positionCurve z t
  have hgyr : s.gyroradius B₀ V = V / (|k| * B₀) := by
    rw [gyroradius, gyrofrequency, hk, abs_div, abs_div, abs_mul, abs_of_pos hB₀]
    ring_nf
  have huc (t : Time) : u t = u t₁ := Time.eq_of_deriv_eq_zero hX.differentiable_velocity
    (fun t => (hX.derivVec_straight hq hA hβd hb hAβ hβb (fun y => (hβpos y).ne') t).2) t t₁
  have hμc (t : Time) : μ t = μ t₁ := hX.magneticMoment_eq hq t t₁
  have hcore := norm_position_sub_le (y := positionCurve x) (v := fun τ => ∂ₜᵥ x ⟨τ⟩)
    (Y := positionCurve X) (b := b) (Ω := fun z => k * β (ι z)) (G := fun z => k • ∇ β (ι z))
    (H := fun z => k • (fderiv ℝ (∇ β) (ι z)).comp ι) (m := |k| * B₀) (L := L) (V := V)
    (t₁ := t₁.val) (t₂ := t₂.val) hb ?_ ?_ ?_ (by positivity) hL ?_ ?_ ?_
    (fun t => hasDerivAt_positionCurve hx.differentiable_position t) ?_ hV hvV
    (by rw [← hgyr]; exact hρ) ?_ ?_ ht
  · rw [← hgyr] at hcore
    rw [dist_eq_norm, ← (Space.basis (d := 3)).repr.norm_map, map_sub]
    exact hcore
  · intro z
    have h3 := (((hβd (ι z)).hasFDerivAt.comp z ι.hasFDerivAt).const_mul k)
    refine h3.congr_fderiv ?_
    ext w
    have h4 : fderiv ℝ β (ι z) (Space.basis.repr.symm w) = ⟪∇ β (ι z), w⟫_ℝ := by
      rw [← grad_inner_repr_eq, LinearIsometryEquiv.apply_symm_apply]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    rw [← h4]
    rfl
  · intro z
    exact ((hgd (ι z)).hasFDerivAt.comp z ι.hasFDerivAt).const_smul k
  · intro z
    rw [real_inner_smul_left, hβb, mul_zero]
  · intro z
    rw [abs_mul, abs_of_pos (hβpos _)]
    exact mul_le_mul_of_nonneg_left (h0 _) hk0.le
  · intro z
    rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1 _) hk0.le
  · intro z
    rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [ContinuousLinearMap.comp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hιn]
    exact mul_le_mul_of_nonneg_right (h2 _) (norm_nonneg _)
  · intro t
    refine (hx.hasDerivAt_velocityCurve t).congr_deriv ?_
    rw [hιp, cross_smul_right, smul_smul]
  · intro t
    refine (hasDerivAt_positionCurve hX.differentiable_position t).congr_deriv ?_
    rw [(hX.derivVec_straight hq hA hβd hb hAβ hβb (fun y => (hβpos y).ne') ⟨t⟩).1, hιp, hιp, huc,
      hμc, hu0, hμ0, cross_smul_right, smul_smul, smul_smul]
    congr 2
    have h3 := (hβpos (x t₁)).ne'
    have h4 := (hβpos (X ⟨t⟩)).ne'
    have hdir : (‖β (x t₁) • b‖⁻¹ • (β (x t₁) • b)) = b := by
      rw [norm_smul, hb, mul_one, Real.norm_eq_abs, abs_of_pos (hβpos _), smul_smul,
        inv_mul_cancel₀ h3, one_smul]
    rw [magneticMoment, hdir, norm_cross_direction hb, norm_smul, hb, mul_one, Real.norm_eq_abs,
      abs_of_pos (hβpos _), hk]
    have h5 := hm.ne'
    field_simp
  · rw [positionCurve, hX0, hιp, gyrocenter, gyrofrequency]
    have h3 : k * β (x t₁) = s.charge * β (x t₁) / s.mass := by rw [hk]; ring
    change Space.basis.repr (_ +ᵥ x t₁) = _
    rw [h3]
    ext i
    simp [positionCurve, Space.basis_repr_apply]
    ring

end Species

end Plasma
