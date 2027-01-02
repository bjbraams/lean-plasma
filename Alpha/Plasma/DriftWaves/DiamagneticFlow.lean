/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Div
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
import Mathlib.Tactic.FieldSimp
/-!

# The diamagnetic flow

The flow across the magnetic field that balances a pressure gradient.

## i. Overview

In a uniform magnetic field `B` a species with density `n` and scalar pressure `p` is in force
balance across the field if `q n v ⨯ B = ∇p`. The part of the velocity across the field is the
diamagnetic velocity `B ⨯ ∇p / (q n B²)`.

The diamagnetic particle flux `n v = B ⨯ ∇p / (q B²)` has zero divergence in a uniform field. The
diamagnetic flow does not transport density, although it carries a current.

Take the field in the `z` direction and a density that falls in the `x` direction with the inverse
scale length `1 / L = -∂ₓ log n`, at constant temperature `T`. The electrons, of charge `-e`, then
drift in the `y` direction with the velocity `T / (e B L)`. A wave with the wave number `k` in the
`y` direction that moves with this velocity has the electron diamagnetic frequency
`ω = k T / (e B L)`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.diamagneticVelocity` : The diamagnetic velocity.
- `ClassicalMechanics.ChargedParticle.eq_diamagneticVelocity_iff` : It is the solution of the force
  balance.
- `ClassicalMechanics.ChargedParticle.div_diamagneticFlux` : The flux has zero divergence.
- `Plasma.diamagneticFrequency` : The diamagnetic frequency of the electrons.
- `ClassicalMechanics.ChargedParticle.mul_diamagneticVelocity_slab` : The frequency is that of a
  wave moving with the diamagnetic velocity.

## iii. Table of contents

- A. The diamagnetic velocity
- B. The diamagnetic flux
- C. The diamagnetic frequency

## iv. References

* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Space InnerProductSpace Matrix

/-!

## A. The diamagnetic velocity

-/

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle) {B v gp : EuclideanSpace ℝ (Fin 3)} {n : ℝ}

/-- The diamagnetic velocity `B ⨯ ∇p / (q n B²)` for the density `n` and the pressure gradient
`gp`. -/
noncomputable def diamagneticVelocity (B : EuclideanSpace ℝ (Fin 3)) (n : ℝ)
    (gp : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (s.charge * n * ‖B‖ ^ 2)⁻¹ • (B ⨯ₑ₃ gp)

/-- For a velocity and a pressure gradient perpendicular to the field the force balance
`q n v ⨯ B = ∇p` holds exactly for the diamagnetic velocity. -/
lemma eq_diamagneticVelocity_iff (hq : s.charge ≠ 0) (hn : n ≠ 0) (hB : B ≠ 0)
    (hv : ⟪B, v⟫_ℝ = 0) (hp : ⟪B, gp⟫_ℝ = 0) :
    (s.charge * n) • (v ⨯ₑ₃ B) = gp ↔ v = s.diamagneticVelocity B n gp := by
  have hB2 : ‖B‖ ^ 2 ≠ 0 := by simpa using hB
  have hqn : s.charge * n ≠ 0 := mul_ne_zero hq hn
  have h1 : B ⨯ₑ₃ (v ⨯ₑ₃ B) = ‖B‖ ^ 2 • v := by
    rw [Space.cross_anticomm, cross_cross_eq, real_inner_self_eq_norm_sq, real_inner_comm, hv]
    simp
  have h2 : (B ⨯ₑ₃ gp) ⨯ₑ₃ B = ‖B‖ ^ 2 • gp := by
    rw [cross_cross_eq, real_inner_self_eq_norm_sq, real_inner_comm, hp]
    simp
  constructor
  · rintro rfl
    rw [diamagneticVelocity, cross_smul_right, h1, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hqn hB2), one_smul]
  · rintro rfl
    rw [diamagneticVelocity, cross_smul_left, h2, smul_smul, smul_smul]
    have h3 : s.charge * n * (s.charge * n * ‖B‖ ^ 2)⁻¹ * ‖B‖ ^ 2 = 1 := by field_simp
    rw [h3, one_smul]

/-!

## B. The diamagnetic flux

-/

/-- The diamagnetic particle flux has zero divergence in a uniform magnetic field. -/
lemma div_diamagneticFlux (B : EuclideanSpace ℝ (Fin 3)) {n p : Space → ℝ} (hn : ∀ x, n x ≠ 0)
    (hp : ContDiff ℝ 2 p) (x : Space) :
    (∇ ⬝ fun x => n x • s.diamagneticVelocity B (n x) (∇ p x)) x = 0 := by
  have hg : Differentiable ℝ (∇ p) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ p x (basis i) :=
      (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have h1 : (fun x => n x • s.diamagneticVelocity B (n x) (∇ p x)) =
      fun x => (fun _ : Space => (s.charge * ‖B‖ ^ 2)⁻¹) x • (B ⨯ₑ₃ ∇ p x) := by
    funext y
    rw [diamagneticVelocity, smul_smul]
    congr 1
    have := hn y
    rw [mul_right_comm, mul_inv, mul_comm (n y), inv_mul_cancel_right₀ this]
  have h2 := div_cross (fun _ => B) (∇ p) (differentiable_const B) hg x
  rw [curl_of_grad_eq_zero _ hp] at h2
  have h3 : (∇ ⨯ fun _ : Space => B) x = 0 := by
    ext i
    fin_cases i <;> simp [curl, Space.deriv_eq]
  have h4 : ∇ (fun _ : Space => (s.charge * ‖B‖ ^ 2)⁻¹) x = 0 := by
    ext i
    simp
  rw [h1, div_fun_smul _ _ (differentiable_const _)
    (differentiable_fun_cross (differentiable_const B) hg), h2, h3, h4]
  simp

end ClassicalMechanics.ChargedParticle

namespace Plasma

/-!

## C. The diamagnetic frequency

-/

/-- The electron diamagnetic frequency `k T / (e B L)` for the wave number `k`, the temperature `T`
in units of energy, the elementary charge `e`, the field `B` and the density scale length `L`. -/
noncomputable def diamagneticFrequency (k T e B L : ℝ) : ℝ := k * T / (e * B * L)

/-- In a field `B` along `z`, with the density `n` of scale length `L` in the `x` direction, the
product of the wave number and the diamagnetic velocity of a species of charge `-e` is the
diamagnetic frequency. -/
lemma _root_.ClassicalMechanics.ChargedParticle.mul_diamagneticVelocity_slab (s : ChargedParticle)
    {e B L T k : ℝ} (hs : s.charge = -e) (hB : B ≠ 0) {n : ℝ → ℝ} {x : ℝ} (hn : n x ≠ 0)
    (hL : deriv n x / n x = -(1 / L)) :
    k * s.diamagneticVelocity !₂[0, 0, B] (n x) !₂[T * deriv n x, 0, 0] 1 =
      diamagneticFrequency k T e B L := by
  have h1 : ‖(!₂[0, 0, B] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = B ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_three]
    simp [sq]
  have h2 : deriv n x = -(1 / L) * n x := by rw [← hL, div_mul_cancel₀ _ hn]
  rw [diamagneticVelocity, h1, hs, PiLp.smul_apply, cross_apply_one, diamagneticFrequency, h2]
  simp only [smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_zero, sub_zero]
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  rcases eq_or_ne e 0 with rfl | he
  · simp
  field_simp

end Plasma
