/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.SoninePolynomial
public import Alpha.Plasma.Collisions.PitchAngleScattering
public import Alpha.Plasma.Collisions.TrialFunctions
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Alpha.Plasma.Transport.LorentzConductivity
import PhyslibAlpha.KineticTheory.Maxwellian.SpeedMoments
/-!

# Matrix elements of the collision operator for Sonine polynomials

The collision integrals for an expansion of the electron distribution in polynomials.

## i. Overview

In the calculation of the conductivity and the heat conduction of electrons the perturbation of the
Maxwellian is expanded in the functions `S_j(|v|² / v_T²) (a ⬝ v)`, where `S_j` is the Sonine
polynomial of degree `j` with the parameter `3/2`. The first function, with `S_0 = 1`, describes a
mean velocity. The second, with `S_1 = 5/2 - |v|² / v_T²`, describes a heat flux without a mean
velocity.

Collisions between particles of the same species conserve momentum, so that only the matrix element
for the two functions with `S_1` differs from zero in this truncation. Its value follows from the
Landau form by a change of variables to the mean and the relative velocity of the two particles.
For the coefficient `κ` of the Landau operator, the density `n` and the mass `m` it is
`-4 √2 κ n² (a ⬝ b) / (3 √π m² v_T)`.

Collisions with heavy particles at rest are described by the Lorentz operator with the collision
frequency `C / |v|³`. The matrix elements are proportional to `∫ exp (-x) S_j(x) S_k(x) dx`, with
the values `1`, `3/2` and `13/4` for the first two polynomials. Heavy particles of charge number `Z`
and density `n / Z` have `C = 2 Z κ n / m²`. The ratio of the matrix element for like particles and
the first matrix element for heavy particles is then `√2 / Z`.

## ii. Key results

- `Plasma.sonineTrial` : The trial functions.
- `Plasma.collisionForm_sonineElement_one` : The matrix element for like particles.
- `Plasma.collisionForm_sonineElement_zero` : The conservation of momentum.
- `Plasma.integral_sonineTrial_mul_lorentzOperator` : The matrix elements for heavy particles.
- `Plasma.inner_gradient_sonineTrial_cross` : The gyration.
- `Plasma.integral_sonineTrial_mul_sonineTrial` : The orthogonality.

## iii. Table of contents

- A. Gaussian integrals
- B. The integrals over the mean and the relative velocity
- C. The trial functions
- D. The matrix element for collisions between like particles
- E. The matrix elements for collisions with heavy particles
- F. The gyration and the pairing

## iv. References

* S. I. Braginskii, Transport processes in a plasma. [ref: braginskii_1965]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* J.-Y. Ji and E. D. Held, Exact linearized Coulomb collision operator in the moment expansion.
  [ref: ji_held_2006]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Filter Matrix Space

/-!

## A. Gaussian integrals

-/

/-- The integral of a power of the speed and a Gaussian function over the velocity. -/
private lemma integral_norm_pow_mul_gaussian {w : ℝ} (hw : 0 < w) (p : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ p * Real.exp (-(‖v‖ ^ 2 / w ^ 2)) =
      2 * Real.pi * w ^ (p + 3) * Real.Gamma ((p + 3) / 2) := by
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * (y ^ p * Real.exp (-(y ^ 2 / w ^ 2))) =
      w ^ (p + 3) * (1 / 2) * Real.Gamma ((p + 3) / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (p + 2 : ℕ)) (b := (w ^ 2)⁻¹)
      two_pos (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) (by positivity)
    have hpow : ((w ^ 2)⁻¹ : ℝ) ^ (-(((p + 2 : ℕ) : ℝ) + 1) / 2) = w ^ (p + 3) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_neg hw.le, ← Real.rpow_mul hw.le,
        ← Real.rpow_natCast w (p + 3)]
      congr 1
      push_cast
      ring
    have hG : (((p + 2 : ℕ) : ℝ) + 1) / 2 = (p + 3) / 2 := by
      push_cast
      ring
    rw [hpow, hG] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_ofNat]
    rw [pow_add, neg_mul, inv_mul_eq_div]
    ring
  have hV : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  rw [integral_fun_norm_addHaar volume fun y => y ^ p * Real.exp (-(y ^ 2 / w ^ 2))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul,
    nsmul_eq_mul, hrad, hV]
  push_cast
  ring

/-- A power of the speed times a Gaussian function is integrable. -/
private lemma integrable_norm_pow_mul_gaussian {w : ℝ} (hw : 0 < w) (p : ℕ) :
    Integrable fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ p * Real.exp (-(‖v‖ ^ 2 / w ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_pow_mul_gaussian hw]
  have : 0 < Real.Gamma (((p : ℝ) + 3) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The average of a product of two components of the velocity with an isotropic weight. -/
private lemma integral_inner_mul_inner_gaussian {w : ℝ} (hw : 0 < w)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ⟪x, v⟫_ℝ * ⟪y, v⟫_ℝ * Real.exp (-(‖v‖ ^ 2 / w ^ 2)) =
      ⟪x, y⟫_ℝ / 3 * (2 * Real.pi * w ^ 5 * Real.Gamma (5 / 2)) := by
  have h := integral_inner_mul_inner_mul_radial x y (g := fun r => Real.exp (-(r ^ 2 / w ^ 2)))
    (integrable_norm_pow_mul_gaussian hw 2) (by fun_prop)
  rw [h, integral_norm_pow_mul_gaussian hw 2]
  norm_num

/-- A product of two components of the velocity and a Gaussian function is integrable. -/
private lemma integrable_inner_mul_inner_gaussian {w : ℝ} (hw : 0 < w)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      ⟪x, v⟫_ℝ * ⟪y, v⟫_ℝ * Real.exp (-(‖v‖ ^ 2 / w ^ 2)) := by
  refine ((integrable_norm_pow_mul_gaussian hw 2).const_mul (‖x‖ * ‖y‖)).mono'
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖⟪x, v⟫_ℝ‖ * ‖⟪y, v⟫_ℝ‖ * Real.exp (-(‖v‖ ^ 2 / w ^ 2))
      ≤ (‖x‖ * ‖v‖) * (‖y‖ * ‖v‖) * Real.exp (-(‖v‖ ^ 2 / w ^ 2)) := by
        gcongr <;> exact norm_inner_le_norm _ _
    _ = _ := by ring

/-!

## B. The integrals over the mean and the relative velocity

-/

/-- The difference of the gradients at two velocities of the function `|v|² (a ⬝ v)`. -/
private noncomputable def heatVector (a v v' : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖v‖ ^ 2 - ‖v'‖ ^ 2) • a + (2 : ℝ) • (⟪a, v⟫_ℝ • v - ⟪a, v'⟫_ℝ • v')

/-- The form with the Landau tensor in terms of the mean velocity `V` and the relative velocity `g`
of two particles. -/
private lemma inner_heatVector (a b V g : EuclideanSpace ℝ (Fin 3)) :
    ⟪heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
        landauTensor g (heatVector b (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ =
      4 * ‖g‖⁻¹ * ((⟪a, b⟫_ℝ - 4 * ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ / ‖g‖ ^ 2) * (⟪g, V⟫_ℝ * ⟪g, V⟫_ℝ) +
        ⟪b, g⟫_ℝ * (⟪g, V⟫_ℝ * ⟪a, V⟫_ℝ) + ⟪a, g⟫_ℝ * (⟪g, V⟫_ℝ * ⟪b, V⟫_ℝ) +
        ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖V‖ ^ 2) := by
  have h (a : EuclideanSpace ℝ (Fin 3)) :
      heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g) =
        (2 : ℝ) • (⟪g, V⟫_ℝ • a + ⟪a, g⟫_ℝ • V) + (2 * ⟪a, V⟫_ℝ) • g := by
    have h1 : ‖V + (1 / 2 : ℝ) • g‖ ^ 2 - ‖V - (1 / 2 : ℝ) • g‖ ^ 2 = 2 * ⟪g, V⟫_ℝ := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_comm V g]
      ring
    rw [heatVector, h1]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    module
  have hU (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : landauTensor g (x + c • g) =
      landauTensor g x := by
    rw [map_add, map_smul, landauTensor_apply_self, smul_zero, add_zero]
  rw [h a, h b, hU, inner_add_left, real_inner_smul_left g, inner_self_landauTensor, mul_zero,
    add_zero, landauTensor_apply]
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g V, real_inner_comm g b,
    real_inner_comm V a, real_inner_comm V b, real_inner_comm g a]
  ring

/-- The integral of a sum of four functions. -/
private lemma integral_add_four {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin 3) → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    ∫ v, (f₁ v + f₂ v + f₃ v + f₄ v) =
      (∫ v, f₁ v) + (∫ v, f₂ v) + (∫ v, f₃ v) + ∫ v, f₄ v := by
  have h₅ : Integrable fun v => f₁ v + f₂ v := h₁.add h₂
  have h₆ : Integrable fun v => f₁ v + f₂ v + f₃ v := h₅.add h₃
  rw [integral_add h₆ h₄, integral_add h₅ h₃, integral_add h₁ h₂]

/-- The integral over the mean velocity of two particles. -/
private lemma integral_meanVelocity {w : ℝ} (hw : 0 < w) (a b g : EuclideanSpace ℝ (Fin 3)) :
    ∫ V, ⟪heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
        landauTensor g (heatVector b (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ *
          Real.exp (-(‖V‖ ^ 2 / w ^ 2)) =
      4 * (2 * Real.pi * w ^ 5 * Real.Gamma (5 / 2) / 3) *
        (⟪a, b⟫_ℝ * ‖g‖ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖g‖⁻¹) := by
  set E : EuclideanSpace ℝ (Fin 3) → ℝ := fun V => Real.exp (-(‖V‖ ^ 2 / w ^ 2)) with hE
  set K := 2 * Real.pi * w ^ 5 * Real.Gamma (5 / 2) with hK
  have h1 (V : EuclideanSpace ℝ (Fin 3)) :
      ⟪heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
        landauTensor g (heatVector b (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ * E V =
      4 * ‖g‖⁻¹ * (⟪a, b⟫_ℝ - 4 * ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ / ‖g‖ ^ 2) * (⟪g, V⟫_ℝ * ⟪g, V⟫_ℝ * E V) +
        4 * ‖g‖⁻¹ * ⟪b, g⟫_ℝ * (⟪g, V⟫_ℝ * ⟪a, V⟫_ℝ * E V) +
        4 * ‖g‖⁻¹ * ⟪a, g⟫_ℝ * (⟪g, V⟫_ℝ * ⟪b, V⟫_ℝ * E V) +
        4 * ‖g‖⁻¹ * (⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ) * (‖V‖ ^ 2 * E V) := by
    rw [inner_heatVector]
    ring
  have hi (x y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
      Integrable fun V => c * (⟪x, V⟫_ℝ * ⟪y, V⟫_ℝ * E V) :=
    (integrable_inner_mul_inner_gaussian hw x y).const_mul c
  have hn (c : ℝ) : Integrable fun V => c * (‖V‖ ^ 2 * E V) :=
    (integrable_norm_pow_mul_gaussian hw 2).const_mul c
  have h2 : ∫ V : EuclideanSpace ℝ (Fin 3), ‖V‖ ^ 2 * E V = K := by
    rw [hE, integral_norm_pow_mul_gaussian hw 2]
    norm_num [hK]
  have h3 (x y : EuclideanSpace ℝ (Fin 3)) : ∫ V, ⟪x, V⟫_ℝ * ⟪y, V⟫_ℝ * E V = ⟪x, y⟫_ℝ / 3 * K :=
    integral_inner_mul_inner_gaussian hw x y
  rw [funext h1, integral_add_four (hi _ _ _) (hi _ _ _) (hi _ _ _) (hn _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h2, h3, h3, h3,
    real_inner_self_eq_norm_sq, real_inner_comm a g, real_inner_comm b g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp
    ring

/-- The integral over the relative velocity of two particles. -/
private lemma integral_relativeVelocity {w : ℝ} (hw : 0 < w) (a b : EuclideanSpace ℝ (Fin 3)) :
    ∫ g : EuclideanSpace ℝ (Fin 3), (⟪a, b⟫_ℝ * ‖g‖ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖g‖⁻¹) *
        Real.exp (-(‖g‖ ^ 2 / w ^ 2)) = 8 / 3 * Real.pi * w ^ 4 * ⟪a, b⟫_ℝ := by
  have hi := integrable_norm_pow_mul_gaussian hw 1
  have hrad (g : EuclideanSpace ℝ (Fin 3)) : ‖g‖ ^ 2 * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2))) =
      ‖g‖ ^ 1 * Real.exp (-(‖g‖ ^ 2 / w ^ 2)) := by
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    · have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      field_simp
  have h1 := integral_norm_pow_mul_gaussian hw 1
  have hG : Real.Gamma (((1 : ℕ) + 3) / 2) = 1 := by
    rw [show (((1 : ℕ) : ℝ) + 3) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [hG, mul_one] at h1
  have h2 := integral_inner_mul_inner_mul_radial a b
    (g := fun r => r⁻¹ * Real.exp (-(r ^ 2 / w ^ 2)))
    (hi.congr (Eventually.of_forall fun g => (hrad g).symm))
    (Measurable.aestronglyMeasurable (by fun_prop))
  simp only [hrad, h1] at h2
  have hb : Integrable fun g : EuclideanSpace ℝ (Fin 3) =>
      ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2))) := by
    refine (hi.const_mul (‖a‖ * ‖b‖)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun g => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ ‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2)))]
    calc ‖⟪a, g⟫_ℝ‖ * ‖⟪b, g⟫_ℝ‖ * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2)))
        ≤ (‖a‖ * ‖g‖) * (‖b‖ * ‖g‖) * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2))) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = ‖a‖ * ‖b‖ * (‖g‖ ^ 2 * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2)))) := by ring
      _ = _ := by rw [hrad]
  have h3 (g : EuclideanSpace ℝ (Fin 3)) : (⟪a, b⟫_ℝ * ‖g‖ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖g‖⁻¹) *
      Real.exp (-(‖g‖ ^ 2 / w ^ 2)) = ⟪a, b⟫_ℝ * (‖g‖ ^ 1 * Real.exp (-(‖g‖ ^ 2 / w ^ 2))) +
        ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * (‖g‖⁻¹ * Real.exp (-(‖g‖ ^ 2 / w ^ 2))) := by ring
  rw [funext h3, integral_add (hi.const_mul _) hb, integral_const_mul, h1, h2]
  ring

/-- An integral over two velocities in terms of the mean and the relative velocity. -/
private lemma integral_mean_relative
    {F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Integrable F) :
    ∫ p, F p = ∫ g, ∫ V, F (V + (1 / 2 : ℝ) • g, V - (1 / 2 : ℝ) • g) := by
  have hmp := measurePreserving_add_prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have h1 : ∫ p, F p = ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      F (p.1 + p.2, p.2) := by
    conv_lhs => rw [Measure.volume_eq_prod, ← hmp.map_eq]
    refine integral_map hmp.measurable.aemeasurable ?_
    rw [hmp.map_eq]
    exact hF.aestronglyMeasurable
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      F (p.1 + p.2, p.2)) (volume.prod volume) := hmp.integrable_comp_of_integrable hF
  rw [h1, Measure.volume_eq_prod, integral_prod _ h2]
  congr 1
  funext g
  rw [← integral_sub_right_eq_self (fun v => F (g + v, v)) ((1 / 2 : ℝ) • g)]
  congr 1
  funext V
  congr 2
  module

/-!

## C. The trial functions

-/

variable (s : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature} {n : ℝ}

/-- The trial function `S_j(|v|² / v_T²) (a ⬝ v)` with the Sonine polynomial of degree `j` and
parameter `3/2`. The polynomials of degree zero and one are `1` and `5/2 - |v|² / v_T²`. -/
noncomputable def sonineTrial (T : Temperature) (j : ℕ) (a v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (soninePolynomial (3 / 2) j).eval (‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) * ⟪a, v⟫_ℝ

/-- The first trial function is a component of the velocity. -/
lemma sonineTrial_zero (a v : EuclideanSpace ℝ (Fin 3)) : sonineTrial s kB T 0 a v = ⟪a, v⟫_ℝ := by
  rw [sonineTrial, soninePolynomial_zero (by norm_num), Polynomial.eval_one, one_mul]

/-- The second trial function carries a heat flux and no mean velocity. -/
lemma sonineTrial_one (a v : EuclideanSpace ℝ (Fin 3)) : sonineTrial s kB T 1 a v =
    (5 / 2 - ‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) * ⟪a, v⟫_ℝ := by
  rw [sonineTrial, eval_soninePolynomial_one (by norm_num)]
  norm_num

/-- The functions are continuously differentiable and of polynomial growth. -/
lemma isTrialFunction_sonineTrial (j : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :
    IsTrialFunction (sonineTrial s kB T j a) := by
  have h (P : Polynomial ℝ) :
      IsTrialFunction fun v => P.eval (‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) := by
    have hx : IsTrialFunction fun v => ‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2 := by
      simpa only [div_eq_inv_mul] using
        (IsTrialFunction.const (thermalSpeed s.mass kB T ^ 2)⁻¹).mul .norm_sq
    induction P using Polynomial.induction_on with
    | C c => simpa using IsTrialFunction.const c
    | add p q hp hq => simpa using hp.add hq
    | monomial k c h => simpa [pow_succ, ← mul_assoc] using h.mul hx
  exact (h _).mul (.inner_left a)

/-- The trial function as an element of the trial space of a single species. -/
noncomputable def sonineElement (T : Temperature) (j : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :
    trialSpace Unit :=
  ⟨fun _ => sonineTrial s kB T j a, fun _ => isTrialFunction_sonineTrial s kB j a⟩

/-!

## D. The matrix element for collisions between like particles

-/

/-- The difference of the gradients per unit mass for the second trial function. -/
private lemma collisionDifference_sonineTrial (hT : 0 < (T : ℝ))
    (a v v' : EuclideanSpace ℝ (Fin 3)) :
    collisionDifference s s (sonineTrial s kB T 1 a) (sonineTrial s kB T 1 a) v v' =
      (-(1 / (s.mass * thermalSpeed s.mass kB T ^ 2))) • heatVector a v v' := by
  have hw := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  have hm := s.mass_ne_zero
  have hgrad (v : EuclideanSpace ℝ (Fin 3)) : gradient (sonineTrial s kB T 1 a) v =
      (5 / 2 - ‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) • a -
        (2 / thermalSpeed s.mass kB T ^ 2 * ⟪a, v⟫_ℝ) • v := by
    rw [funext (sonineTrial_one s kB a)]
    have h1 := (IsTrialFunction.const (5 / 2)).gradient_add
      ((IsTrialFunction.const (-(thermalSpeed s.mass kB T ^ 2)⁻¹)).mul .norm_sq) v
    have h2 := IsTrialFunction.norm_sq.gradient_const_mul (-(thermalSpeed s.mass kB T ^ 2)⁻¹) v
    have h3 := ((IsTrialFunction.const (5 / 2)).add
      ((IsTrialFunction.const (-(thermalSpeed s.mass kB T ^ 2)⁻¹)).mul .norm_sq)).gradient_mul
        (.inner_left a) v
    have h4 (v : EuclideanSpace ℝ (Fin 3)) :
        (5 / 2 - ‖v‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) * ⟪a, v⟫_ℝ =
          (5 / 2 + -(thermalSpeed s.mass kB T ^ 2)⁻¹ * ‖v‖ ^ 2) * ⟪a, v⟫_ℝ := by ring
    have h5 : gradient (fun _ : EuclideanSpace ℝ (Fin 3) => (5 / 2 : ℝ)) v = 0 := by simp
    rw [funext h4, h3, h1, h2, IsTrialFunction.gradient_norm_sq,
      IsTrialFunction.gradient_inner_left, h5]
    module
  rw [collisionDifference, hgrad, hgrad, heatVector]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The integrand of the matrix element in terms of the mean velocity `V` and the relative velocity
`g`. The product of the two Maxwellians is a Gaussian in `V` times a Gaussian in `g`. -/
private lemma maxwellian_mul_inner_collisionDifference (hT : 0 < (T : ℝ))
    (a b V g : EuclideanSpace ℝ (Fin 3)) :
    maxwellian s.mass kB T n 0 (V + (1 / 2 : ℝ) • g) * maxwellian s.mass kB T n 0
        (V - (1 / 2 : ℝ) • g) *
      ⟪collisionDifference s s (sonineTrial s kB T 1 a) (sonineTrial s kB T 1 a)
          (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
        landauTensor ((V + (1 / 2 : ℝ) • g) - (V - (1 / 2 : ℝ) • g))
          (collisionDifference s s (sonineTrial s kB T 1 b) (sonineTrial s kB T 1 b)
            (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ =
    (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3) ^ 2 *
      (1 / (s.mass * thermalSpeed s.mass kB T ^ 2)) ^ 2 *
        Real.exp (-(‖g‖ ^ 2 / (√2 * thermalSpeed s.mass kB T) ^ 2)) *
      (⟪heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
        landauTensor g (heatVector b (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ *
          Real.exp (-(‖V‖ ^ 2 / (thermalSpeed s.mass kB T / √2) ^ 2))) := by
  set w := thermalSpeed s.mass kB T with hw
  have hw0 : 0 < w := thermalSpeed_pos s.mass_pos kB T hT
  set c := n / (√Real.pi * w) ^ 3 with hc
  have h1 : (V + (1 / 2 : ℝ) • g) - (V - (1 / 2 : ℝ) • g) = g := by module
  have h2 : Real.exp (-(‖V + (1 / 2 : ℝ) • g‖ ^ 2 / w ^ 2)) *
      Real.exp (-(‖V - (1 / 2 : ℝ) • g‖ ^ 2 / w ^ 2)) =
      Real.exp (-(‖g‖ ^ 2 / (√2 * w) ^ 2)) * Real.exp (-(‖V‖ ^ 2 / (w / √2) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, norm_add_sq_real, norm_sub_sq_real, norm_smul, mul_pow,
      div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    congr 1
    norm_num
    field_simp
    ring
  rw [h1, collisionDifference_sonineTrial s kB hT, collisionDifference_sonineTrial s kB hT,
    map_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [maxwellian, sub_zero, ← hw, ← hc]
  linear_combination c ^ 2 * (1 / (s.mass * w ^ 2)) ^ 2 *
    ⟪heatVector a (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g),
      landauTensor g (heatVector b (V + (1 / 2 : ℝ) • g) (V - (1 / 2 : ℝ) • g))⟫_ℝ * h2

/-- The integral over the velocities of both particles in the matrix element for the trial functions
that carry a heat flux. -/
private lemma integral_inner_collisionDifference (hT : 0 < (T : ℝ))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      maxwellian s.mass kB T n 0 p.1 * maxwellian s.mass kB T n 0 p.2 *
        ⟪collisionDifference s s (sonineTrial s kB T 1 a) (sonineTrial s kB T 1 a) p.1 p.2,
          landauTensor (p.1 - p.2) (collisionDifference s s (sonineTrial s kB T 1 b)
            (sonineTrial s kB T 1 b) p.1 p.2)⟫_ℝ =
      8 * √2 * n ^ 2 / (3 * √Real.pi * s.mass ^ 2 * thermalSpeed s.mass kB T) * ⟪a, b⟫_ℝ := by
  have hint := integrable_collision_integrand s s kB n n 0 hT
    (isTrialFunction_sonineTrial s kB (T := T) 1 a) (isTrialFunction_sonineTrial s kB (T := T) 1 a)
    (isTrialFunction_sonineTrial s kB (T := T) 1 b) (isTrialFunction_sonineTrial s kB (T := T) 1 b)
  rw [integral_mean_relative hint]
  simp only [maxwellian_mul_inner_collisionDifference s kB hT]
  set w := thermalSpeed s.mass kB T with hw
  have hw0 : 0 < w := thermalSpeed_pos s.mass_pos kB T hT
  have hm := s.mass_pos
  have hwV : 0 < w / √2 := by positivity
  have hwg : 0 < √2 * w := by positivity
  set c := n / (√Real.pi * w) ^ 3 with hc
  simp only [integral_const_mul, integral_meanVelocity hwV]
  have h3 (g : EuclideanSpace ℝ (Fin 3)) :
      c ^ 2 * (1 / (s.mass * w ^ 2)) ^ 2 * Real.exp (-(‖g‖ ^ 2 / (√2 * w) ^ 2)) *
        (4 * (2 * Real.pi * (w / √2) ^ 5 * Real.Gamma (5 / 2) / 3) *
          (⟪a, b⟫_ℝ * ‖g‖ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖g‖⁻¹)) =
      c ^ 2 * (1 / (s.mass * w ^ 2)) ^ 2 *
        (4 * (2 * Real.pi * (w / √2) ^ 5 * Real.Gamma (5 / 2) / 3)) *
          ((⟪a, b⟫_ℝ * ‖g‖ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ * ‖g‖⁻¹) *
            Real.exp (-(‖g‖ ^ 2 / (√2 * w) ^ 2))) := by ring
  simp only [h3]
  rw [integral_const_mul, integral_relativeVelocity hwg]
  have hG : Real.Gamma (5 / 2) = 3 / 4 * √Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.pi = √Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have hp0 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h20 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [hG, hc]
  generalize √Real.pi = q at hpi hp0 ⊢
  rw [hpi]
  generalize √(2 : ℝ) = r at h20 h22 ⊢
  field_simp
  norm_num
  exact Or.inl (Or.inl h22.symm)

/-- The matrix element of the linearized Landau operator for collisions between particles of the
same species with the trial functions that carry a heat flux. -/
lemma collisionForm_sonineElement_one (hT : 0 < (T : ℝ)) (κ : ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0
      (sonineElement s kB T 1 a) (sonineElement s kB T 1 b) =
        -(4 * √2 * κ * n ^ 2 / (3 * √Real.pi * s.mass ^ 2 * thermalSpeed s.mass kB T)) *
          ⟪a, b⟫_ℝ := by
  have hsum : collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0
      (sonineElement s kB T 1 a) (sonineElement s kB T 1 b) = -(1 / 2) * (κ *
        ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          maxwellian s.mass kB T n 0 p.1 * maxwellian s.mass kB T n 0 p.2 *
            ⟪collisionDifference s s (sonineTrial s kB T 1 a) (sonineTrial s kB T 1 a) p.1 p.2,
              landauTensor (p.1 - p.2) (collisionDifference s s (sonineTrial s kB T 1 b)
                (sonineTrial s kB T 1 b) p.1 p.2)⟫_ℝ) := by
    rw [collisionForm_apply, linearizedCollisionForm]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hsum, integral_inner_collisionDifference s kB hT]
  ring

/-- Collisions between particles of the same species have no effect on the first trial function,
since they conserve the momentum. -/
lemma collisionForm_sonineElement_zero (hT : 0 < (T : ℝ)) (κ : ℝ) (h : trialSpace Unit)
    (b : EuclideanSpace ℝ (Fin 3)) :
    collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0 h
      (sonineElement s kB T 0 b) = 0 := by
  refine collisionForm_invariant (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0 ?_ h
  refine ⟨(0, s.mass⁻¹ • b, 0), ?_⟩
  funext x v
  change (0 : ℝ) + s.mass * (⟪s.mass⁻¹ • b, v⟫_ℝ + 0 * ‖v‖ ^ 2) = sonineTrial s kB T 0 b v
  rw [sonineTrial_zero, real_inner_smul_left]
  have := s.mass_ne_zero
  field_simp
  ring

/-!

## E. The matrix elements for collisions with heavy particles

-/

/-- The product of a polynomial and a Gaussian function of a real variable is integrable. -/
private lemma integrable_polynomial_mul_gaussian (P : Polynomial ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable fun y : ℝ => P.eval y * Real.exp (-b * y ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Eventually.of_forall fun y => ?_)
    simp [add_mul]
  | monomial k c =>
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg k))).const_mul c
    simpa [mul_assoc] using h

/-- The change of variables from the speed to the energy for the integrals with a collision
frequency that is inversely proportional to the third power of the speed. -/
private lemma integral_lorentz_polynomial (P : Polynomial ℝ) {w : ℝ} (hw : 0 < w) :
    (Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      ‖v‖ ^ 2 * ((‖v‖ ^ 3)⁻¹ * P.eval (‖v‖ ^ 2 / w ^ 2) * Real.exp (-(‖v‖ ^ 2 / w ^ 2)))) ∧
    ∫ v : EuclideanSpace ℝ (Fin 3),
      ‖v‖ ^ 2 * ((‖v‖ ^ 3)⁻¹ * P.eval (‖v‖ ^ 2 / w ^ 2) * Real.exp (-(‖v‖ ^ 2 / w ^ 2))) =
        2 * Real.pi * w ^ 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * P.eval x := by
  have hV : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  set F : ℝ → ℝ := fun y =>
    y ^ 2 * ((y ^ 3)⁻¹ * P.eval (y ^ 2 / w ^ 2) * Real.exp (-(y ^ 2 / w ^ 2))) with hF
  have hrad {y : ℝ} (hy : 0 < y) : y ^ 2 * F y =
      y * P.eval (y ^ 2 / w ^ 2) * Real.exp (-(w ^ 2)⁻¹ * y ^ 2) := by
    simp only [hF, neg_mul, inv_mul_eq_div]
    field_simp
  constructor
  · refine (integrable_fun_norm_addHaar volume (f := F)).mpr ?_
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul]
    have h1 := (integrable_polynomial_mul_gaussian
      (Polynomial.X * P.comp (Polynomial.C (w ^ 2)⁻¹ * Polynomial.X ^ 2))
        (b := (w ^ 2)⁻¹) (by positivity)).integrableOn (s := Set.Ioi 0)
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy' : (0 : ℝ) < y := hy
    rw [hrad hy']
    simp [Polynomial.eval_comp, div_eq_inv_mul]
  · rw [integral_fun_norm_addHaar volume F]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul,
      nsmul_eq_mul, hV]
    have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * F y =
        w ^ 2 / 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * P.eval x := by
      have h2 := integral_comp_mul_left_Ioi (fun x => Real.exp (-x) * P.eval x) 0
        (b := (w ^ 2)⁻¹) (by positivity)
      rw [mul_zero, inv_inv, smul_eq_mul] at h2
      have h3 := integral_comp_rpow_Ioi_of_pos
        (g := fun x => Real.exp (-((w ^ 2)⁻¹ * x)) * P.eval ((w ^ 2)⁻¹ * x)) (p := 2) two_pos
      rw [h2] at h3
      rw [div_mul_eq_mul_div, ← h3, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have h4 : (2 : ℝ) - 1 = 1 := by norm_num
      simp only [hrad hy, smul_eq_mul, h4, Real.rpow_one, Real.rpow_ofNat, div_eq_inv_mul, neg_mul]
      ring
    rw [h1]
    push_cast
    ring

/-- The Lorentz operator with the collision frequency `C / |v|³` acts on the trial functions as a
multiplication with minus the collision frequency. -/
lemma lorentzOperator_sonineTrial (hT : 0 < (T : ℝ)) {C : ℝ} (hC : C ≠ 0) (j : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T j a) v =
      -(C / ‖v‖ ^ 3) * sonineTrial s kB T j a v := by
  have hw := thermalSpeed_pos s.mass_pos kB T hT
  set w := thermalSpeed s.mass kB T with hwdef
  set P := soninePolynomial (3 / 2) j with hP
  have h1 (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (fun r => C / r ^ 3) r :=
    (differentiableAt_const C).div (differentiableAt_pow 3) (by positivity)
  have h2 (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ (fun r => -(C / r ^ 3 * P.eval (r ^ 2 / w ^ 2))) r :=
    ((h1 r hr).mul (P.differentiable.comp (by fun_prop :
      Differentiable ℝ fun r : ℝ => r ^ 2 / w ^ 2)).differentiableAt).neg
  have h := lorentzOperator_driven (ν := fun r => C / r ^ 3)
    (fun r hr => div_ne_zero hC (by positivity)) h1 h2 a hv
  have h3 : (fun v : EuclideanSpace ℝ (Fin 3) => -(-(C / ‖v‖ ^ 3 * P.eval (‖v‖ ^ 2 / w ^ 2)) /
      (C / ‖v‖ ^ 3)) * ⟪a, v⟫_ℝ) = sonineTrial s kB T j a := by
    funext v
    rw [sonineTrial, ← hwdef, ← hP]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp
  rw [h3] at h
  rw [h, sonineTrial, ← hwdef, ← hP]
  ring

/-- The matrix elements of the Lorentz operator with the collision frequency `C / |v|³` are
proportional to the integrals `∫ exp (-x) S_j(x) S_k(x) dx` over the energy. -/
lemma integral_sonineTrial_mul_lorentzOperator (hT : 0 < (T : ℝ)) {C : ℝ} (hC : C ≠ 0)
    (j k : ℕ) (a b : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, maxwellian s.mass kB T n 0 v * (sonineTrial s kB T j b v *
        lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T k a) v) =
      -(2 * C * n / (3 * √Real.pi * thermalSpeed s.mass kB T)) * ⟪a, b⟫_ℝ *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
          ((soninePolynomial (3 / 2) j).eval x * (soninePolynomial (3 / 2) k).eval x) := by
  have hw := thermalSpeed_pos s.mass_pos kB T hT
  set w := thermalSpeed s.mass kB T with hwdef
  set P := soninePolynomial (3 / 2) j * soninePolynomial (3 / 2) k with hP
  have hae : ∀ᵐ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have h1 : ∫ v, maxwellian s.mass kB T n 0 v * (sonineTrial s kB T j b v *
        lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T k a) v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), -(n / (√Real.pi * w) ^ 3 * C) * (⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ *
        ((‖v‖ ^ 3)⁻¹ * P.eval (‖v‖ ^ 2 / w ^ 2) * Real.exp (-(‖v‖ ^ 2 / w ^ 2)))) := by
    refine integral_congr_ae (hae.mono fun v hv => ?_)
    simp only [lorentzOperator_sonineTrial s kB hT hC k a hv, sonineTrial, maxwellian,
      ← hwdef, sub_zero, hP, Polynomial.eval_mul]
    ring
  obtain ⟨h2, h3⟩ := integral_lorentz_polynomial P hw
  have h4 := integral_inner_mul_inner_mul_radial a b
    (g := fun r => (r ^ 3)⁻¹ * P.eval (r ^ 2 / w ^ 2) * Real.exp (-(r ^ 2 / w ^ 2))) h2
    (Measurable.aestronglyMeasurable (by
      have := P.continuous.measurable
      fun_prop))
  rw [h1, integral_const_mul, h4, h3]
  have hp : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hp0 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  simp only [hP, Polynomial.eval_mul]
  generalize ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
    ((soninePolynomial (3 / 2) j).eval x * (soninePolynomial (3 / 2) k).eval x) = I
  generalize √Real.pi = q at hp hp0 ⊢
  rw [← hp]
  field_simp

/-- The integrals of the matrix elements of the Lorentz operator converge. -/
lemma integrable_sonineTrial_mul_lorentzOperator (hT : 0 < (T : ℝ)) {C : ℝ} (hC : C ≠ 0)
    (n : ℝ) (j k : ℕ) (a b : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun v => maxwellian s.mass kB T n 0 v * (sonineTrial s kB T j b v *
      lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T k a) v) := by
  have hw := thermalSpeed_pos s.mass_pos kB T hT
  set w := thermalSpeed s.mass kB T with hwdef
  set P := soninePolynomial (3 / 2) j * soninePolynomial (3 / 2) k with hP
  have hae : ∀ᵐ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hPm := P.continuous.measurable
  have h1 : Integrable fun v : EuclideanSpace ℝ (Fin 3) => ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ *
      ((‖v‖ ^ 3)⁻¹ * P.eval (‖v‖ ^ 2 / w ^ 2) * Real.exp (-(‖v‖ ^ 2 / w ^ 2))) := by
    refine ((integral_lorentz_polynomial P hw).1.norm.const_mul (‖a‖ * ‖b‖)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, norm_mul (‖v‖ ^ 2), norm_pow, norm_norm]
    calc ‖⟪a, v⟫_ℝ‖ * ‖⟪b, v⟫_ℝ‖ * _ ≤ (‖a‖ * ‖v‖) * (‖b‖ * ‖v‖) * _ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = _ := by ring
  refine (h1.const_mul (-(n / (√Real.pi * w) ^ 3 * C))).congr (hae.mono fun v hv => ?_)
  simp only [lorentzOperator_sonineTrial s kB hT hC k a hv, sonineTrial, maxwellian,
    ← hwdef, sub_zero, hP, Polynomial.eval_mul]
  ring

/-- The integrals over the energy for the first two Sonine polynomials are `1`, `3/2` and
`13/4`. -/
lemma integral_exp_mul_sonine :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
      ((soninePolynomial (3 / 2) 0).eval x * (soninePolynomial (3 / 2) 0).eval x) = 1) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
      ((soninePolynomial (3 / 2) 0).eval x * (soninePolynomial (3 / 2) 1).eval x) = 3 / 2) ∧
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
      ((soninePolynomial (3 / 2) 1).eval x * (soninePolynomial (3 / 2) 1).eval x) = 13 / 4 := by
  have h (k : ℕ) : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ k = k.factorial := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h1 := Real.GammaIntegral_convergent hk
    have h2 := Real.Gamma_eq_integral hk
    simp only [add_sub_cancel_right, Real.rpow_natCast] at h1 h2
    exact ⟨h1, by rw [← h2, Real.Gamma_nat_eq_factorial]⟩
  obtain ⟨i0, e0⟩ := h 0
  obtain ⟨i1, e1⟩ := h 1
  obtain ⟨i2, e2⟩ := h 2
  have h0 : soninePolynomial (3 / 2) 0 = 1 := soninePolynomial_zero (by norm_num)
  have hS (x : ℝ) : (soninePolynomial (3 / 2) 1).eval x = 5 / 2 - x := by
    rw [eval_soninePolynomial_one (by norm_num)]
    norm_num
  simp only [h0, hS, Polynomial.eval_one]
  refine ⟨by simpa using e0, ?_, ?_⟩
  · have h1 (x : ℝ) : Real.exp (-x) * (1 * (5 / 2 - x)) =
        5 / 2 * (Real.exp (-x) * x ^ 0) - Real.exp (-x) * x ^ 1 := by ring
    simp only [h1]
    rw [integral_sub (i0.const_mul _) i1, integral_const_mul, e0, e1]
    norm_num
  · have h1 (x : ℝ) : Real.exp (-x) * ((5 / 2 - x) * (5 / 2 - x)) =
        25 / 4 * (Real.exp (-x) * x ^ 0) - 5 * (Real.exp (-x) * x ^ 1) +
          Real.exp (-x) * x ^ 2 := by ring
    have h2 : IntegrableOn (fun x : ℝ => 25 / 4 * (Real.exp (-x) * x ^ 0) -
        5 * (Real.exp (-x) * x ^ 1)) (Set.Ioi 0) := (i0.const_mul _).sub (i1.const_mul _)
    simp only [h1]
    rw [integral_add h2 i2, integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul,
      integral_const_mul, e0, e1,
      e2]
    norm_num

/-!

## F. The gyration and the pairing

-/

/-- The gyration in a magnetic field `B` acts on the trial functions as the rotation of the vector
`a`. The product of the gradient with `v ⨯ B` is the trial function with the vector `B ⨯ a`. -/
lemma inner_gradient_sonineTrial_cross (j : ℕ) (a B v : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient (sonineTrial s kB T j a) v, v ⨯ₑ₃ B⟫_ℝ = sonineTrial s kB T j (B ⨯ₑ₃ a) v := by
  set w := thermalSpeed s.mass kB T with hwdef
  set P := soninePolynomial (3 / 2) j with hP
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => P.eval (‖v‖ ^ 2 / w ^ 2))
      (P.derivative.eval (‖v‖ ^ 2 / w ^ 2) • ((w ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ v))) v := by
    have h2 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (w ^ 2)⁻¹
    simp only [← div_eq_inv_mul] at h2
    exact (P.hasDerivAt _).comp_hasFDerivAt v h2
  have h3 := h1.mul (innerSL ℝ a).hasFDerivAt
  have h4 : fderiv ℝ (sonineTrial s kB T j a) v = _ := h3.fderiv
  have h5 : ⟪v, v ⨯ₑ₃ B⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_cross_left_self v B
  have h6 : ⟪a, v ⨯ₑ₃ B⟫_ℝ = ⟪B ⨯ₑ₃ a, v⟫_ℝ := by
    simp only [Space.inner_eq_three, Space.cross_apply_zero, Space.cross_apply_one,
      Space.cross_apply_two]
    ring
  rw [gradient, InnerProductSpace.toDual_symm_apply, h4, sonineTrial, ← hwdef, ← hP, ← h6]
  generalize v ⨯ₑ₃ B = y at h5 ⊢
  simp [h5]

/-- The moments of even order of the speed for a Maxwellian at rest. -/
private lemma integral_even_moments (hT : 0 < (T : ℝ)) (n : ℝ) :
    ∫ v, ‖v‖ ^ 2 * maxwellian s.mass kB T n 0 v = 3 / 2 * n * thermalSpeed s.mass kB T ^ 2 ∧
      ∫ v, ‖v‖ ^ 4 * maxwellian s.mass kB T n 0 v = 15 / 4 * n * thermalSpeed s.mass kB T ^ 4 ∧
        ∫ v, ‖v‖ ^ 6 * maxwellian s.mass kB T n 0 v =
          105 / 8 * n * thermalSpeed s.mass kB T ^ 6 := by
  have h0 := integral_norm_pow_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT 0
  have h2 := integral_norm_pow_add_two_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT 0
  have h4 := integral_norm_pow_add_two_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT 2
  have h6 := integral_norm_pow_add_two_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT 4
  have hG : Real.Gamma (((0 : ℕ) + 3) / 2) / Real.Gamma (3 / 2) = 1 := by
    rw [Nat.cast_zero, zero_add]
    exact div_self (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hG] at h0
  simp only [sub_zero] at h0 h2 h4 h6
  norm_num at h0 h2 h4 h6
  rw [h0] at h2
  rw [h2] at h4
  rw [h4] at h6
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]; ring
  · rw [h4]; ring
  · rw [h6]; ring

/-- The integral of a polynomial `α + β |v|² + γ |v|⁴` times `⟪a, v⟫ ⟪b, v⟫` over a Maxwellian at
rest. -/
private lemma integral_maxwellian_mul_poly_inner (hT : 0 < (T : ℝ)) (n : ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) (α β γ : ℝ) :
    ∫ v, maxwellian s.mass kB T n 0 v *
      ((α + β * ‖v‖ ^ 2 + γ * ‖v‖ ^ 4) * (⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ)) =
        ⟪a, b⟫_ℝ / 3 * (α * (3 / 2 * n * thermalSpeed s.mass kB T ^ 2) +
          β * (15 / 4 * n * thermalSpeed s.mass kB T ^ 4) +
            γ * (105 / 8 * n * thermalSpeed s.mass kB T ^ 6)) := by
  obtain ⟨e2, e4, e6⟩ := integral_even_moments s kB hT n
  set w := thermalSpeed s.mass kB T with hwdef
  set M : ℝ → ℝ := fun r => n / (√Real.pi * w) ^ 3 * Real.exp (-(r ^ 2 / w ^ 2)) with hM
  have hMv (v : EuclideanSpace ℝ (Fin 3)) : maxwellian s.mass kB T n 0 v = M ‖v‖ := by
    simp only [maxwellian, sub_zero, hM, hwdef]
  simp only [hMv] at e2 e4 e6
  have hi (k : ℕ) : Integrable fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ (2 * k) * M ‖v‖ := by
    have hg : HasPolynomialGrowth fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ (2 * k) :=
      ⟨2 * k, 1, zero_le_one, fun v => by
        rw [norm_pow, norm_norm, one_mul]
        gcongr
        linarith⟩
    refine (integrable_maxwellian_mul s kB n 0 hT (by fun_prop) hg).congr
      (Eventually.of_forall fun v => ?_)
    simp only [hMv, mul_comm]
  simp only [hMv]
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 * ((α + β * ‖v‖ ^ 2 + γ * ‖v‖ ^ 4) * M ‖v‖) =
      α * (‖v‖ ^ (2 * 1) * M ‖v‖) + β * (‖v‖ ^ (2 * 2) * M ‖v‖) +
        γ * (‖v‖ ^ (2 * 3) * M ‖v‖) := by ring
  have h2 : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      α * (‖v‖ ^ (2 * 1) * M ‖v‖) + β * (‖v‖ ^ (2 * 2) * M ‖v‖) :=
    ((hi 1).const_mul α).add ((hi 2).const_mul β)
  have h3 : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      ‖v‖ ^ 2 * ((α + β * ‖v‖ ^ 2 + γ * ‖v‖ ^ 4) * M ‖v‖) := by
    simp only [h1]
    exact h2.add ((hi 3).const_mul γ)
  have h4 := integral_inner_mul_inner_mul_radial a b
    (g := fun r => (α + β * r ^ 2 + γ * r ^ 4) * M r) h3 (by fun_prop)
  have h5 (v : EuclideanSpace ℝ (Fin 3)) : M ‖v‖ * ((α + β * ‖v‖ ^ 2 + γ * ‖v‖ ^ 4) *
      (⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ)) = ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ *
        ((α + β * ‖v‖ ^ 2 + γ * ‖v‖ ^ 4) * M ‖v‖) := by ring
  simp only [h5, h4, h1]
  rw [integral_add h2 ((hi 3).const_mul γ), integral_add ((hi 1).const_mul α)
    ((hi 2).const_mul β), integral_const_mul, integral_const_mul, integral_const_mul]
  norm_num only [e2, e4, e6]

/-- The pairing of the first two trial functions with the Maxwellian weight. The functions with
different polynomials are orthogonal. -/
lemma integral_sonineTrial_mul_sonineTrial (hT : 0 < (T : ℝ)) (n : ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, maxwellian s.mass kB T n 0 v * (sonineTrial s kB T 0 b v * sonineTrial s kB T 0 a v) =
      n * thermalSpeed s.mass kB T ^ 2 / 2 * ⟪a, b⟫_ℝ) ∧
    (∫ v, maxwellian s.mass kB T n 0 v *
      (sonineTrial s kB T 0 b v * sonineTrial s kB T 1 a v) = 0) ∧
    (∫ v, maxwellian s.mass kB T n 0 v *
      (sonineTrial s kB T 1 b v * sonineTrial s kB T 0 a v) = 0) ∧
    ∫ v, maxwellian s.mass kB T n 0 v * (sonineTrial s kB T 1 b v * sonineTrial s kB T 1 a v) =
      5 / 2 * (n * thermalSpeed s.mass kB T ^ 2 / 2) * ⟪a, b⟫_ℝ := by
  have hw := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  set w := thermalSpeed s.mass kB T with hwdef
  have hQ := integral_maxwellian_mul_poly_inner s kB hT n a b
  simp only [sonineTrial_zero, sonineTrial_one, ← hwdef]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans
      ((hQ 1 0 0).trans ?_)
    · field_simp
      ring
    · field_simp
      ring
  · refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans
      ((hQ (5 / 2) (-(w ^ 2)⁻¹) 0).trans ?_)
    · field_simp
      ring
    · field_simp
      ring
  · refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans
      ((hQ (5 / 2) (-(w ^ 2)⁻¹) 0).trans ?_)
    · field_simp
      ring
    · field_simp
      ring
  · refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans
      ((hQ (25 / 4) (-(5 * (w ^ 2)⁻¹)) ((w ^ 4)⁻¹)).trans ?_)
    · field_simp
      ring
    · field_simp
      ring

end Plasma
