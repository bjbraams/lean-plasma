/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Collisions.SonineMatrix
public import Plasma.Transport.LorentzConductivity
public import Plasma.VectorCalculus.AxisymmetricMap
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
/-!

# Electron transport in the thirteen-moment approximation

The conductivity and the thermoelectric coefficients from two Sonine polynomials.

## i. Overview

The transport coefficients of the electrons follow from the kinetic equation of first order for the
perturbation `h` in the distribution function `M (1 + h)`, in the frame of the ions. It contains
the collisions between electrons, described by the linearized Landau operator, the collisions with
heavy ions, described by the Lorentz operator with the collision frequency `C / |v|³`, the gyration
in the magnetic field, and as the source the force and the gradients of pressure and temperature.

In the thirteen-moment approximation `h` is restricted to the functions
`h = A₀ ⬝ v + (5/2 - |v|² / v_T²) (A₁ ⬝ v)`, and the equation is imposed in the weak form with the
same test functions. This is the truncation after two Sonine polynomials for the vector part of the
distribution function. The vectors `U = v_T² A₀ / 2` and `W = v_T² A₁ / 2` are the mean velocity and
`-2 q / (5 p)` for the heat flux `q` and the pressure `p`. The integrals are calculated, and the
equation becomes equivalent to
`U + (3/2) W + ω b ⨯ U = -(∇p / n - F) / (m ν)`,
`(3/2) U + (13/4 + √2 / Z) W + (5/2) ω b ⨯ W = 5 ∇(k_B T) / (2 m ν)`.
Here `ν` is the collision frequency for the friction of a shifted Maxwellian, `Z` is the charge
number of the ions and `ω = q B / (m ν)` has the sign of the charge. The external force `F` includes
the electric force.

These equations are solved for any strength of the magnetic field. The four response functions are
maps with the symmetry of the magnetic field. The relations for friction and heat flux in terms of
the mean velocity and the temperature gradient contain the friction coefficient, the thermal force,
the thermoelectric heat flux and the heat conduction. The coefficients of the thermal force and of
the thermoelectric heat flux are equal up to a factor of the temperature, as required by the
reciprocal relations.

The approximation is not exact. For ions of high charge the conductivity along the magnetic field is
`13/4` in units of `n q² / (m ν)`, whereas the exact value for the Lorentz model is `32 / (3 π)`,
which is larger by four percent. The error of the heat conduction at low `Z` is larger, and a third
Sonine polynomial is necessary there. The ions are infinitely heavy, the mean velocity and the
gradients are small, and the viscosity is not included.

## ii. Key results

- `Plasma.IsThirteenMomentSolution` : The projected kinetic equation.
- `Plasma.isThirteenMomentSolution_iff` : The equivalent balance of momentum and heat flux.
- `Plasma.integral_thirteenMoment_heatFlux`, `Plasma.integral_thirteenMoment_friction` : The heat
  flux and the friction as moments.
- `Plasma.isThirteenMomentBalance_iff` : The inversion for any strength of the magnetic field.
- `Plasma.IsThirteenMomentBalance.heatFlux_friction` : Friction, thermal force, thermoelectric heat
  flux and heat conduction.
- `Plasma.IsThirteenMomentBalance.entropyProduction_pos` : The entropy production is positive.
- `Plasma.IsThirteenMomentBalance.parallel_current` : The conductivity along the magnetic field.
- `Plasma.thirteenMoment_lt_lorentzConductivity` : The comparison with the Lorentz model.

## iii. Table of contents

- A. The projected kinetic equation
- B. The balance of momentum and heat flux
- C. The fluxes
- D. The inversion
- E. The transport coefficients

## iv. References

* S. I. Braginskii, Transport processes in a plasma. [ref: braginskii_1965]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
* L. Spitzer and R. Härm, Transport phenomena in a completely ionized gas.
  [ref: spitzer_haerm_1953]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 36 and 37, for the
  friction, the thermal force and the heat flux of the electrons in a strong field.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open InnerProductSpace MeasureTheory Filter Matrix Space Topology

variable (s : Species) (kB : BoltzmannConstant) {T : Temperature} (hT : 0 < (T : ℝ))
  {n κ C : ℝ}

/-!

## A. The projected kinetic equation

-/

/-- The perturbation `(A₀ ⬝ v) + (5/2 - |v|² / v_T²) (A₁ ⬝ v)` with two vectors of coefficients. -/
noncomputable def thirteenMomentTrial (T : Temperature) (A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    trialSpace Unit :=
  sonineElement s kB T 0 A₀ + sonineElement s kB T 1 A₁

/-- The kinetic equation of first order for the electrons in the frame of the ions, projected on the
first two trial functions. The distribution function is `M (1 + h)`. The terms on the left hand side
are the collisions between electrons with the coefficient `κ`, the collisions with heavy ions with
the collision frequency `C / |v|³`, and the gyration in the magnetic field `B`. The vector `X` is
`∇p / n - F` for the external force `F` on an electron, and `G` is the gradient of `k_B T`. -/
def IsThirteenMomentSolution (n κ C : ℝ) (B X G : EuclideanSpace ℝ (Fin 3))
    (h : trialSpace Unit) : Prop :=
  ∀ j : Fin 2, ∀ b : EuclideanSpace ℝ (Fin 3),
    collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0 h
        (sonineElement s kB T j b) +
      (∫ v, s.maxwellian kB T n 0 v *
        (sonineTrial s kB T j b v * lorentzOperator (fun r => C / r ^ 3) (h.1 ()) v)) -
      (∫ v, s.maxwellian kB T n 0 v *
        (sonineTrial s kB T j b v * (s.charge / s.mass * ⟪gradient (h.1 ()) v, v ⨯ₑ₃ B⟫_ℝ))) =
    ∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b v *
      ((⟪X, v⟫_ℝ + (‖v‖ ^ 2 / s.thermalSpeed kB T ^ 2 - 5 / 2) * ⟪G, v⟫_ℝ) / (kB * T)))

/-- The trial functions are twice continuously differentiable. -/
private lemma contDiff_sonineTrial (j : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (sonineTrial s kB T j a) := by
  have h1 : ContDiff ℝ 2 fun v : EuclideanSpace ℝ (Fin 3) =>
      ‖v‖ ^ 2 / s.thermalSpeed kB T ^ 2 := (contDiff_id.norm_sq ℝ).div_const _
  have h2 : ContDiff ℝ 2 fun v : EuclideanSpace ℝ (Fin 3) =>
      (soninePolynomial (3 / 2) j).eval (‖v‖ ^ 2 / s.thermalSpeed kB T ^ 2) := by
    have h3 := ((soninePolynomial (3 / 2) j).contDiff_aeval (𝕜 := ℝ) 2).comp h1
    simp only [Polynomial.coe_aeval_eq_eval] at h3
    exact h3
  exact h2.mul (contDiff_const.inner ℝ contDiff_id)

/-- The Lorentz operator is additive. -/
private lemma lorentzOperator_add (ν : ℝ → ℝ) {h k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k) (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzOperator ν (fun v => h v + k v) v = lorentzOperator ν h v + lorentzOperator ν k v := by
  have hcross (i : Fin 3) : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) =>
      EuclideanSpace.single i (1 : ℝ) ⨯ₑ₃ v := by
    refine contDiff_euclidean.mpr fun l => ?_
    fin_cases l <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
        cross_apply_two]
      fun_prop
  have hd {h k : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : Differentiable ℝ h)
      (hk : Differentiable ℝ k) (i : Fin 3) :
      rotationDeriv i (fun v => h v + k v) =
        fun v => rotationDeriv i h v + rotationDeriv i k v := by
    funext v
    rw [rotationDeriv, fderiv_fun_add (hh v) (hk v)]
    rfl
  have hr {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ 2 h) (i : Fin 3) :
      Differentiable ℝ (rotationDeriv i h) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply (hcross i)).differentiable one_ne_zero
  simp only [lorentzOperator, hd (hh.differentiable two_ne_zero) (hk.differentiable two_ne_zero),
    hd (hr hh _) (hr hk _), Finset.sum_add_distrib]
  ring

/-- The matrix elements of the Lorentz operator for a sum of two trial functions. -/
private lemma integral_mul_lorentz_thirteenMomentTrial (hT : 0 < (T : ℝ)) (hC : C ≠ 0)
    (A₀ A₁ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) (b' : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
        lorentzOperator (fun r => C / r ^ 3) ((thirteenMomentTrial s kB T A₀ A₁).1 ()) v) =
      (∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
        lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T 0 A₀) v)) +
      ∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
        lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T 1 A₁) v) := by
  rw [← integral_add (integrable_sonineTrial_mul_lorentzOperator s kB hT hC n j 0 A₀ b')
    (integrable_sonineTrial_mul_lorentzOperator s kB hT hC n j 1 A₁ b')]
  congr 1
  funext v
  have h1 := lorentzOperator_add (fun r => C / r ^ 3) (contDiff_sonineTrial s kB (T := T) 0 A₀)
    (contDiff_sonineTrial s kB (T := T) 1 A₁) v
  change _ * (_ * lorentzOperator _ (fun v => sonineTrial s kB T 0 A₀ v +
    sonineTrial s kB T 1 A₁ v) v) = _
  rw [h1]
  ring

/-!

## B. The balance of momentum and heat flux

-/

/-- The equations of the thirteen-moment approximation for the mean velocity `U` and the vector `W`,
which is `-2 q / (5 p)` for the heat flux `q`. The magnetic field has the direction `b`, and `ω` is
the ratio of the gyrofrequency and the collision frequency. -/
def IsThirteenMomentBalance (α ω : ℝ) (b f g U W : EuclideanSpace ℝ (Fin 3)) : Prop :=
  U + (3 / 2 : ℝ) • W + ω • (b ⨯ₑ₃ U) = f ∧
    (3 / 2 : ℝ) • U + α • W + (5 / 2 * ω) • (b ⨯ₑ₃ W) = g

/-- The matrix element `13/4 + √2 / Z` of the thirteen-moment approximation. The first term is due
to collisions of electrons with ions of charge number `Z`, the second term to collisions between
electrons. -/
noncomputable def heatFrictionCoeff (Z : ℝ) : ℝ := 13 / 4 + √2 / Z

/-- Two vectors are equal if their inner products with all vectors agree. -/
private lemma eq_iff_forall_inner {x y : EuclideanSpace ℝ (Fin 3)} :
    x = y ↔ ∀ b, ⟪x, b⟫_ℝ = ⟪y, b⟫_ℝ :=
  ⟨fun h _ => by rw [h], fun h => ext_inner_right ℝ h⟩

/-- The energy `k_B T` in terms of the thermal speed. -/
private lemma boltzmann_mul_temperature_eq (T : Temperature) :
    kB * (T : ℝ) = s.mass * s.thermalSpeed kB T ^ 2 / 2 := by
  have hm := s.mass_pos
  rw [s.thermalSpeed_sq]
  field_simp

/-- The product of two trial functions is integrable with a Maxwellian weight. -/
private lemma integrable_sonineTrial_mul_sonineTrial (hT : 0 < (T : ℝ)) (n : ℝ) (j k : ℕ)
    (a b' : EuclideanSpace ℝ (Fin 3)) : Integrable fun v =>
      s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v * sonineTrial s kB T k a v) := by
  have h1 := (isTrialFunction_sonineTrial s kB (T := T) j b').mul
    (isTrialFunction_sonineTrial s kB (T := T) k a)
  exact integrable_maxwellian_mul s kB n 0 hT h1.contDiff.continuous.measurable h1.growth

/-- The projection of a combination of the first two trial functions on a trial function. -/
private lemma integral_sonineTrial_mul_add (hT : 0 < (T : ℝ)) (n : ℝ) (j : ℕ) (c₀ c₁ : ℝ)
    (a₀ a₁ b' : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
        (c₀ * sonineTrial s kB T 0 a₀ v + c₁ * sonineTrial s kB T 1 a₁ v)) =
      c₀ * (∫ v, s.maxwellian kB T n 0 v *
          (sonineTrial s kB T j b' v * sonineTrial s kB T 0 a₀ v)) +
        c₁ * ∫ v, s.maxwellian kB T n 0 v *
          (sonineTrial s kB T j b' v * sonineTrial s kB T 1 a₁ v) := by
  have hi := integrable_sonineTrial_mul_sonineTrial s kB hT n j
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 0 a₀ b').const_mul c₀) ((hi 1 a₁ b').const_mul c₁)]
  congr 1
  funext v
  ring

/-- The gyration in the magnetic field `B` replaces the coefficients `A` of the two trial functions
by the vector products of `B` and `A`. -/
private lemma inner_gradient_thirteenMomentTrial_cross (B A₀ A₁ v : EuclideanSpace ℝ (Fin 3)) :
    s.charge / s.mass * ⟪gradient ((thirteenMomentTrial s kB T A₀ A₁).1 ()) v, v ⨯ₑ₃ B⟫_ℝ =
      s.charge / s.mass * sonineTrial s kB T 0 (B ⨯ₑ₃ A₀) v +
        s.charge / s.mass * sonineTrial s kB T 1 (B ⨯ₑ₃ A₁) v := by
  have h1 := (isTrialFunction_sonineTrial s kB (T := T) 0 A₀).gradient_add
    (isTrialFunction_sonineTrial s kB (T := T) 1 A₁) v
  change _ * ⟪gradient (fun v => sonineTrial s kB T 0 A₀ v + sonineTrial s kB T 1 A₁ v) v, _⟫_ℝ
    = _
  rw [h1, inner_add_left, inner_gradient_sonineTrial_cross, inner_gradient_sonineTrial_cross]
  ring

/-- Collisions between electrons conserve the momentum, so that only the second trial function
contributes to the collision form. -/
private lemma collisionForm_thirteenMomentTrial (n κ : ℝ) (A₀ A₁ b' : EuclideanSpace ℝ (Fin 3))
    (j : ℕ) :
    collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0
        (thirteenMomentTrial s kB T A₀ A₁) (sonineElement s kB T j b') =
      collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0
        (sonineElement s kB T 1 A₁) (sonineElement s kB T j b') := by
  rw [thirteenMomentTrial, map_add, LinearMap.add_apply,
    collisionForm_comm _ _ _ _ _ _ (sonineElement s kB T 0 A₀),
    collisionForm_sonineElement_zero s kB hT, zero_add]

/-- The projected kinetic equation in terms of the matrix elements of the collision operators and
the inner products of the trial functions. -/
private lemma isThirteenMomentSolution_iff_matrix (hC : C ≠ 0)
    (B X G A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    IsThirteenMomentSolution s kB hT n κ C B X G (thirteenMomentTrial s kB T A₀ A₁) ↔
      ∀ j : Fin 2, ∀ b' : EuclideanSpace ℝ (Fin 3),
        collisionForm (fun _ : Unit => s) (fun _ _ => κ) kB hT (fun _ => n) 0
            (sonineElement s kB T 1 A₁) (sonineElement s kB T j b') +
          ((∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
            lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T 0 A₀) v)) +
          ∫ v, s.maxwellian kB T n 0 v * (sonineTrial s kB T j b' v *
            lorentzOperator (fun r => C / r ^ 3) (sonineTrial s kB T 1 A₁) v)) -
          (s.charge / s.mass * (∫ v, s.maxwellian kB T n 0 v *
            (sonineTrial s kB T j b' v * sonineTrial s kB T 0 (B ⨯ₑ₃ A₀) v)) +
          s.charge / s.mass * ∫ v, s.maxwellian kB T n 0 v *
            (sonineTrial s kB T j b' v * sonineTrial s kB T 1 (B ⨯ₑ₃ A₁) v)) =
        (kB * (T : ℝ))⁻¹ * (∫ v, s.maxwellian kB T n 0 v *
            (sonineTrial s kB T j b' v * sonineTrial s kB T 0 X v)) +
          -(kB * (T : ℝ))⁻¹ * ∫ v, s.maxwellian kB T n 0 v *
            (sonineTrial s kB T j b' v * sonineTrial s kB T 1 G v) := by
  have hS (v : EuclideanSpace ℝ (Fin 3)) :
      (⟪X, v⟫_ℝ + (‖v‖ ^ 2 / s.thermalSpeed kB T ^ 2 - 5 / 2) * ⟪G, v⟫_ℝ) / (kB * T) =
        (kB * (T : ℝ))⁻¹ * sonineTrial s kB T 0 X v +
          -(kB * (T : ℝ))⁻¹ * sonineTrial s kB T 1 G v := by
    rw [sonineTrial_zero, sonineTrial_one]
    ring
  simp only [IsThirteenMomentSolution, integral_mul_lorentz_thirteenMomentTrial s kB hT hC, hS,
    inner_gradient_thirteenMomentTrial_cross, integral_sonineTrial_mul_add s kB hT,
    collisionForm_thirteenMomentTrial s kB hT]

/-- The projected kinetic equation is equivalent to two vector equations, the balance of momentum
and the balance of the heat flux. The ions have the charge number `Z` and the density `n / Z`, so
that `C = 2 Z κ n / m²`. The mean velocity is `U = v_T² A₀ / 2`, and `W = v_T² A₁ / 2`. -/
lemma isThirteenMomentSolution_iff (hn : 0 < n) (hC : C ≠ 0) {Z : ℝ} (hZ : 0 < Z)
    (hκ : C = 2 * Z * κ * n / s.mass ^ 2) (B₀ : ℝ) (b X G A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    IsThirteenMomentSolution s kB hT n κ C (B₀ • b) X G (thirteenMomentTrial s kB T A₀ A₁) ↔
      IsThirteenMomentBalance (heatFrictionCoeff Z)
        (s.charge * B₀ / (s.mass * s.lorentzFrictionFrequency kB T C)) b
        (-(s.mass * s.lorentzFrictionFrequency kB T C)⁻¹ • X)
        ((5 / 2 * (s.mass * s.lorentzFrictionFrequency kB T C)⁻¹) • G)
        ((s.thermalSpeed kB T ^ 2 / 2) • A₀) ((s.thermalSpeed kB T ^ 2 / 2) • A₁) := by
  have hm := s.mass_pos
  have hw := s.thermalSpeed_pos kB T hT
  have hkT := boltzmann_mul_temperature_eq s kB T
  have hp0 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hν : s.lorentzFrictionFrequency kB T C =
      4 * C / (3 * √Real.pi * s.thermalSpeed kB T ^ 3) := rfl
  have hν0 : s.lorentzFrictionFrequency kB T C ≠ 0 := by
    rw [hν]
    positivity
  have hc : -(n * s.lorentzFrictionFrequency kB T C) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hn.ne' hν0)
  have hκ' : κ = C * s.mass ^ 2 / (2 * Z * n) := by
    rw [hκ]
    field_simp
  obtain ⟨e00, e01, e11⟩ := integral_exp_mul_sonine
  have e10 := e01
  simp only [mul_comm (Polynomial.eval _ (soninePolynomial (3 / 2) 0))] at e10
  have hlor := integral_sonineTrial_mul_lorentzOperator s kB (n := n) hT hC
  have hgram := integral_sonineTrial_mul_sonineTrial s kB hT n
  rw [isThirteenMomentSolution_iff_matrix s kB hT hC, Fin.forall_fin_two, IsThirteenMomentBalance,
    eq_iff_forall_inner, eq_iff_forall_inner]
  refine and_congr (forall_congr' fun b' => ?_) (forall_congr' fun b' => ?_)
  · simp only [Fin.val_zero]
    rw [collisionForm_sonineElement_zero s kB hT, hlor, hlor, e00, e01, (hgram _ b').1,
      (hgram _ b').2.1, (hgram _ b').1, (hgram _ b').2.1]
    simp only [inner_add_left, real_inner_smul_left, cross_smul_left, cross_smul_right]
    rw [hkT]
    rw [← sub_eq_zero,
      ← sub_eq_zero (b := -(s.mass * s.lorentzFrictionFrequency kB T C)⁻¹ * ⟪X, b'⟫_ℝ)]
    refine Iff.trans ?_ (mul_eq_zero_iff_left hc)
    refine Eq.congr_left ?_
    generalize ⟪b ⨯ₑ₃ A₀, b'⟫_ℝ = z
    rw [hν]
    field_simp
    ring
  · simp only [Fin.val_one]
    rw [collisionForm_sonineElement_one s kB hT, hlor, hlor, e10, e11, (hgram _ b').2.2.1,
      (hgram _ b').2.2.2, (hgram _ b').2.2.1, (hgram _ b').2.2.2]
    simp only [inner_add_left, real_inner_smul_left, cross_smul_left, cross_smul_right]
    rw [hkT]
    rw [← sub_eq_zero,
      ← sub_eq_zero (b := 5 / 2 * (s.mass * s.lorentzFrictionFrequency kB T C)⁻¹ * ⟪G, b'⟫_ℝ)]
    refine Iff.trans ?_ (mul_eq_zero_iff_left hc)
    refine Eq.congr_left ?_
    generalize ⟪b ⨯ₑ₃ A₁, b'⟫_ℝ = z
    rw [hν, hκ', heatFrictionCoeff]
    field_simp
    ring

/-!

## C. The fluxes

-/

/-- The vector `U` is the mean velocity of the electrons. -/
lemma integral_thirteenMoment_velocity (hT : 0 < (T : ℝ)) (n : ℝ)
    (e A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.maxwellian kB T n 0 v * (⟪e, v⟫_ℝ * (thirteenMomentTrial s kB T A₀ A₁).1 () v) =
      n * ⟪e, (s.thermalSpeed kB T ^ 2 / 2) • A₀⟫_ℝ := by
  obtain ⟨h1, -, -, -⟩ := integral_sonineTrial_mul_sonineTrial s kB hT n A₀ e
  obtain ⟨-, h2, -, -⟩ := integral_sonineTrial_mul_sonineTrial s kB hT n A₁ e
  have hi (k : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :=
    integrable_sonineTrial_mul_sonineTrial s kB hT n 0 k a e
  have h3 (v : EuclideanSpace ℝ (Fin 3)) : s.maxwellian kB T n 0 v *
      (⟪e, v⟫_ℝ * (thirteenMomentTrial s kB T A₀ A₁).1 () v) =
      s.maxwellian kB T n 0 v * (sonineTrial s kB T 0 e v * sonineTrial s kB T 0 A₀ v) +
        s.maxwellian kB T n 0 v * (sonineTrial s kB T 0 e v * sonineTrial s kB T 1 A₁ v) := by
    rw [← mul_add, ← mul_add, sonineTrial_zero _ _ e]
    rfl
  simp only [h3]
  rw [integral_add (hi 0 A₀) (hi 1 A₁), h1, h2, real_inner_smul_right, real_inner_comm]
  ring

/-- The flux of the energy `m |v|² / 2 - 5 k_B T / 2` is `-5 p W / 2` with the pressure
`p = n k_B T`. -/
lemma integral_thirteenMoment_heatFlux (hT : 0 < (T : ℝ)) (n : ℝ)
    (e A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.maxwellian kB T n 0 v * ((s.mass * ‖v‖ ^ 2 / 2 - 5 / 2 * (kB * T)) * ⟪e, v⟫_ℝ *
        (thirteenMomentTrial s kB T A₀ A₁).1 () v) =
      -(5 / 2 * (n * (kB * T))) * ⟪e, (s.thermalSpeed kB T ^ 2 / 2) • A₁⟫_ℝ := by
  obtain ⟨-, -, h1, -⟩ := integral_sonineTrial_mul_sonineTrial s kB hT n A₀ e
  obtain ⟨-, -, -, h2⟩ := integral_sonineTrial_mul_sonineTrial s kB hT n A₁ e
  have hm := s.mass_pos
  have hw := s.thermalSpeed_pos kB T hT
  have hkT := boltzmann_mul_temperature_eq s kB T
  have hi (k : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :=
    integrable_sonineTrial_mul_sonineTrial s kB hT n 1 k a e
  have h3 (v : EuclideanSpace ℝ (Fin 3)) : s.maxwellian kB T n 0 v *
      ((s.mass * ‖v‖ ^ 2 / 2 - 5 / 2 * (kB * T)) * ⟪e, v⟫_ℝ *
        (thirteenMomentTrial s kB T A₀ A₁).1 () v) =
      -(kB * (T : ℝ)) * (s.maxwellian kB T n 0 v *
          (sonineTrial s kB T 1 e v * sonineTrial s kB T 0 A₀ v) +
        s.maxwellian kB T n 0 v * (sonineTrial s kB T 1 e v * sonineTrial s kB T 1 A₁ v)) := by
    have h4 : (thirteenMomentTrial s kB T A₀ A₁).1 () v =
      sonineTrial s kB T 0 A₀ v + sonineTrial s kB T 1 A₁ v := rfl
    rw [h4, sonineTrial_one _ _ e, hkT]
    field_simp
    ring
  simp only [h3]
  rw [integral_const_mul, integral_add (hi 0 A₀) (hi 1 A₁), h1, h2, real_inner_smul_right,
    real_inner_comm]
  ring

/-- The friction force of the ions on the electrons. It consists of a part opposite to the mean
velocity and a part that depends on the heat flux, since faster electrons collide less. -/
lemma integral_thirteenMoment_friction (hT : 0 < (T : ℝ)) (n : ℝ) (hC : C ≠ 0)
    (e A₀ A₁ : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.maxwellian kB T n 0 v * (⟪e, v⟫_ℝ *
        lorentzOperator (fun r => C / r ^ 3) ((thirteenMomentTrial s kB T A₀ A₁).1 ()) v) =
      -(n * s.lorentzFrictionFrequency kB T C) *
        ⟪e, (s.thermalSpeed kB T ^ 2 / 2) • A₀ +
          (3 / 2 : ℝ) • (s.thermalSpeed kB T ^ 2 / 2) • A₁⟫_ℝ := by
  have hw := s.thermalSpeed_pos kB T hT
  have hp0 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  obtain ⟨e00, e01, -⟩ := integral_exp_mul_sonine
  have h1 := integral_mul_lorentz_thirteenMomentTrial s kB hT (n := n) hC A₀ A₁ 0 e
  rw [integral_sonineTrial_mul_lorentzOperator s kB hT hC,
    integral_sonineTrial_mul_lorentzOperator s kB hT hC, e00, e01] at h1
  simp only [sonineTrial_zero] at h1
  rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm e A₀, real_inner_comm e A₁, Species.lorentzFrictionFrequency]
  field_simp
  ring

/-!

## D. The inversion

-/

section Inversion

variable {b : EuclideanSpace ℝ (Fin 3)}

/-- The linear maps with the symmetry of the magnetic field form a commutative ring. A map is
represented by a real number, the factor for the component along `b`, and a complex number, the
factor for the components across `b`. The rotation through a right angle corresponds to `i`. -/
noncomputable def axisymmetricHom (hb : ‖b‖ = 1) :
    ℝ × ℂ →+* (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun c :=
    { toFun := axisymmetricMap b c.1 c.2.re c.2.im
      map_add' := fun x y => by
        have h (x y : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x + y) = b ⨯ₑ₃ x + b ⨯ₑ₃ y := by
          simp [map_add]
        simp only [axisymmetricMap, inner_add_right, h]
        module
      map_smul' := fun r x => by
        simp only [axisymmetricMap, real_inner_smul_right, cross_smul_right, RingHom.id_apply]
        module }
  map_one' := by
    ext1 x
    change axisymmetricMap b 1 1 0 x = x
    simp [axisymmetricMap]
  map_zero' := by
    ext1 x
    change axisymmetricMap b 0 0 0 x = 0
    simp [axisymmetricMap]
  map_add' c d := by
    ext1 x
    change axisymmetricMap b (c.1 + d.1) (c.2.re + d.2.re) (c.2.im + d.2.im) x =
      axisymmetricMap b c.1 c.2.re c.2.im x + axisymmetricMap b d.1 d.2.re d.2.im x
    simp only [axisymmetricMap]
    module
  map_mul' c d := by
    ext1 x
    change axisymmetricMap b (c.1 * d.1) (c.2 * d.2).re (c.2 * d.2).im x =
      axisymmetricMap b c.1 c.2.re c.2.im (axisymmetricMap b d.1 d.2.re d.2.im x)
    rw [Complex.mul_re, Complex.mul_im]
    have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have h3 : ⟪b, b ⨯ₑ₃ x⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left_self]
    have h4 : b ⨯ₑ₃ (b ⨯ₑ₃ x) = ⟪b, x⟫_ℝ • b - x := by
      rw [cross_anticomm, cross_cross_eq, h1, one_smul, real_inner_comm b x, neg_sub]
    have h5 (x y z : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x + y + z) =
        b ⨯ₑ₃ x + b ⨯ₑ₃ y + b ⨯ₑ₃ z := by simp [map_add]
    have h6 (x y : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x - y) = b ⨯ₑ₃ x - b ⨯ₑ₃ y := by
      simp [map_sub]
    simp only [axisymmetricMap, h5, h6, cross_smul_right, cross_self_eq_zero, h4,
      inner_add_right, inner_sub_right, real_inner_smul_right, h1, h3]
    module

/-- The value of the linear map. -/
lemma axisymmetricHom_apply (hb : ‖b‖ = 1) (c : ℝ × ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisymmetricHom hb c x = axisymmetricMap b c.1 c.2.re c.2.im x := rfl

/-- The sum of a multiple of the identity and the gyration. -/
lemma axisymmetricHom_gyration (hb : ‖b‖ = 1) (r ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisymmetricHom hb (r, ⟨r, ω⟩) x = r • x + ω • (b ⨯ₑ₃ x) := by
  rw [axisymmetricHom_apply, axisymmetricMap]
  module

/-- The determinant of the equations across the magnetic field, as a complex number. -/
noncomputable def thirteenMomentDet (α ω : ℝ) : ℂ := ⟨1, ω⟩ * ⟨α, 5 / 2 * ω⟩ - 9 / 4

/-- The determinant has no zeros for real values of the ratio of the frequencies. -/
lemma thirteenMomentDet_ne_zero {α : ℝ} (hα : 9 / 4 < α) (ω : ℝ) : thirteenMomentDet α ω ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  norm_num [thirteenMomentDet] at h1 h2
  have h3 : ω * (α + 5 / 2) = 0 := by linarith
  have h4 : ω = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
  rw [h4] at h1
  linarith

/-- Cramer's rule for two linear equations with a symmetric matrix `a, k, k, d`, in which the
entries are elements of a commutative ring `K` of linear maps and the determinant has the inverse
`r`. -/
private lemma ringHom_add_eq_iff {K E : Type*} [CommRing K] [AddCommGroup E] [Module ℝ E]
    (R : K →+* (E →ₗ[ℝ] E)) {a d k r : K} (hdet : r * (a * d - k * k) = 1) (f g U W : E) :
    R a U + R k W = f ∧ R k U + R d W = g ↔
      U = R (r * d) f - R (r * k) g ∧ W = R (r * a) g - R (r * k) f := by
  have hcomp (c c' : K) (x : E) : R c (R c' x) = R (c * c') x := by
    rw [map_mul]
    rfl
  have hone (x : E) : R 1 x = x := by
    rw [map_one]
    rfl
  have hsub (c c' : K) (x : E) : R c x - R c' x = R (c - c') x := by
    rw [map_sub]
    rfl
  have hadd (c c' : K) (x : E) : R c x + R c' x = R (c + c') x := by
    rw [map_add]
    rfl
  have hzero (x : E) : R 0 x = 0 := by
    rw [map_zero]
    rfl
  constructor
  · rintro ⟨rfl, rfl⟩
    simp only [map_add, hcomp]
    constructor
    · rw [add_sub_add_comm, hsub, hsub, show r * d * a - r * k * k = r * (a * d - k * k) by ring,
        show r * d * k - r * k * d = 0 by ring, hdet, hone, hzero, add_zero]
    · rw [add_sub_add_comm, hsub, hsub, show r * a * d - r * k * k = r * (a * d - k * k) by ring,
        show r * a * k - r * k * a = 0 by ring, hdet, hone, hzero, zero_add]
  · rintro ⟨rfl, rfl⟩
    simp only [map_sub, hcomp]
    constructor
    · rw [show a * (r * d) = r * (a * d - k * k) + k * (r * k) by ring,
        show k * (r * a) = a * (r * k) by ring, hdet, ← hadd, hone]
      abel
    · rw [show d * (r * a) = r * (a * d - k * k) + k * (r * k) by ring,
        show k * (r * d) = d * (r * k) by ring, hdet, ← hadd, hone]
      abel

/-- The inversion of the thirteen-moment equations. All four response functions have the symmetry of
the magnetic field, and the two cross coefficients are equal. -/
lemma isThirteenMomentBalance_iff (hb : ‖b‖ = 1) {α : ℝ} (hα : 9 / 4 < α) (ω : ℝ)
    (f g U W : EuclideanSpace ℝ (Fin 3)) :
    IsThirteenMomentBalance α ω b f g U W ↔
      U = axisymmetricHom hb (α / (α - 9 / 4), ⟨α, 5 / 2 * ω⟩ / thirteenMomentDet α ω) f -
          axisymmetricHom hb (3 / 2 / (α - 9 / 4), 3 / 2 / thirteenMomentDet α ω) g ∧
        W = axisymmetricHom hb (1 / (α - 9 / 4), ⟨1, ω⟩ / thirteenMomentDet α ω) g -
          axisymmetricHom hb (3 / 2 / (α - 9 / 4), 3 / 2 / thirteenMomentDet α ω) f := by
  have hD := thirteenMomentDet_ne_zero hα ω
  have hD' : α - 9 / 4 ≠ 0 := by linarith
  set D := thirteenMomentDet α ω with hDdef
  set a : ℝ × ℂ := (1, ⟨1, ω⟩) with ha
  set d : ℝ × ℂ := (α, ⟨α, 5 / 2 * ω⟩) with hd
  set k : ℝ × ℂ := (3 / 2, 3 / 2) with hk
  set r : ℝ × ℂ := ((α - 9 / 4)⁻¹, D⁻¹) with hr
  have hdet : r * (a * d - k * k) = 1 := by
    refine Prod.ext ?_ ?_
    · simp only [hr, ha, hd, hk, Prod.fst_mul, Prod.fst_sub, Prod.fst_one]
      rw [show 1 * α - 3 / 2 * (3 / 2) = α - 9 / 4 by ring, inv_mul_cancel₀ hD']
    · simp only [hr, ha, hd, hk, Prod.snd_mul, Prod.snd_sub, Prod.snd_one]
      have : (⟨1, ω⟩ : ℂ) * ⟨α, 5 / 2 * ω⟩ - 3 / 2 * (3 / 2) = D := by
        rw [hDdef, thirteenMomentDet]
        norm_num
      rw [this, inv_mul_cancel₀ hD]
  have e1 : ((α / (α - 9 / 4), ⟨α, 5 / 2 * ω⟩ / D) : ℝ × ℂ) = r * d := by
    simp [hr, hd, div_eq_inv_mul]
  have e2 : ((3 / 2 / (α - 9 / 4), 3 / 2 / D) : ℝ × ℂ) = r * k := by
    simp [hr, hk, div_eq_inv_mul]
  have e3 : ((1 / (α - 9 / 4), ⟨1, ω⟩ / D) : ℝ × ℂ) = r * a := by
    simp [hr, ha, div_eq_inv_mul]
  set R := axisymmetricHom hb with hR
  have hkx (x : EuclideanSpace ℝ (Fin 3)) : R k x = (3 / 2 : ℝ) • x := by
    have h1 : k = ((3 / 2 : ℝ), ⟨3 / 2, 0⟩) := by
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> norm_num [hk]
    rw [h1, hR, axisymmetricHom_gyration, zero_smul, add_zero]
  have hbal : IsThirteenMomentBalance α ω b f g U W ↔
      R a U + R k W = f ∧ R k U + R d W = g := by
    rw [IsThirteenMomentBalance, hkx, hkx, ha, hd, hR, axisymmetricHom_gyration,
      axisymmetricHom_gyration, one_smul]
    refine and_congr ?_ ?_
    · rw [add_right_comm]
    · rw [add_assoc]
  rw [hbal, e1, e2, e3]
  exact ringHom_add_eq_iff R hdet f g U W

/-- The balance of the heat flux determines `W` for a given mean velocity. This is the form in which
the friction and the heat flux are expressed by the mean velocity and the temperature gradient. -/
lemma IsThirteenMomentBalance.heat_eq (hb : ‖b‖ = 1) {α : ℝ} (hα : 0 < α) {ω : ℝ}
    {f g U W : EuclideanSpace ℝ (Fin 3)} (h : IsThirteenMomentBalance α ω b f g U W) :
    W = axisymmetricMap b (1 / α) (α / (α ^ 2 + (5 / 2 * ω) ^ 2))
      (-(5 / 2 * ω / (α ^ 2 + (5 / 2 * ω) ^ 2))) (g - (3 / 2 : ℝ) • U) := by
  have h1 : axisymmetricHom hb (α, ⟨α, 5 / 2 * ω⟩) W = g - (3 / 2 : ℝ) • U := by
    rw [axisymmetricHom_gyration, ← h.2]
    abel
  set N := α ^ 2 + (5 / 2 * ω) ^ 2 with hN
  have hN0 : N ≠ 0 := by positivity
  have h2 : ((1 / α, ⟨α / N, -(5 / 2 * ω / N)⟩) : ℝ × ℂ) * (α, ⟨α, 5 / 2 * ω⟩) = 1 := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [hα.ne']
    · simp only [Prod.snd_mul, Complex.mul_re, Prod.snd_one, Complex.one_re]
      field_simp
      rw [hN]
      ring
    · simp only [Prod.snd_mul, Complex.mul_im, Prod.snd_one, Complex.one_im]
      field_simp
      ring
  have h3 := congrArg (axisymmetricHom hb (1 / α, ⟨α / N, -(5 / 2 * ω / N)⟩)) h1
  rw [← mul_apply_eq_comp, ← map_mul, h2, map_one] at h3
  exact h3

/-- The entropy production is positive, `f ⬝ U + g ⬝ W > 0`. The magnetic field does not contribute
directly. -/
lemma IsThirteenMomentBalance.entropyProduction_pos {α ω : ℝ} (hα : 9 / 4 < α)
    {f g U W : EuclideanSpace ℝ (Fin 3)} (h : IsThirteenMomentBalance α ω b f g U W)
    (h0 : U ≠ 0 ∨ W ≠ 0) : 0 < ⟪f, U⟫_ℝ + ⟪g, W⟫_ℝ := by
  have h1 : ⟪f, U⟫_ℝ + ⟪g, W⟫_ℝ =
      ‖U + (3 / 2 : ℝ) • W‖ ^ 2 + (α - 9 / 4) * ‖W‖ ^ 2 := by
    rw [← h.1, ← h.2, norm_add_sq_real, norm_smul]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      inner_cross_right_self, real_inner_self_eq_norm_sq, real_inner_comm U W, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [h1]
  have hα' : 0 < α - 9 / 4 := by linarith
  rcases eq_or_ne W 0 with rfl | hW
  · have hU : U ≠ 0 := h0.resolve_right (by simp)
    have := norm_pos_iff.mpr hU
    simp only [smul_zero, add_zero, norm_zero]
    positivity
  · have := norm_pos_iff.mpr hW
    positivity

end Inversion

/-!

## E. The transport coefficients

-/

/-- The matrix element exceeds `13/4`, so that the truncated collision matrix is positive. -/
lemma heatFrictionCoeff_gt {Z : ℝ} (hZ : 0 < Z) : 13 / 4 < heatFrictionCoeff Z := by
  have : 0 < √2 / Z := by positivity
  rw [heatFrictionCoeff]
  linarith

/-- The heat flux `q = -5 p W / 2` and the friction force `R = -m n ν (U + 3 W / 2)` in terms of the
mean velocity `U` and the gradient `G` of the temperature. The response `r` is
`[A + (5 ω / 2) b ⨯]⁻¹` with the matrix element `A` for the heat flux. The part of `R` with `G` is
the thermal force, and the part of `q` with `U` is the thermoelectric heat flux. Their coefficients
`15 n / 4` and `15 p / 4` agree up to the factor of the temperature. -/
lemma IsThirteenMomentBalance.heatFlux_friction {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    {A ω n p m ν : ℝ} (hA : 0 < A) (hm : m ≠ 0) (hν : ν ≠ 0)
    {f G U W : EuclideanSpace ℝ (Fin 3)}
    (h : IsThirteenMomentBalance A ω b f ((5 / 2 * (m * ν)⁻¹) • G) U W)
    {r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hr : r = axisymmetricMap b (1 / A) (A / (A ^ 2 + (5 / 2 * ω) ^ 2))
      (-(5 / 2 * ω / (A ^ 2 + (5 / 2 * ω) ^ 2)))) :
    -(5 / 2 * p) • W = (15 / 4 * p) • r U - (25 / 4 * (p / (m * ν))) • r G ∧
      -(m * n * ν) • (U + (3 / 2 : ℝ) • W) =
        -(m * n * ν) • (U - (9 / 4 : ℝ) • r U) - (15 / 4 * n) • r G := by
  set c : ℝ × ℂ := (1 / A, ⟨A / (A ^ 2 + (5 / 2 * ω) ^ 2),
    -(5 / 2 * ω / (A ^ 2 + (5 / 2 * ω) ^ 2))⟩) with hc
  have hr' (x : EuclideanSpace ℝ (Fin 3)) : r x = axisymmetricHom hb c x := by
    rw [hr]
    rfl
  have hW : W = (5 / 2 * (m * ν)⁻¹) • r G - (3 / 2 : ℝ) • r U := by
    have h1 := h.heat_eq hb hA
    rw [← hr, hr', map_sub, map_smul, map_smul] at h1
    rw [hr', hr', h1]
  constructor
  · rw [hW]
    module
  · rw [hW]
    match_scalars <;> field_simp <;> ring

/-- The electric conductivity along the magnetic field in the thirteen-moment approximation, in
units of `n q² / (m ν)`. -/
noncomputable def parallelConductivityFactor (Z : ℝ) : ℝ :=
  heatFrictionCoeff Z / (heatFrictionCoeff Z - 9 / 4)

/-- The conductivity factor as a function of the charge number of the ions. -/
lemma parallelConductivityFactor_eq {Z : ℝ} (hZ : 0 < Z) :
    parallelConductivityFactor Z = (13 * Z + 4 * √2) / (4 * (Z + √2)) := by
  rw [parallelConductivityFactor, heatFrictionCoeff]
  have h1 : 0 < Z + √2 := by positivity
  have h2 : 13 / 4 + √2 / Z - 9 / 4 = (Z + √2) / Z := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- An electric field `E` along the magnetic field, without gradients of pressure and temperature,
drives the mean velocity `U = (q / (m ν)) E` times the conductivity factor. -/
lemma IsThirteenMomentBalance.parallel_current {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    {Z : ℝ} (hZ : 0 < Z) {ω c : ℝ} {U W : EuclideanSpace ℝ (Fin 3)}
    (h : IsThirteenMomentBalance (heatFrictionCoeff Z) ω b (c • b) 0 U W) :
    U = (parallelConductivityFactor Z * c) • b ∧
      W = (-(3 / 2 / (heatFrictionCoeff Z - 9 / 4)) * c) • b := by
  have hα : 9 / 4 < heatFrictionCoeff Z := by linarith [heatFrictionCoeff_gt hZ]
  have hpar (x y z : ℝ) : axisymmetricMap b x y z b = x • b := by
    rw [axisymmetricMap, real_inner_self_eq_norm_sq, hb, cross_self_eq_zero]
    simp
  obtain ⟨h1, h2⟩ := (isThirteenMomentBalance_iff hb hα ω _ _ _ _).mp h
  rw [map_zero, sub_zero, map_smul, axisymmetricHom_apply, hpar, smul_smul] at h1
  rw [map_zero, zero_sub, map_smul, axisymmetricHom_apply, hpar, smul_smul] at h2
  refine ⟨?_, ?_⟩
  · rw [h1, mul_comm]
    rfl
  · rw [h2, ← neg_smul]
    congr 1
    ring

/-- For ions of high charge the collisions between electrons are negligible and the conductivity
factor approaches `13/4`. -/
lemma tendsto_parallelConductivityFactor :
    Tendsto parallelConductivityFactor atTop (𝓝 (13 / 4)) := by
  have h1 : Tendsto (fun Z : ℝ => 13 / 4 + √2 / Z) atTop (𝓝 (13 / 4 + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add _
  have h2 := h1.div (h1.sub_const (9 / 4)) (by norm_num)
  norm_num at h2
  exact h2

/-- In the limit of high ion charge the thirteen-moment conductivity is smaller than the exact
conductivity of the Lorentz model. The ratio is `39 π / 128`, or about `0.957`. -/
lemma thirteenMoment_lt_lorentzConductivity (hT : 0 < (T : ℝ)) (hn : 0 < n) (hC : 0 < C)
    (hq : s.charge ≠ 0) :
    13 / 4 * (n * s.charge ^ 2 / (s.mass * s.lorentzFrictionFrequency kB T C)) <
      s.lorentzConductivity kB T n C := by
  rw [s.lorentzConductivity_eq_mul kB hT n hC.ne']
  have hm := s.mass_pos
  have hw := s.thermalSpeed_pos kB T hT
  have hν : 0 < s.lorentzFrictionFrequency kB T C := by
    rw [Species.lorentzFrictionFrequency]
    positivity
  have hq2 : 0 < s.charge ^ 2 := by positivity
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have hpi := Real.pi_lt_d2
  rw [lt_div_iff₀ (by positivity)]
  linarith

end Plasma
