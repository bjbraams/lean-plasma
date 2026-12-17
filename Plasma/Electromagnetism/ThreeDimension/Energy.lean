/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Electromagnetism.BoxChargeConservation
public import Plasma.SpaceAndTime.Space.CrossProductIdentities
import Plasma.SpaceAndTime.Time.DerivativeIdentities
import Plasma.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The energy of the electromagnetic field

The energy density and the energy flux of the field, and the work on the charges.

## i. Overview

The electromagnetic field has the energy density `ε₀ |E|² / 2 + |B|² / (2 μ₀)` and the energy flux
`E ⨯ B / μ₀`, the Poynting vector. By Faraday's law and Ampère's law with the displacement current,
the energy density changes by the divergence of the energy flux and by the work `J ⬝ E` done on the
charges per unit time and volume. This is Poynting's theorem. The same work appears with the
opposite sign as a gain of energy of the particles.

The two laws of evolution are stated here for electric and magnetic fields with a prescribed
current density. Solutions of Maxwell's equations in terms of a potential, as used in Physlib,
satisfy them.

The evolution equations preserve the two constraints. If the divergence of the magnetic field
vanishes at one time then it vanishes at all times, and the same holds for Gauss's law for the
electric field if charge is conserved.

## ii. Key results

- `Electromagnetism.ThreeDimension.IsMaxwellEvolution` : Faraday's law and Ampère's law for given
  fields and current.
- `Electromagnetism.ThreeDimension.fieldEnergyDensity`,
  `Electromagnetism.ThreeDimension.poyntingVector` : The energy density and energy flux.
- `Electromagnetism.ThreeDimension.IsMaxwellEvolution.poynting` : Poynting's theorem.
- `Electromagnetism.ThreeDimension.isMaxwellEvolution_of_isExtrema` : Solutions in terms of a
  potential satisfy the evolution equations.
- `Electromagnetism.ThreeDimension.IsMaxwellEvolution.div_magneticField_eq` : The divergence of the
  magnetic field does not change in time.
- `Electromagnetism.ThreeDimension.IsMaxwellEvolution.gauss_of_gauss_at_time` : Gauss's law holds at
  all times if it holds at one time and charge is conserved.

## iii. Table of contents

- A. The evolution equations
- B. Energy density and energy flux
- C. Poynting's theorem
- D. Persistence of the constraints

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 19, for Maxwell's
  equations, the electromagnetic energy and Poynting's theorem in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Electromagnetism

namespace ThreeDimension

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix ContDiff
open ElectromagneticPotential

/-!

## A. The evolution equations

-/

/-- The electric field `E` and the magnetic field `B` evolve by Faraday's law and by Ampère's law
with the displacement current, for the current density `J`. -/
structure IsMaxwellEvolution (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (J : CurrentDensity) : Prop where
  /-- Faraday's law `∂B/∂t = -∇ ⨯ E`. -/
  faraday : ∀ t x, ∂ₜ (fun t => B t x) t = -(∇ ⨯ E t) x
  /-- Ampère's law with the displacement current, `∇ ⨯ B = μ₀ J + μ₀ ε₀ ∂E/∂t`. -/
  ampere : ∀ t x, (∇ ⨯ B t) x = 𝓕.μ₀ • J t x + 𝓕.μ₀ • 𝓕.ε₀ • ∂ₜ (fun t => E t x) t
  /-- The electric field is differentiable in time and space. -/
  differentiable_electricField : Differentiable ℝ ↿E
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿B

/-- The fields of an electromagnetic potential that satisfies Maxwell's equations evolve by
Faraday's law and Ampère's law. -/
lemma isMaxwellEvolution_of_isExtrema {𝓕 : FreeSpace} {V : ElectromagneticPotential 3}
    {J₄ : LorentzCurrentDensity 3} (h : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J₄) :
    IsMaxwellEvolution 𝓕 (V.electricField 𝓕.c) (V.magneticField 𝓕.c)
      (J₄.currentDensity 𝓕.c) where
  faraday t x := by rw [ThreeDimension.faradayLaw V t x hV, neg_neg]
  ampere t x := ThreeDimension.ampereLaw V J₄ t x h hV hJ
  differentiable_electricField :=
    (electricField_contDiff (n := 1) (hV.of_le (by norm_cast))).differentiable
      one_ne_zero
  differentiable_magneticField :=
    differentiable_euclidean.mpr fun i => by
      have h2 : ContDiff ℝ 2 V := hV.of_le (by norm_cast)
      simp only [magneticField_eq_magneticFieldMatrix V (h2.differentiable two_ne_zero)]
      exact (magneticFieldMatrix_differentiable V h2 (i + 1, i + 2)).neg

/-!

## B. Energy density and energy flux

-/

/-- The energy density `ε₀ |E|² / 2 + |B|² / (2 μ₀)` of the electromagnetic field. -/
noncomputable def fieldEnergyDensity (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (t : Time) (x : Space) : ℝ :=
  𝓕.ε₀ / 2 * ⟪E t x, E t x⟫_ℝ + (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ

/-- The energy flux `E ⨯ B / μ₀` of the electromagnetic field, known as the Poynting vector. -/
noncomputable def poyntingVector (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) := 𝓕.μ₀⁻¹ • (E t x ⨯ₑ₃ B t x)

/-- The energy density of the electromagnetic field is not negative. -/
lemma fieldEnergyDensity_nonneg (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (t : Time) (x : Space) : 0 ≤ fieldEnergyDensity 𝓕 E B t x :=
  add_nonneg (mul_nonneg (div_nonneg 𝓕.ε₀_nonneg zero_le_two) real_inner_self_nonneg)
    (mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two 𝓕.μ₀_nonneg)) real_inner_self_nonneg)

/-!

## C. Poynting's theorem

-/

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity}

/-- The rate of change of the energy density in terms of the rates of change of the fields. -/
lemma deriv_fieldEnergyDensity {t : Time} {x : Space}
    (hE : DifferentiableAt ℝ (fun t => E t x) t) (hB : DifferentiableAt ℝ (fun t => B t x) t) :
    ∂ₜ (fun t => fieldEnergyDensity 𝓕 E B t x) t =
      𝓕.ε₀ * ⟪E t x, ∂ₜ (fun t => E t x) t⟫_ℝ +
        𝓕.μ₀⁻¹ * ⟪B t x, ∂ₜ (fun t => B t x) t⟫_ℝ := by
  simp only [fieldEnergyDensity]
  rw [Time.deriv_eq, fderiv_fun_add ((hE.inner ℝ hE).const_mul _) ((hB.inner ℝ hB).const_mul _),
    fderiv_const_mul (hE.inner ℝ hE), fderiv_const_mul (hB.inner ℝ hB), _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, ← Time.deriv_eq, ← Time.deriv_eq,
    Time.deriv_inner hE hE, Time.deriv_inner hB hB, real_inner_comm (E t x),
    real_inner_comm (B t x), smul_eq_mul, smul_eq_mul, mul_inv]
  ring

/-- **Poynting's theorem.** The energy density of the electromagnetic field changes by the
divergence of the energy flux and the work done on the charges. -/
theorem IsMaxwellEvolution.poynting (h : IsMaxwellEvolution 𝓕 E B J) (t : Time) (x : Space) :
    ∂ₜ (fun t => fieldEnergyDensity 𝓕 E B t x) t + (∇ ⬝ poyntingVector 𝓕 E B t) x =
      -⟪J t x, E t x⟫_ℝ := by
  have hE := h.differentiable_electricField
  have hB := h.differentiable_magneticField
  have hEt : Differentiable ℝ fun t => E t x :=
    differentiable_fixedPosition hE _
  have hBt : Differentiable ℝ fun t => B t x :=
    differentiable_fixedPosition hB _
  have hEx : Differentiable ℝ (E t) := differentiable_fixedTime hE _
  have hBx : Differentiable ℝ (B t) := differentiable_fixedTime hB _
  have hμ := 𝓕.μ₀_ne_zero
  have hS : (∇ ⬝ poyntingVector 𝓕 E B t) x =
      ⟪B t x, 𝓕.μ₀⁻¹ • (∇ ⨯ E t) x⟫_ℝ - ⟪E t x, 𝓕.μ₀⁻¹ • (∇ ⨯ B t) x⟫_ℝ := by
    have hsmul : poyntingVector 𝓕 E B t = fun y => (𝓕.μ₀⁻¹ • E t y) ⨯ₑ₃ B t y := by
      funext y
      exact (cross_smul_left _ _ _).symm
    rw [hsmul, div_cross _ _ (hEx.fun_const_smul _) hBx]
    have hcurl : (∇ ⨯ fun y => 𝓕.μ₀⁻¹ • E t y) x = 𝓕.μ₀⁻¹ • (∇ ⨯ E t) x :=
      congrFun (curl_smul (E t) 𝓕.μ₀⁻¹ hEx) x
    rw [hcurl, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  rw [deriv_fieldEnergyDensity (hEt t) (hBt t), hS, h.faraday, h.ampere, smul_add,
    inv_smul_smul₀ hμ, inv_smul_smul₀ hμ, inner_add_right, inner_neg_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (E t x) (J t x)]
  ring

/-!

## D. Persistence of the constraints

-/

/-- The divergence of the magnetic field does not change in time. -/
lemma IsMaxwellEvolution.div_magneticField_eq (h : IsMaxwellEvolution 𝓕 E B J)
    (hE : ContDiff ℝ 2 ↿E) (hB : ContDiff ℝ 2 ↿B) (t t' : Time) (x : Space) :
    (∇ ⬝ B t) x = (∇ ⬝ B t') x := by
  refine Time.eq_of_deriv_eq_zero (f := fun t => (∇ ⬝ B t) x)
    (div_differentiable_time B hB x) (fun t => ?_) t t'
  have hEx : ContDiff ℝ 2 (E t) := contDiff_fixedTime hE _
  have hcurl : (fun x => ∂ₜ (fun t => B t x) t) = (-1 : ℝ) • ∇ ⨯ E t := by
    funext x
    rw [h.faraday, Pi.smul_apply, neg_one_smul]
  rw [time_deriv_div_commute B hB, hcurl,
    div_smul _ _ ((curl_contDiff (n := 1) (E t) hEx).differentiable one_ne_zero),
    div_of_curl_eq_zero _ hEx]
  simp

/-- Gauss's law holds at all times if it holds at one time and charge is conserved. -/
lemma IsMaxwellEvolution.gauss_of_gauss_at_time (h : IsMaxwellEvolution 𝓕 E B J)
    (hE : ContDiff ℝ 2 ↿E) (hB : ContDiff ℝ 2 ↿B) {ρ : ChargeDensity} {x : Space}
    (hρ : Differentiable ℝ fun t => ρ t x) (hJ : ∀ t, Differentiable ℝ (J t))
    (hcons : ∀ t, ∂ₜ (fun t => ρ t x) t + (∇ ⬝ J t) x = 0) {t₀ : Time}
    (h₀ : (∇ ⬝ E t₀) x = ρ t₀ x / 𝓕.ε₀) (t : Time) : (∇ ⬝ E t) x = ρ t x / 𝓕.ε₀ := by
  have hμ := 𝓕.μ₀_ne_zero
  have hε := 𝓕.ε₀_ne_zero
  have hdE := div_differentiable_time E hE x
  have hderiv (t : Time) : ∂ₜ (fun t => (∇ ⬝ E t) x) t = 𝓕.ε₀⁻¹ * ∂ₜ (fun t => ρ t x) t := by
    have hBx : ContDiff ℝ 2 (B t) := contDiff_fixedTime hB _
    have hcB := (curl_contDiff (n := 1) (B t) hBx).differentiable one_ne_zero
    have hfield : (fun x => ∂ₜ (fun t => E t x) t) =
        (𝓕.μ₀ * 𝓕.ε₀)⁻¹ • (∇ ⨯ B t) + (-𝓕.ε₀⁻¹) • J t := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h.ampere, smul_add, smul_smul, smul_smul,
        smul_smul]
      have h1 : (𝓕.μ₀ * 𝓕.ε₀)⁻¹ * 𝓕.μ₀ = 𝓕.ε₀⁻¹ := by field_simp
      rw [h1, inv_mul_cancel₀ hε, one_smul, neg_smul]
      abel
    rw [time_deriv_div_commute E hE, hfield, div_add _ _ (hcB.const_smul _)
      ((hJ t).const_smul _), div_smul _ _ hcB, div_smul _ _ (hJ t), div_of_curl_eq_zero _ hBx]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination -𝓕.ε₀⁻¹ * hcons t
  have hd : Differentiable ℝ fun t => (∇ ⬝ E t) x - 𝓕.ε₀⁻¹ * ρ t x :=
    hdE.sub (hρ.const_mul _)
  have hconst := Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t₀
  · rw [h₀, div_eq_inv_mul, sub_self] at hconst
    rw [div_eq_inv_mul]
    exact sub_eq_zero.mp hconst
  · rw [Time.deriv_eq, fderiv_fun_sub (hdE t) ((hρ t).const_mul _), fderiv_const_mul (hρ t),
      _root_.sub_apply, _root_.smul_apply, ← Time.deriv_eq, ← Time.deriv_eq, hderiv,
      smul_eq_mul, sub_self]

end ThreeDimension

end Electromagnetism
