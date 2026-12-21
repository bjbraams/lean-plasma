/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Electromagnetism.ThreeDimension.Energy
import Alpha.SpaceAndTime.Space.Derivatives.Curl
import Alpha.SpaceAndTime.Space.CrossProduct
/-!

# The induction equation

The evolution of the magnetic field in a conducting fluid.

## i. Overview

For motions that are slow compared with light the displacement current is neglected, and Ampère's
law becomes `∇ ⨯ B = μ₀ J`. Faraday's law together with an Ohm's law for the electric field then
gives an equation for the magnetic field alone, the induction equation.

In an ideal fluid with velocity `u` the field is `E = -u ⨯ B`. A constant resistivity `η` adds the
diffusion of the magnetic field with coefficient `η / μ₀`. A gradient of the electron pressure `p`
that is not parallel to the gradient of the density `n` creates a magnetic field, the battery effect
of Biermann.

In this model the current density has no divergence. Gauss's law is not part of the model. It
determines the small charge density from the electric field.

## ii. Key results

- `Plasma.IsLowFrequencyEvolution` : Faraday's law and Ampère's law without displacement current.
- `Plasma.IsLowFrequencyEvolution.div_currentDensity` : The current density has no divergence.
- `Plasma.IsLowFrequencyEvolution.ideal_induction` : The induction equation of an ideal fluid.
- `Plasma.IsLowFrequencyEvolution.hall_induction` : The induction equation with the Hall term.
- `Plasma.IsLowFrequencyEvolution.resistive_induction` : The induction equation with resistivity.
- `Plasma.IsLowFrequencyEvolution.battery_induction` : The induction equation with the battery term.

## iii. Table of contents

- A. The low-frequency field equations
- B. The ideal and the resistive induction equation
- C. The battery term

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on resistive magnetohydrodynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity}
  {u : Space → EuclideanSpace ℝ (Fin 3)} {t : Time}

/-!

## A. The low-frequency field equations

-/

/-- The electric field `E`, the magnetic field `B` and the current density `J` satisfy Faraday's law
and Ampère's law without the displacement current. -/
structure IsLowFrequencyEvolution (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (J : CurrentDensity) : Prop where
  /-- Faraday's law `∂B/∂t = -∇ ⨯ E`. -/
  faraday : ∀ t x, ∂ₜ (fun t => B t x) t = -(∇ ⨯ E t) x
  /-- Ampère's law without the displacement current, `∇ ⨯ B = μ₀ J`. -/
  ampere : ∀ t x, (∇ ⨯ B t) x = 𝓕.μ₀ • J t x
  /-- The electric field is differentiable in time and space. -/
  differentiable_electricField : Differentiable ℝ ↿E
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿B

namespace IsLowFrequencyEvolution

/-- The current density as the curl of the magnetic field. -/
lemma currentDensity_eq (h : IsLowFrequencyEvolution 𝓕 E B J) (t : Time) :
    J t = 𝓕.μ₀⁻¹ • ∇ ⨯ B t := by
  funext x
  rw [Pi.smul_apply, h.ampere, inv_smul_smul₀ 𝓕.μ₀_ne_zero]

/-- The current density has no divergence. -/
lemma div_currentDensity (h : IsLowFrequencyEvolution 𝓕 E B J) (hB : ContDiff ℝ 2 (B t)) :
    ∇ ⬝ J t = 0 := by
  rw [h.currentDensity_eq, div_smul _ _ ((curl_contDiff (n := 1) _ hB).differentiable one_ne_zero),
    div_of_curl_eq_zero _ hB, smul_zero]

/-!

## B. The ideal and the resistive induction equation

-/

/-- The induction equation of an ideal fluid, `∂B/∂t = ∇ ⨯ (u ⨯ B)`. -/
lemma ideal_induction (h : IsLowFrequencyEvolution 𝓕 E B J) (hu : Differentiable ℝ u)
    (hE : ∀ x, E t x + u x ⨯ₑ₃ B t x = 0) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u x ⨯ₑ₃ B t x) x := by
  have hB : Differentiable ℝ (B t) := h.differentiable_magneticField.comp
    ((differentiable_const t).prodMk differentiable_id)
  have hEt : E t = -fun x => u x ⨯ₑ₃ B t x := funext fun x => eq_neg_of_add_eq_zero_left (hE x)
  rw [h.faraday, hEt, curl_neg _ (differentiable_fun_cross hu hB), Pi.neg_apply, neg_neg]

/-- The induction equation with the Hall term. The magnetic field is carried by the electrons, whose
velocity is `u - J / (e n)` for a fluid of density `n` with velocity `u`. -/
lemma hall_induction (h : IsLowFrequencyEvolution 𝓕 E B J) (hu : Differentiable ℝ u)
    (hJ : Differentiable ℝ (J t)) {n : Space → ℝ} {e : ℝ} (hn : Differentiable ℝ n)
    (hn0 : ∀ x, n x ≠ 0) (hE : ∀ x, E t x + u x ⨯ₑ₃ B t x = (e * n x)⁻¹ • (J t x ⨯ₑ₃ B t x))
    (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => (u x - (e * n x)⁻¹ • J t x) ⨯ₑ₃ B t x) x := by
  have hd : Differentiable ℝ fun x => (e * n x)⁻¹ := by
    simp only [mul_inv]
    exact (hn.fun_inv hn0).const_mul _
  refine h.ideal_induction (hu.sub (hd.fun_smul hJ)) (fun y => ?_) x
  have hc : (u y - (e * n y)⁻¹ • J t y) ⨯ₑ₃ B t y =
      u y ⨯ₑ₃ B t y - (e * n y)⁻¹ • (J t y ⨯ₑ₃ B t y) := by
    rw [cross_sub_left, cross_smul_left]
  rw [← hE] at hc
  refine (congrArg (E t y + ·) hc).trans ?_
  abel

/-- The induction equation of a fluid with constant resistivity `η`. The magnetic field is carried
by the fluid and diffuses with the coefficient `η / μ₀`. -/
lemma resistive_induction (h : IsLowFrequencyEvolution 𝓕 E B J) (hu : Differentiable ℝ u)
    (hB : ContDiff ℝ 2 (B t)) (hdB : ∇ ⬝ B t = 0) {η : ℝ}
    (hE : ∀ x, E t x + u x ⨯ₑ₃ B t x = η • J t x) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u x ⨯ₑ₃ B t x) x + (η / 𝓕.μ₀) • Δᵥ (B t) x := by
  have hBd := hB.differentiable two_ne_zero
  have hcB : Differentiable ℝ (∇ ⨯ B t) :=
    (curl_contDiff (n := 1) _ hB).differentiable one_ne_zero
  have hEt : E t = (-fun x => u x ⨯ₑ₃ B t x) + (η / 𝓕.μ₀) • ∇ ⨯ B t := by
    funext x
    have hJ := congrFun (h.currentDensity_eq t) x
    rw [eq_sub_of_add_eq (hE x), hJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply,
      smul_smul, div_eq_mul_inv]
    abel
  have hgrad : ∇ (0 : Space → ℝ) = 0 := grad_zero
  rw [h.faraday, hEt, curl_add _ _ (differentiable_fun_cross hu hBd).neg (hcB.const_smul _),
    curl_neg _ (differentiable_fun_cross hu hBd), curl_smul _ _ hcB, curl_of_curl _ hB, hdB, hgrad]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, zero_sub, smul_neg,
    neg_add, neg_neg]

/-!

## C. The battery term

-/

/-- The curl of `(∇ p) / n` is `(∇ p ⨯ ∇ n) / n²`. -/
lemma curl_inv_smul_grad {n p : Space → ℝ} (hn : Differentiable ℝ n) (hn0 : ∀ x, n x ≠ 0)
    (hp : ContDiff ℝ 2 p) (x : Space) :
    (∇ ⨯ fun x => (n x)⁻¹ • ∇ p x) x = (n x ^ 2)⁻¹ • (∇ p x ⨯ₑ₃ ∇ n x) := by
  have hg : Differentiable ℝ (∇ p) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ p x (basis i) :=
      (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have hinv : ∇ (fun x => (n x)⁻¹) x = -(n x ^ 2)⁻¹ • ∇ n x := by
    ext i
    have hd : HasFDerivAt (fun x => (n x)⁻¹) (-(n x ^ 2)⁻¹ • fderiv ℝ n x) x :=
      (hasDerivAt_inv (hn0 x)).comp_hasFDerivAt x (hn x).hasFDerivAt
    simp only [grad_apply, PiLp.smul_apply, Space.deriv_eq]
    rw [hd.fderiv]
    rfl
  rw [curl_fun_smul (hn.fun_inv hn0) hg, curl_of_grad_eq_zero _ hp, hinv, cross_smul_left,
    Space.cross_anticomm (∇ n x), Pi.zero_apply, smul_zero, zero_add, smul_neg, neg_smul,
    neg_neg]

/-- The induction equation with the gradient of the electron pressure `p` in Ohm's law. A magnetic
field is created wherever the gradients of the pressure and the density `n` are not parallel. -/
lemma battery_induction (h : IsLowFrequencyEvolution 𝓕 E B J) (hu : Differentiable ℝ u)
    {n p : Space → ℝ} {e : ℝ} (hn : Differentiable ℝ n) (hn0 : ∀ x, n x ≠ 0) (hp : ContDiff ℝ 2 p)
    (hE : ∀ x, E t x + u x ⨯ₑ₃ B t x = -(e⁻¹ • (n x)⁻¹ • ∇ p x)) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u x ⨯ₑ₃ B t x) x +
      (e * n x ^ 2)⁻¹ • (∇ p x ⨯ₑ₃ ∇ n x) := by
  have hB : Differentiable ℝ (B t) := h.differentiable_magneticField.comp
    ((differentiable_const t).prodMk differentiable_id)
  have hg : Differentiable ℝ (∇ p) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ p x (basis i) :=
      (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have hG : Differentiable ℝ fun x => (n x)⁻¹ • ∇ p x := (hn.fun_inv hn0).fun_smul hg
  have hEt : E t = -((fun x => u x ⨯ₑ₃ B t x) + e⁻¹ • fun x => (n x)⁻¹ • ∇ p x) := by
    funext x
    rw [eq_sub_of_add_eq (hE x), Pi.neg_apply, Pi.add_apply, Pi.smul_apply]
    abel
  have huB := differentiable_fun_cross hu hB
  rw [h.faraday, hEt, curl_neg _ (huB.add (hG.const_smul _)), curl_add _ _ huB (hG.const_smul _),
    curl_smul _ _ hG, Pi.neg_apply, neg_neg, Pi.add_apply, Pi.smul_apply,
    curl_inv_smul_grad hn hn0 hp, smul_smul, mul_inv]

end IsLowFrequencyEvolution

end Plasma
