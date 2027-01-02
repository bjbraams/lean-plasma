/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Induction
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# The Hall term and the battery term in the induction equation

The evolution of the magnetic field with the two electron terms of Ohm's law.

## i. Overview

The current in a plasma is carried mostly by the electrons. In Ohm's law for a fluid with the
velocity `u` this gives the Hall term `J ⨯ B / (e n)` and the gradient of the electron pressure
`p`, where `n` is the density of the electrons. With the Hall term the magnetic field is transported
by the electrons, whose velocity is `u - J / (e n)`. A gradient of the pressure that is not parallel
to the gradient of the density creates a magnetic field, the battery effect of Biermann.

The equations for the fields are those of `Electromagnetism.IsMagnetoquasistatic`. The induction
equation of a fluid with a constant resistivity is in
`Alpha.FluidDynamics.Magnetohydrodynamics.Induction`.

## ii. Key results

- `Electromagnetism.IsMagnetoquasistatic.hall_induction_equation` : The induction equation with the
  Hall term.
- `Electromagnetism.IsMagnetoquasistatic.battery_induction_equation` : The induction equation with
  the battery term.

## iii. Table of contents

- A. The Hall term
- B. The battery term

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on extended magnetohydrodynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Electromagnetism.IsMagnetoquasistatic

open FluidDynamics InnerProductSpace Matrix Space Time

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity}
  {u : VelocityField 3} {t : Time}

/-!

## A. The Hall term

-/

/-- The induction equation with the Hall term. The magnetic field is carried by the electrons, whose
velocity is `u - J / (e n)` for a fluid of density `n` with velocity `u`. -/
lemma hall_induction_equation (h : IsMagnetoquasistatic 𝓕 E B J) (hu : Differentiable ℝ (u t))
    (hJ : Differentiable ℝ (J t)) {n : Space → ℝ} {e : ℝ} (hn : Differentiable ℝ n)
    (hn0 : ∀ x, n x ≠ 0) (hE : ∀ x, E t x + u t x ⨯ₑ₃ B t x = (e * n x)⁻¹ • (J t x ⨯ₑ₃ B t x))
    (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => (u t x - (e * n x)⁻¹ • J t x) ⨯ₑ₃ B t x) x := by
  have hd : Differentiable ℝ fun x => (e * n x)⁻¹ := by
    simp only [mul_inv]
    exact (hn.fun_inv hn0).const_mul _
  refine h.ideal_induction_equation (u := fun t x => u t x - (e * n x)⁻¹ • J t x)
    (hu.sub (hd.fun_smul hJ)) (fun y => ?_) x
  have hc : (u t y - (e * n y)⁻¹ • J t y) ⨯ₑ₃ B t y =
      u t y ⨯ₑ₃ B t y - (e * n y)⁻¹ • (J t y ⨯ₑ₃ B t y) := by
    rw [cross_sub_left, cross_smul_left]
  rw [← hE] at hc
  refine (congrArg (E t y + ·) hc).trans ?_
  abel

/-!

## B. The battery term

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
lemma battery_induction_equation (h : IsMagnetoquasistatic 𝓕 E B J) (hu : Differentiable ℝ (u t))
    {n p : Space → ℝ} {e : ℝ} (hn : Differentiable ℝ n) (hn0 : ∀ x, n x ≠ 0) (hp : ContDiff ℝ 2 p)
    (hE : ∀ x, E t x + u t x ⨯ₑ₃ B t x = -(e⁻¹ • (n x)⁻¹ • ∇ p x)) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u t x ⨯ₑ₃ B t x) x +
      (e * n x ^ 2)⁻¹ • (∇ p x ⨯ₑ₃ ∇ n x) := by
  have hB : Differentiable ℝ (B t) := h.differentiable_magneticField.comp
    ((differentiable_const t).prodMk differentiable_id)
  have hg : Differentiable ℝ (∇ p) := by
    refine differentiable_euclidean.mpr fun i => ?_
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ p x (basis i) :=
      (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have hG : Differentiable ℝ fun x => (n x)⁻¹ • ∇ p x := (hn.fun_inv hn0).fun_smul hg
  have hEt : E t = -((fun x => u t x ⨯ₑ₃ B t x) + e⁻¹ • fun x => (n x)⁻¹ • ∇ p x) := by
    funext x
    rw [eq_sub_of_add_eq (hE x), Pi.neg_apply, Pi.add_apply, Pi.smul_apply]
    abel
  have huB := differentiable_fun_cross hu hB
  rw [h.faraday, hEt, curl_neg _ (huB.add (hG.const_smul _)), curl_add _ _ huB (hG.const_smul _),
    curl_smul _ _ hG, Pi.neg_apply, neg_neg, Pi.add_apply, Pi.smul_apply,
    curl_inv_smul_grad hn hn0 hp, smul_smul, mul_inv]

end Electromagnetism.IsMagnetoquasistatic
