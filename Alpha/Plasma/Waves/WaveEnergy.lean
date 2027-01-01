/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Alpha.Plasma.Waves.ColdResponse
/-!

# Group velocity and absorbed power

The velocity of a wave packet and the damping by weak absorption.

## i. Overview

A wave packet moves with the group velocity, the derivative of the frequency with respect to the
wavevector along a branch of the dispersion relation. If the relation is `D (k, ω) = 0`, the group
velocity follows by implicit differentiation.

A wave of real frequency `ω` with electric field amplitude `E` drives the current density
`J = -i ω ε₀ (K - 1) E` in a medium with dielectric tensor `K`. The mean power absorbed per unit
volume is `Re (E* ⬝ J) / 2`. It depends only on the Hermitian matrix `(K - K†) / (2 i)`. A
cold plasma absorbs no power away from its resonances.

## ii. Key results

- `Plasma.fderiv_branch_eq` : The group velocity by implicit differentiation.
- `Plasma.transverse_groupVelocity_mul_phaseVelocity` : For transverse waves without a magnetic
  field the product of the group velocity and the phase velocity is `c²`.
- `Plasma.absorbedPower_eq` : The absorbed power in terms of `(K - K†) / (2 i)`.
- `Plasma.absorbedPower_of_isHermitian` : A Hermitian dielectric tensor gives no absorption.

## iii. Table of contents

- A. The group velocity
- B. The absorbed power

## iv. References

* T. H. Stix, Waves in Plasmas, on the energy of waves. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open Matrix Complex Electromagnetism ComplexStarModule

/-!

## A. The group velocity

-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The group velocity by implicit differentiation. Along a branch `ω k` of the dispersion relation
`D (k, ω) = 0` the derivative of the frequency in the direction `w` is the negative ratio of the
partial derivatives of `D`. -/
lemma fderiv_branch_eq {D : V × ℝ → ℝ} {ω : V → ℝ} {k : V} {D' : V × ℝ →L[ℝ] ℝ}
    (hD : HasFDerivAt D D' (k, ω k)) (hω : DifferentiableAt ℝ ω k)
    (h0 : ∀ᶠ q in nhds k, D (q, ω q) = 0) (hne : D' (0, 1) ≠ 0) (w : V) :
    fderiv ℝ ω k w = -D' (w, 0) / D' (0, 1) := by
  have hcomp : HasFDerivAt (fun q => D (q, ω q))
      (D'.comp ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ ω k))) k :=
    HasFDerivAt.comp (f := fun q => (q, ω q)) k hD ((hasFDerivAt_id k).prodMk hω.hasFDerivAt)
  have hzero := hcomp.unique ((hasFDerivAt_const (0 : ℝ) k).congr_of_eventuallyEq h0)
  have h := congrArg (fun L => L w) hzero
  have hsplit : D' (w, fderiv ℝ ω k w) = D' (w, 0) + fderiv ℝ ω k w * D' (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have h' : D' (w, 0) + fderiv ℝ ω k w * D' (0, 1) = 0 := hsplit.symm.trans h
  rw [eq_div_iff hne]
  linarith

/-- For transverse waves with `ω² = ω_p² + c² k²` the product of the group velocity and the phase
velocity is `c²`. -/
lemma transverse_groupVelocity_mul_phaseVelocity {ω : ℝ → ℝ} {c ωp k : ℝ}
    (hω : DifferentiableAt ℝ ω k) (h : ∀ q, ω q ^ 2 = ωp ^ 2 + c ^ 2 * q ^ 2) (hk : k ≠ 0) :
    deriv ω k * (ω k / k) = c ^ 2 := by
  have h1 : HasDerivAt (fun q => ω q ^ 2) (2 * ω k * deriv ω k) k := by
    refine (hω.hasDerivAt.fun_pow 2).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun q => ωp ^ 2 + c ^ 2 * q ^ 2) (c ^ 2 * (2 * k)) k := by
    have h := ((hasDerivAt_pow 2 k).const_mul (c ^ 2)).const_add (ωp ^ 2)
    rw [Nat.cast_ofNat, pow_one] at h
    exact h
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  field_simp
  linarith

/-!

## B. The absorbed power

-/

variable {n : Type*} [Fintype n] [DecidableEq n] (𝓕 : FreeSpace) (ω : ℝ) (K : Matrix n n ℂ)
  (E : n → ℂ)

/-- The amplitude `-i ω ε₀ (K - 1) E` of the current density in a medium with dielectric
tensor `K`. -/
noncomputable def responseCurrent : n → ℂ := (-I * ω * 𝓕.ε₀) • (K - 1).mulVec E

/-- The mean power `Re (E* ⬝ J) / 2` per unit volume that a wave with peak amplitude `E` transfers
to the medium. -/
noncomputable def absorbedPower : ℝ := (star E ⬝ᵥ responseCurrent 𝓕 ω K E).re / 2

omit [DecidableEq n] in
/-- The quadratic form of the Hermitian matrix `ℑ K = (K - K†) / (2 i)` is the imaginary part of the
quadratic form of `K`. -/
lemma dotProduct_imaginaryPart_mulVec :
    star E ⬝ᵥ (ℑ K : Matrix n n ℂ).mulVec E = ((star E ⬝ᵥ K.mulVec E).im : ℂ) := by
  have h : star E ⬝ᵥ K.conjTranspose.mulVec E = starRingEnd ℂ (star E ⬝ᵥ K.mulVec E) := by
    rw [starRingEnd_apply, star_dotProduct, star_mulVec, conjTranspose_conjTranspose,
      ← dotProduct_mulVec]
  have h1 : (ℑ K : Matrix n n ℂ) = (-I / 2) • (K - K.conjTranspose) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [h1, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h, sub_conj, smul_eq_mul]
  push_cast
  linear_combination (-((star E ⬝ᵥ K.mulVec E).im : ℂ)) * I_mul_I

/-- The absorbed power is `ω ε₀ / 2` times the quadratic form of the part
`ℑ K = (K - K†) / (2 i)` of the dielectric tensor. -/
lemma absorbedPower_eq : (absorbedPower 𝓕 ω K E : ℂ) =
    ω * 𝓕.ε₀ / 2 * (star E ⬝ᵥ (ℑ K : Matrix n n ℂ).mulVec E) := by
  have hE : (star E ⬝ᵥ E).im = 0 := conj_eq_iff_im.mp (star_dotProduct E E).symm
  have h : absorbedPower 𝓕 ω K E = ω * 𝓕.ε₀ / 2 * (star E ⬝ᵥ K.mulVec E).im := by
    have hc : -I * ω * 𝓕.ε₀ = ((ω * 𝓕.ε₀ : ℝ) : ℂ) * -I := by
      push_cast
      ring
    rw [absorbedPower, responseCurrent, dotProduct_smul, sub_mulVec, one_mulVec, dotProduct_sub,
      smul_eq_mul, hc, mul_assoc, re_ofReal_mul]
    simp only [neg_mul, neg_re, I_mul_re, neg_neg, sub_im, hE, sub_zero]
    ring
  rw [dotProduct_imaginaryPart_mulVec, h]
  push_cast
  rfl

/-- A medium with a Hermitian dielectric tensor absorbs no power. -/
lemma absorbedPower_of_isHermitian (hK : K.IsHermitian) : absorbedPower 𝓕 ω K E = 0 := by
  have h := absorbedPower_eq 𝓕 ω K E
  have h1 : (ℑ K : Matrix n n ℂ) = 0 := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, hK.eq, sub_self, smul_zero, smul_zero]
  rw [h1, zero_mulVec, dotProduct_zero, mul_zero] at h
  exact_mod_cast h

/-- A cold plasma absorbs no power at real frequencies away from its resonances. At the frequency
zero and at a gyrofrequency the permittivity has a division by zero, and the result has no meaning.
-/
lemma absorbedPower_coldPermittivity {ι : Type} [Fintype ι] (s : ι → PlasmaSpecies) (B : ℝ)
    (E : Fin 3 → ℂ) : absorbedPower 𝓕 ω (coldPermittivity 𝓕 s B ω).tensor E = 0 :=
  absorbedPower_of_isHermitian 𝓕 ω _ E (ColdPermittivity.tensor_isHermitian _)

end Plasma
