/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Equilibrium.Basic
/-!

# The parallel current in a static equilibrium

## i. Overview

In a static equilibrium `J ⨯ B = ∇p` the current perpendicular to the field is `B ⨯ ∇p / B²`, the
diamagnetic current. The parallel current is `σ B` with `σ = J ⬝ B / B²`. The perpendicular current
by itself has a divergence if the field strength varies. Because the complete current and the
magnetic field have zero divergence, the parallel current satisfies

`B ⬝ ∇σ = -∇ ⬝ J_⊥`.

The part of the parallel current that is determined by this equation is the Pfirsch–Schlüter
current.

## ii. Key results

- `Plasma.perpendicularCurrent`, `Plasma.parallelCurrentRatio` : The two parts of the current.
- `Plasma.IsStaticEquilibrium.currentDensity_eq_add` : The decomposition of the current.
- `Plasma.IsStaticEquilibrium.inner_grad_parallelCurrentRatio` : The equation for the parallel
  current.

## iii. Table of contents

- A. The decomposition of the current
- B. The equation for the parallel current

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open Space InnerProductSpace Electromagnetism Matrix

variable {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}

/-!

## A. The decomposition of the current

-/

/-- The perpendicular current `B ⨯ ∇p / B²`. -/
noncomputable def perpendicularCurrent (B : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ)
    (x : Space) : EuclideanSpace ℝ (Fin 3) := (‖B x‖ ^ 2)⁻¹ • (B x ⨯ₑ₃ ∇ p x)

/-- The ratio `σ = J ⬝ B / B²` of the parallel current and the magnetic field. -/
noncomputable def parallelCurrentRatio (B J : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : ℝ :=
  ⟪J x, B x⟫_ℝ / ‖B x‖ ^ 2

/-- The current is the sum of the perpendicular current and the parallel current `σ B`. -/
lemma IsStaticEquilibrium.currentDensity_eq_add (h : IsStaticEquilibrium 𝓕 B J p) {x : Space}
    (hB : B x ≠ 0) : J x = perpendicularCurrent B p x + parallelCurrentRatio B J x • B x := by
  have hB2 : ‖B x‖ ^ 2 ≠ 0 := by simpa using hB
  have h1 : B x ⨯ₑ₃ ∇ p x = ‖B x‖ ^ 2 • J x - ⟪J x, B x⟫_ℝ • B x := by
    rw [← h.force_balance, Space.cross_anticomm, cross_cross_eq, real_inner_self_eq_norm_sq]
    abel
  rw [perpendicularCurrent, parallelCurrentRatio, h1, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ hB2, one_smul, ← div_eq_inv_mul, sub_add_cancel]

/-!

## B. The equation for the parallel current

-/

/-- The derivative of `σ = J ⬝ B / B²` along the magnetic field is the opposite of the divergence of
the perpendicular current. -/
lemma IsStaticEquilibrium.inner_grad_parallelCurrentRatio (h : IsStaticEquilibrium 𝓕 B J p)
    (hB' : ContDiff ℝ 2 B) (hB0 : ∀ x, B x ≠ 0) (x : Space) :
    ⟪B x, ∇ (parallelCurrentRatio B J) x⟫_ℝ = -(∇ ⬝ perpendicularCurrent B p) x := by
  have hB := hB'.differentiable two_ne_zero
  have hcurl := (curl_contDiff (n := 1) _ hB').differentiable one_ne_zero
  have hJeq : J = 𝓕.μ₀⁻¹ • ∇ ⨯ B := by
    funext y
    rw [Pi.smul_apply, h.ampere, inv_smul_smul₀ 𝓕.μ₀_ne_zero]
  have hJ : Differentiable ℝ J := hJeq ▸ hcurl.const_smul _
  have hJ0 : ∇ ⬝ J = 0 := by
    rw [hJeq, div_smul _ _ hcurl, div_of_curl_eq_zero _ hB', smul_zero]
  have hB2 (x : Space) : ‖B x‖ ^ 2 ≠ 0 := by simpa using hB0 x
  have hσ : Differentiable ℝ (parallelCurrentRatio B J) := by
    unfold parallelCurrentRatio
    simp only [div_eq_mul_inv]
    exact (hJ.inner ℝ hB).mul (Differentiable.inv (hB.norm_sq ℝ) hB2)
  have hperp : perpendicularCurrent B p = J - fun x => parallelCurrentRatio B J x • B x := by
    funext x
    rw [Pi.sub_apply, h.currentDensity_eq_add (hB0 x), add_sub_cancel_right]
  have hσB : Differentiable ℝ fun x => parallelCurrentRatio B J x • B x := hσ.smul hB
  have h1 := div_fun_smul _ _ hσ hB x
  rw [h.div_eq_zero, mul_zero, add_zero, real_inner_comm] at h1
  have h2 : (∇ ⬝ perpendicularCurrent B p) x =
      (∇ ⬝ J) x - (∇ ⬝ fun x => parallelCurrentRatio B J x • B x) x := by
    have hi {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f) (i : Fin 3) :
        DifferentiableAt ℝ (fun x => f x i) x := by fun_prop
    rw [hperp]
    simp only [Space.div, ← Finset.sum_sub_distrib, Space.deriv_eq, Pi.sub_apply, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [fderiv_fun_sub (hi hJ i) (hi hσB i)]
      rfl
  rw [h2, hJ0, Pi.zero_apply, zero_sub, neg_neg, h1]

end Plasma
