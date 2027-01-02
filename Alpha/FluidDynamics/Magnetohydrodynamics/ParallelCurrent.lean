/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Div
/-!

# The parallel current in a static equilibrium

The current along the field that makes the total current divergence-free.

## i. Overview

In a static equilibrium `J ⨯ B = ∇p` the current perpendicular to the field is `B ⨯ ∇p / B²`, the
diamagnetic current. The parallel current is `σ B` with `σ = J ⬝ B / B²`. The perpendicular current
by itself has a divergence if the field strength varies. Because the complete current and the
magnetic field have zero divergence, the parallel current satisfies

`B ⬝ ∇σ = -∇ ⬝ J_⊥`.

The part of the parallel current that is determined by this equation is the Pfirsch–Schlüter
current.

## ii. Key results

- `FluidDynamics.perpendicularCurrent`, `FluidDynamics.parallelCurrentRatio` : The two parts of the
  current.
- `FluidDynamics.IsStaticEquilibriumOn.currentDensity_eq_add` : The decomposition of the current.
- `FluidDynamics.IsStaticEquilibriumOn.inner_grad_parallelCurrentRatio` : The equation for the
  parallel current.

## iii. Table of contents

- A. The decomposition of the current
- B. The equation for the parallel current

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace FluidDynamics

open Space InnerProductSpace Electromagnetism Matrix

variable {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
  {Ω : Set Space}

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
lemma IsStaticEquilibriumOn.currentDensity_eq_add
    (h : IsStaticEquilibriumOn 𝓕 B J p Ω)
    {x : Space} (hx : x ∈ Ω) (hB : B x ≠ 0) : J x = perpendicularCurrent B p x +
      parallelCurrentRatio B J x • B x := by
  have hB2 : ‖B x‖ ^ 2 ≠ 0 := by simpa using hB
  have h1 : B x ⨯ₑ₃ ∇ p x = ‖B x‖ ^ 2 • J x - ⟪J x, B x⟫_ℝ • B x := by
    rw [← h.force_balance x hx, Space.cross_anticomm, cross_cross_eq, real_inner_self_eq_norm_sq]
    abel
  rw [perpendicularCurrent, parallelCurrentRatio, h1, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ hB2, one_smul, ← div_eq_inv_mul, sub_add_cancel]

/-!

## B. The equation for the parallel current

-/

/-- The derivative of `σ = J ⬝ B / B²` along the magnetic field is the opposite of the divergence of
the perpendicular current, at each point of the plasma where the magnetic field is not zero. -/
lemma IsStaticEquilibriumOn.inner_grad_parallelCurrentRatio
    (h : IsStaticEquilibriumOn 𝓕 B J p Ω) (hB' : ContDiff ℝ 2 B) {x : Space} (hx : x ∈ Ω)
    (hB0 : B x ≠ 0) :
    ⟪B x, ∇ (parallelCurrentRatio B J) x⟫_ℝ = -(∇ ⬝ perpendicularCurrent B p) x := by
  have hB := hB'.differentiable two_ne_zero
  have hcurl := (curl_contDiff (n := 1) _ hB').differentiable one_ne_zero
  have hJeq : J = 𝓕.μ₀⁻¹ • ∇ ⨯ B := by
    funext y
    rw [Pi.smul_apply, h.ampere, inv_smul_smul₀ 𝓕.μ₀_ne_zero]
  have hJ : Differentiable ℝ J := hJeq ▸ hcurl.const_smul _
  have hJ0 : ∇ ⬝ J = 0 := by
    rw [hJeq, div_smul _ _ hcurl, div_of_curl_eq_zero _ hB', smul_zero]
  have hσ : DifferentiableAt ℝ (parallelCurrentRatio B J) x := by
    unfold parallelCurrentRatio
    simp only [div_eq_mul_inv]
    exact ((hJ x).inner ℝ (hB x)).mul ((hB.norm_sq ℝ x).inv (by simpa using hB0))
  have hperp : perpendicularCurrent B p =ᶠ[nhds x]
      fun x => J x - parallelCurrentRatio B J x • B x := by
    filter_upwards [h.isOpen.mem_nhds hx, hB.continuous.continuousAt.eventually_ne hB0] with y hy h0
    rw [h.currentDensity_eq_add hy h0, add_sub_cancel_right]
  have hσB : DifferentiableAt ℝ (fun x => parallelCurrentRatio B J x • B x) x := hσ.smul (hB x)
  have h1 := div_fun_smul_of_differentiableAt hσ (hB x)
  rw [h.div_eq_zero, mul_zero, add_zero, real_inner_comm] at h1
  have h2 : (∇ ⬝ perpendicularCurrent B p) x =
      (∇ ⬝ J) x - (∇ ⬝ fun x => parallelCurrentRatio B J x • B x) x := by
    simp only [Space.div, ← Finset.sum_sub_distrib, Space.deriv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (fun x => perpendicularCurrent B p x i) =ᶠ[nhds x]
        fun x => J x i - (parallelCurrentRatio B J x • B x) i := hperp.fun_comp fun w => w i
    rw [hi.fderiv_eq, fderiv_fun_sub (differentiableAt_euclidean.mp (hJ x) i)
      (differentiableAt_euclidean.mp hσB i)]
    rfl
  rw [h2, hJ0, Pi.zero_apply, zero_sub, neg_neg, h1]

end FluidDynamics
