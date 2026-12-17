/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Plasma.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import Plasma.FluidDynamics.Magnetohydrodynamics.Basic
import Plasma.ClassicalMechanics.ChargedParticle.UniformMagneticField
import Plasma.SpaceAndTime.Time.DerivativeIdentities
import Plasma.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The force operator of ideal magnetohydrodynamics

The linear force on a small displacement and its symmetry.

## i. Overview

A small displacement `ξ` of the fluid from a static equilibrium changes the magnetic field by
`B₁ = ∇ ⨯ (ξ ⨯ B)` and the pressure by `p₁ = -ξ ⬝ ∇p - γ p ∇ ⬝ ξ`. The resulting force
`ℱ ξ = (∇ ⨯ B₁) ⨯ B / μ₀ + J ⨯ B₁ - ∇p₁` is linear in the displacement. The displacement obeys the
equation `ρ ∂²ξ/∂t² = ℱ ξ`.

The force operator is the linearization of the force `J ⨯ B - ∇p` about the equilibrium. The changes
of the field and the pressure are the solutions of the linearized induction equation and the
linearized adiabatic law for the velocity `∂ξ/∂t`.

In a space of displacements on which `-∫ η ⬝ ℱ ξ` is a continuous symmetric bilinear form, the sum
of the kinetic energy and the potential energy `δW = -∫ ξ ⬝ ℱ ξ / 2` is constant. The symmetry of
the form is a hypothesis of this statement.

## ii. Key results

- `FluidDynamics.displacementField`, `FluidDynamics.displacementPressure` : The changes of the
  magnetic field and the pressure.
- `FluidDynamics.forceOperator` : The force operator.
- `FluidDynamics.IsStaticEquilibrium.hasDerivAt_force` : The operator is the linearization of the
  force.
- `FluidDynamics.deriv_displacementField`, `FluidDynamics.deriv_displacementPressure` : The
  linearized induction equation and the linearized adiabatic law.
- `FluidDynamics.hasDerivAt_displacementEnergy` : The conservation of energy.

## iii. Table of contents

- A. The force operator
- B. The linearized force
- C. The linearized evolution equations
- D. The conservation of energy

## iv. References

* I. B. Bernstein, E. A. Frieman, M. D. Kruskal and R. M. Kulsrud, An energy principle for
  hydromagnetic stability problems. [ref: bernstein_etal_1958]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open Plasma

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix

variable {𝓕 : FreeSpace} {B J B₁ : Space → EuclideanSpace ℝ (Fin 3)} {p p₁ : Space → ℝ} {γ : ℝ}

/-!

## A. The force operator

-/

/-- The change `∇ ⨯ (ξ ⨯ B)` of the magnetic field by the displacement `ξ`. -/
noncomputable def displacementField (B ξ : Space → EuclideanSpace ℝ (Fin 3)) :
    Space → EuclideanSpace ℝ (Fin 3) := ∇ ⨯ fun x => ξ x ⨯ₑ₃ B x

/-- The change `-ξ ⬝ ∇p - γ p ∇ ⬝ ξ` of the pressure by the displacement `ξ`. -/
noncomputable def displacementPressure (γ : ℝ) (p : Space → ℝ)
    (ξ : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : ℝ :=
  -⟪ξ x, ∇ p x⟫_ℝ - γ * p x * (∇ ⬝ ξ) x

/-- The change `(∇ ⨯ B₁) ⨯ B / μ₀ + J ⨯ B₁ - ∇p₁` of the force for the changes `B₁` and `p₁` of the
magnetic field and the pressure. -/
noncomputable def linearizedForce (𝓕 : FreeSpace) (B J B₁ : Space → EuclideanSpace ℝ (Fin 3))
    (p₁ : Space → ℝ) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  𝓕.μ₀⁻¹ • ((∇ ⨯ B₁) x ⨯ₑ₃ B x) + J x ⨯ₑ₃ B₁ x - ∇ p₁ x

/-- The force operator of ideal magnetohydrodynamics. -/
noncomputable def forceOperator (𝓕 : FreeSpace) (γ : ℝ) (B J : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) (ξ : Space → EuclideanSpace ℝ (Fin 3)) : Space → EuclideanSpace ℝ (Fin 3) :=
  linearizedForce 𝓕 B J (displacementField B ξ) (displacementPressure γ p ξ)

/-!

## B. The linearized force

-/

/-- The derivative of the force `(∇ ⨯ B) ⨯ B / μ₀ - ∇p` at a static equilibrium in the direction of
the changes `B₁` and `p₁`. -/
lemma IsStaticEquilibrium.hasDerivAt_force (h : IsStaticEquilibrium 𝓕 B J p)
    (hB : Differentiable ℝ B) (hB₁ : Differentiable ℝ B₁) (hp : Differentiable ℝ p)
    (hp₁ : Differentiable ℝ p₁) (x : Space) :
    HasDerivAt (fun ε : ℝ => 𝓕.μ₀⁻¹ • ((∇ ⨯ fun x => B x + ε • B₁ x) x ⨯ₑ₃ (B x + ε • B₁ x)) -
      ∇ (fun x => p x + ε * p₁ x) x) (linearizedForce 𝓕 B J B₁ p₁ x) 0 := by
  have hcurl (ε : ℝ) : (∇ ⨯ fun x => B x + ε • B₁ x) x = 𝓕.μ₀ • J x + ε • (∇ ⨯ B₁) x := by
    have h1 := congrFun (curl_add B (ε • B₁) hB (hB₁.const_smul ε)) x
    have h2 := congrFun (curl_smul B₁ ε hB₁) x
    rw [Pi.add_apply, h2, h.ampere, Pi.smul_apply] at h1
    exact h1
  have hgrad (ε : ℝ) : ∇ (fun x => p x + ε * p₁ x) x = ∇ p x + ε • ∇ p₁ x := by
    ext i
    simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_add (hp x) ((hp₁ x).const_mul ε), fderiv_const_mul (hp₁ x)]
    rfl
  have hpoly (ε : ℝ) : 𝓕.μ₀⁻¹ • ((∇ ⨯ fun x => B x + ε • B₁ x) x ⨯ₑ₃ (B x + ε • B₁ x)) -
      ∇ (fun x => p x + ε * p₁ x) x = ε • linearizedForce 𝓕 B J B₁ p₁ x +
        ε ^ 2 • (𝓕.μ₀⁻¹ • ((∇ ⨯ B₁) x ⨯ₑ₃ B₁ x)) := by
    have h3 (v w z : EuclideanSpace ℝ (Fin 3)) : v ⨯ₑ₃ (w + z) = v ⨯ₑ₃ w + v ⨯ₑ₃ z := by
      simp [map_add]
    rw [hcurl, hgrad, cross_add_left, h3, h3, cross_smul_left, cross_smul_left, cross_smul_left,
      cross_smul_left, cross_smul_right, cross_smul_right, h.force_balance x trivial,
        linearizedForce]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ 𝓕.μ₀_ne_zero, one_smul]
    rw [← mul_assoc, inv_mul_cancel₀ 𝓕.μ₀_ne_zero, one_mul]
    module
  rw [funext hpoly]
  refine (((hasDerivAt_id (0 : ℝ)).smul_const _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _)).congr_deriv ?_
  simp

/-!

## C. The linearized evolution equations

-/

/-- The change of the magnetic field satisfies the linearized induction equation for the velocity
`∂ξ/∂t`. -/
lemma deriv_displacementField {ξ : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hξ : ContDiff ℝ 2 ↿ξ) (hB : ContDiff ℝ 2 B) (t : Time) (x : Space) :
    ∂ₜ (fun t => displacementField B (ξ t) x) t =
      displacementField B (fun x => ∂ₜ (fun t => ξ t x) t) x := by
  have hξi (i : Fin 3) : ContDiff ℝ 2 fun q : Time × Space => ξ q.1 q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hξ
  have hBi (i : Fin 3) : ContDiff ℝ 2 fun q : Time × Space => B q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hB.comp contDiff_snd)
  have hcross : ContDiff ℝ 2 ↿(fun t x => ξ t x ⨯ₑ₃ B x) := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i
    · exact (congrArg (ContDiff ℝ 2) (funext fun q => cross_apply_zero _ _)).mpr
        (((hξi 1).mul (hBi 2)).sub ((hξi 2).mul (hBi 1)))
    · exact (congrArg (ContDiff ℝ 2) (funext fun q => cross_apply_one _ _)).mpr
        (((hξi 2).mul (hBi 0)).sub ((hξi 0).mul (hBi 2)))
    · exact (congrArg (ContDiff ℝ 2) (funext fun q => cross_apply_two _ _)).mpr
        (((hξi 0).mul (hBi 1)).sub ((hξi 1).mul (hBi 0)))
  have hξt (x : Space) : Differentiable ℝ fun t => ξ t x :=
    differentiable_fixedPosition (hξ.differentiable two_ne_zero) x
  simp only [displacementField]
  rw [time_deriv_curl_commute (fun t x => ξ t x ⨯ₑ₃ B x) t x hcross]
  simp only [Space.time_deriv_cross_const (hξt _)]

/-- The change of the pressure satisfies the linearized adiabatic law for the velocity `∂ξ/∂t`. -/
lemma deriv_displacementPressure {ξ : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hξ : ContDiff ℝ 2 ↿ξ) (t : Time) (x : Space) :
    ∂ₜ (fun t => displacementPressure γ p (ξ t) x) t =
      displacementPressure γ p (fun x => ∂ₜ (fun t => ξ t x) t) x := by
  have hξt : DifferentiableAt ℝ (fun t => ξ t x) t :=
    ((hξ.differentiable two_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const x))) t
  have h1 : DifferentiableAt ℝ (fun t => ⟪ξ t x, ∇ p x⟫_ℝ) t :=
    hξt.inner ℝ (differentiableAt_const _)
  have h2 := (div_differentiable_time ξ hξ x) t
  have h3 := Time.deriv_inner hξt (differentiableAt_const (∇ p x))
  have h4 : ∂ₜ (fun _ : Time => ∇ p x) t = 0 := by simp [Time.deriv_eq]
  rw [h4, inner_zero_right, add_zero] at h3
  simp only [displacementPressure]
  rw [← h3, ← time_deriv_div_commute ξ hξ, Time.deriv_eq, fderiv_fun_sub h1.fun_neg
    (h2.const_mul _), fderiv_fun_neg, fderiv_const_mul h2]
  rfl

/-!

## D. The conservation of energy

-/

/-- The conservation of energy for a displacement in a normed space `V`. The bilinear forms `M` and
`W` are symmetric and continuous. They stand for `∫ ρ ξ ⬝ η` and `-∫ η ⬝ ℱ ξ`. The equation of
motion is tested with all displacements in `V`. -/
lemma hasDerivAt_displacementEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M W : V →L[ℝ] V →L[ℝ] ℝ} (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    {ξ ξ' ξ'' : ℝ → V} {t : ℝ} (h₁ : HasDerivAt ξ (ξ' t) t) (h₂ : HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ η, M (ξ'' t) η = -W (ξ t) η) :
    HasDerivAt (fun t => M (ξ' t) (ξ' t) / 2 + W (ξ t) (ξ t) / 2) 0 t := by
  have h3 := ((M.hasFDerivAt.comp_hasDerivAt t h₂).clm_apply h₂).div_const 2
  have h4 := ((W.hasFDerivAt.comp_hasDerivAt t h₁).clm_apply h₁).div_const 2
  refine (h3.fun_add h4).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [hM (ξ' t) (ξ'' t), heq, hW (ξ' t) (ξ t)]
  ring

end FluidDynamics
