/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Energy
public import Alpha.KineticTheory.KineticEquation.Basic
/-!

# Stationary solutions of the Vlasov equation

Functions of the energy as solutions of the Vlasov equation in static fields.

## i. Overview

A differentiable function of a solution of the Vlasov equation is again a solution. The energy
`m |v|² / 2 + q φ(x)` in a static electric potential `φ` is constant on the trajectories of the
particles, also in the presence of a magnetic field, because the magnetic force does no work. Every
differentiable function of the energy is therefore a stationary solution of the Vlasov equation.

The converse fails. Without fields every distribution that depends on the velocity alone is
stationary, and it can take different values at velocities with equal energy.

## ii. Key results

- `ChargedParticle.IsVlasovSolution.comp` : Functions of a solution are solutions.
- `ChargedParticle.isVlasovSolution_comp_energy` : Functions of the energy are solutions.
- `ChargedParticle.exists_stationary_not_function_of_energy` : A stationary solution need not be a
  function of the energy.

## iii. Table of contents

- A. Functions of a solution
- B. Functions of the energy
- C. Functions of the velocity

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open KineticTheory
open Time Space InnerProductSpace Electromagnetism

variable {s : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {f : Time → Space → VelocityDistribution}

/-!

## A. Functions of a solution

-/

/-- The chain rule for the Vlasov operator. -/
lemma vlasovOperator_comp {G : ℝ → ℝ} {t : Time} {x : Space} {v : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ ↿f (t, x, v)) (hG : DifferentiableAt ℝ G (f t x v)) :
    s.vlasovOperator E B (fun t x v => G (f t x v)) t x v =
      _root_.deriv G (f t x v) * s.vlasovOperator E B f t x v := by
  have hc : HasFDerivAt ↿(fun t x v => G (f t x v))
      ((fderiv ℝ G (f t x v)).comp (fderiv ℝ ↿f (t, x, v))) (t, x, v) :=
    HasFDerivAt.comp (t, x, v) (f := ↿f) hG.hasFDerivAt hf.hasFDerivAt
  rw [vlasovOperator_eq_fderiv hc.differentiableAt, vlasovOperator_eq_fderiv hf, hc.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- A differentiable function of a solution of the Vlasov equation is again a solution. -/
lemma IsVlasovSolution.comp (hf : s.IsVlasovSolution E B f) {G : ℝ → ℝ}
    (hG : Differentiable ℝ G) : s.IsVlasovSolution E B fun t x v => G (f t x v) := by
  refine ⟨fun t x v => ?_, hG.comp hf.differentiable⟩
  rw [vlasovOperator_comp (hf.differentiable _) (hG _), hf.vlasovOperator_eq_zero, mul_zero]
  rfl

/-!

## B. Functions of the energy

-/

/-- The derivative of the kinetic energy with respect to the velocity. -/
lemma hasFDerivAt_kineticEnergy (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt s.kineticEnergy (s.mass • innerSL ℝ v) v := by
  have h : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => s.mass / 2 * ⟪v, v⟫_ℝ)
      ((s.mass / 2) • (fderivInnerCLM ℝ (v, v)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) v :=
    ((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).const_mul _
  have hE : s.kineticEnergy = fun v => s.mass / 2 * ⟪v, v⟫_ℝ := by
    funext v
    rw [kineticEnergy, ← real_inner_self_eq_norm_sq]
    ring
  rw [hE]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm w v]
  ring

/-- The energy in a static electric potential is a differentiable function on phase space. -/
lemma differentiable_energy {φ : Space → ℝ} (hφ : Differentiable ℝ φ) :
    Differentiable ℝ ↿(fun _ : Time => s.energy φ) := by
  have h1 : Differentiable ℝ s.kineticEnergy := fun v =>
    hasFDerivAt_kineticEnergy v |>.differentiableAt
  exact (h1.comp (differentiable_snd.comp differentiable_snd)).add
    ((hφ.comp (differentiable_fst.comp differentiable_snd)).const_mul _)

/-- The energy satisfies the Vlasov equation in a static electric field, also in the presence of a
magnetic field that may depend on time and position. -/
lemma isVlasovSolution_energy {φ : Space → ℝ} (hφ : Differentiable ℝ φ) (B : MagneticField) :
    s.IsVlasovSolution (fun _ x => -(∇ φ x)) B (fun _ => s.energy φ) := by
  refine ⟨fun t x v => ?_, differentiable_energy hφ⟩
  have ht : ∂ₜ (fun t => s.energy φ x v) t = 0 := by simp [energy, Time.deriv_eq]
  have hx (j : Fin 3) : ∂[j] (fun x => s.energy φ x v) x = s.charge * ∂[j] φ x := by
    simp only [energy, potentialEnergy, Space.deriv_eq]
    rw [fderiv_const_add, fderiv_const_mul (hφ x)]
    simp
  have hv : fderiv ℝ (s.energy φ x) v = s.mass • innerSL ℝ v :=
    ((hasFDerivAt_kineticEnergy v).add_const (s.charge * φ x)).fderiv
  have hsum : ∑ j, v j * ∂[j] φ x = ⟪v, ∇ φ x⟫_ℝ := (inner_grad_eq φ v x).symm
  change _ = (0 : ℝ)
  rw [vlasovOperator, ht, hv, _root_.smul_apply, innerSL_apply_apply, real_inner_comm,
    inner_lorentzForce_velocity]
  simp only [hx, smul_eq_mul, inner_neg_right, inv_mul_cancel_left₀ s.mass_ne_zero,
    mul_left_comm _ s.charge, ← Finset.mul_sum, hsum, real_inner_comm v]
  ring

/-- A differentiable function of the energy is a solution of the Vlasov equation in a static
electric field and any magnetic field. -/
lemma isVlasovSolution_comp_energy {φ : Space → ℝ} (hφ : Differentiable ℝ φ) (B : MagneticField)
    {G : ℝ → ℝ} (hG : Differentiable ℝ G) :
    s.IsVlasovSolution (fun _ x => -(∇ φ x)) B
      fun _ x v => G (s.energy φ x v) :=
  (isVlasovSolution_energy hφ B).comp hG

/-!

## C. Functions of the velocity

-/

/-- Without fields a differentiable function of the velocity is a stationary solution. -/
lemma isVlasovSolution_of_velocity {G : VelocityDistribution} (hG : Differentiable ℝ G) :
    s.IsVlasovSolution 0 0 fun _ _ v => G v := by
  refine ⟨fun t x v => ?_, hG.comp (differentiable_snd.comp differentiable_snd)⟩
  have hF : s.lorentzForce 0 0 t x v = 0 := by
    simp [lorentzForce]
  simp [vlasovOperator, hF, Time.deriv_eq, Space.deriv_eq]

variable (s) in
/-- Without fields there is a nonnegative stationary solution that is not a function of the
energy. -/
lemma exists_stationary_not_function_of_energy :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ v, 0 < G v) ∧
      s.IsVlasovSolution 0 0 (fun _ _ v => G v) ∧
        ¬ ∃ g : ℝ → ℝ, ∀ v, G v = g (s.kineticEnergy v) := by
  refine ⟨fun v => Real.exp (v 0 - ‖v‖ ^ 2), fun v => Real.exp_pos _,
    isVlasovSolution_of_velocity ?_, ?_⟩
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable).sub
      (differentiable_id.norm_sq ℝ)).exp
  rintro ⟨g, hg⟩
  have h1 := hg (EuclideanSpace.single 0 1)
  have h2 := hg (-EuclideanSpace.single 0 1)
  have hE : s.kineticEnergy (-EuclideanSpace.single 0 1) =
      s.kineticEnergy (EuclideanSpace.single 0 1) := by simp [kineticEnergy]
  rw [hE, ← h1, Real.exp_eq_exp] at h2
  norm_num at h2

end ClassicalMechanics.ChargedParticle
