/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Energy
public import Alpha.ClassicalMechanics.ChargedParticle.Trajectory
public import Alpha.KineticTheory.KineticEquation.PhaseFlow
import Alpha.SpaceAndTime.Space.CrossProduct
import Alpha.SpaceAndTime.Time.Derivatives
/-!

# The Vlasov equation with the Lorentz force

The kinetic equation of a species of charged particles in an electric and a magnetic field.

## i. Overview

For a species of charged particles with mass `m` and charge `q` the force in the kinetic equation
is the Lorentz force `q (E + v ⨯ B)`. This module collects the properties of the kinetic equation
that depend on this form of the force.

The energy `m |v|² / 2 + q φ(x)` in a static electric potential `φ` is constant on the trajectories
also in the presence of a magnetic field, because the magnetic force does no work. Every
differentiable function of the energy is then a stationary solution of the Vlasov equation. The
converse fails. Without fields every distribution that depends on the velocity alone is stationary,
and it can take different values at velocities with equal energy.

The Lorentz force has no divergence in velocity space. The flow of the particles in phase space
then preserves the volume, by Liouville's theorem.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.isVlasovSolution_energy` : The energy in static fields is a
  solution.
- `ClassicalMechanics.ChargedParticle.sum_deriv_lorentzForce` : The Lorentz force is divergence
  free in velocity space.
- `KineticTheory.IsPhaseFlow.measurePreserving_lorentzForce` : The flow of charged particles
  preserves the volume of phase space.
- `ClassicalMechanics.ChargedParticle.exists_stationary_not_function_of_energy` : A stationary
  solution need not be a function of the energy.

## iii. Table of contents

- A. The energy as a first integral
- B. The divergence of the Lorentz force in velocity space
- C. Conservation of the volume of phase space
- D. Stationary solutions that do not depend on the energy alone

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

open ClassicalMechanics KineticTheory
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory

namespace ClassicalMechanics.ChargedParticle

variable {s : ChargedParticle} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-!

## A. The energy as a first integral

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
    IsVlasovSolution s.mass (s.lorentzForce (fun _ x => -(∇ φ x)) B) (fun _ => s.energy φ) := by
  refine ⟨fun t x v => ?_, differentiable_energy hφ⟩
  have ht : ∂ₜ (fun t => s.energy φ x v) t = 0 := by simp [energy, Time.deriv_eq]
  have hx (j : Fin 3) : ∂[j] (fun x => s.energy φ x v) x = s.charge * ∂[j] φ x := by
    simp only [energy, potentialEnergy, Space.deriv_eq]
    rw [fderiv_const_add, fderiv_const_mul (hφ x)]
    simp
  have hv : fderiv ℝ (s.energy φ x) v = s.mass • innerSL ℝ v :=
    ((hasFDerivAt_kineticEnergy v).add_const (s.charge * φ x)).fderiv
  have hsum : ∑ j, v j * ∂[j] φ x = ⟪v, ∇ φ x⟫_ℝ := (inner_grad_eq φ v x).symm
  rw [kineticDeriv, ht, hv, _root_.smul_apply, innerSL_apply_apply, real_inner_comm,
    inner_lorentzForce_velocity]
  simp only [hx, smul_eq_mul, inner_neg_right, inv_mul_cancel_left₀ s.mass_ne_zero,
    mul_left_comm _ s.charge, ← Finset.mul_sum, hsum, real_inner_comm v]
  ring

/-- A differentiable function of the energy is a solution of the Vlasov equation in a static
electric field and any magnetic field. -/
lemma isVlasovSolution_comp_energy {φ : Space → ℝ} (hφ : Differentiable ℝ φ) (B : MagneticField)
    {G : ℝ → ℝ} (hG : Differentiable ℝ G) :
    IsVlasovSolution s.mass (s.lorentzForce (fun _ x => -(∇ φ x)) B)
      fun _ x v => G (s.energy φ x v) :=
  (isVlasovSolution_energy hφ B).comp hG

/-!

## B. The divergence of the Lorentz force in velocity space

-/

/-- The Lorentz force has no divergence in velocity space. Since the velocity does not depend on
the position, the flow of particles in phase space is incompressible. -/
lemma sum_deriv_lorentzForce (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, fderiv ℝ (fun v => s.lorentzForce E B t x v i) v (EuclideanSpace.single i 1) = 0 := by
  have h (i : Fin 3) : fderiv ℝ (fun v => s.lorentzForce E B t x v i) v
      (EuclideanSpace.single i 1) = s.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i := by
    have hline : HasDerivAt (fun r : ℝ =>
        s.lorentzForce E B t x (v + r • EuclideanSpace.single i 1) i)
        (s.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i) 0 := by
      have hl (r : ℝ) : s.lorentzForce E B t x (v + r • EuclideanSpace.single i 1) i =
          s.lorentzForce E B t x v i +
            r * (s.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i) := by
        simp only [lorentzForce, cross_add_left, cross_smul_left, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul]
        ring
      simp only [hl]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (s.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i)).const_add
          (s.lorentzForce E B t x v i)
    have hd : DifferentiableAt ℝ (fun v => s.lorentzForce E B t x v i) v := by
      fin_cases i <;>
      simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
      fun_prop
    exact hd.lineDeriv_eq_fderiv.symm.trans (HasLineDerivAt.lineDeriv hline)
  simp only [h, Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  simp

/-!

## C. Conservation of the volume of phase space

-/

/-- The flow of charged particles in an electromagnetic field preserves the volume of phase
space. -/
lemma _root_.KineticTheory.IsPhaseFlow.measurePreserving_lorentzForce {E : ElectricField}
    {B : MagneticField}
    {Φ : Time → Space × EuclideanSpace ℝ (Fin 3) → Space × EuclideanSpace ℝ (Fin 3)}
    (h : IsPhaseFlow s.mass (s.lorentzForce E B) Φ) (hE : ∀ t, Differentiable ℝ (E t))
    (hB : ∀ t, Differentiable ℝ (B t)) (t : Time) :
    MeasurePreserving (Φ t) (volume.prod volume) (volume.prod volume) := by
  refine h.measurePreserving s.mass_pos (fun t => ?_)
    (fun t x v => sum_deriv_lorentzForce E B t x v) t
  have h1 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) => E t z.1 :=
    (hE t).comp differentiable_fst
  have h2 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) => B t z.1 :=
    (hB t).comp differentiable_fst
  refine differentiable_euclidean.mpr fun i => ?_
  fin_cases i <;>
  simp only [Function.HasUncurry.uncurry, id, lorentzForce, PiLp.smul_apply, PiLp.add_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two] <;>
  fun_prop

/-!

## D. Stationary solutions that do not depend on the energy alone

-/

/-- Without fields a differentiable function of the velocity is a stationary solution. -/
lemma isVlasovSolution_of_velocity {G : EuclideanSpace ℝ (Fin 3) → M} (hG : Differentiable ℝ G) :
    IsVlasovSolution s.mass (s.lorentzForce 0 0) fun _ _ v => G v := by
  refine ⟨fun t x v => ?_, hG.comp (differentiable_snd.comp differentiable_snd)⟩
  have hF : s.lorentzForce 0 0 t x v = 0 := by
    simp [lorentzForce]
  simp [kineticDeriv, hF, Time.deriv_eq, Space.deriv_eq]

variable (s) in
/-- Without fields there is a nonnegative stationary solution that is not a function of the
energy. -/
lemma exists_stationary_not_function_of_energy :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ v, 0 < G v) ∧
      IsVlasovSolution s.mass (s.lorentzForce 0 0) (fun _ _ v => G v) ∧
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
