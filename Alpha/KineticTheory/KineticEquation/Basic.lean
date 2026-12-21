/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Basic
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
public import Alpha.ClassicalMechanics.ChargedParticle.Trajectory
import Alpha.SpaceAndTime.Time.Derivatives
/-!

# The kinetic equation

The evolution of the distribution function of a species in position and velocity.

## i. Overview

The distribution function `f(t, x, v)` of a species changes by the motion of the particles in
position and velocity and by collisions. The kinetic equation states that
`∂f/∂t + v ⬝ ∇ f + (F / m) ⬝ ∂f/∂v = C`, where `F(t, x, v)` is the force on a particle and `C` the
rate of change by collisions. Without collisions this is the Vlasov equation. Its left side is the
rate of change of `f` along the trajectory of a particle, so that a solution of the Vlasov equation
is constant on trajectories. A quantity that is constant on every trajectory is called a first
integral. A differentiable function of differentiable first integrals solves the Vlasov equation.
This is one direction of Jeans's theorem. The converse, that each solution is a function of first
integrals, is not stated here.

The number of particles is conserved if `f` satisfies a continuity equation in phase space. That
equation has the additional term `f ∂/∂v ⬝ (F / m)` on the left side. The two equations agree if the
force has no divergence in velocity space, and only then is a solution of the equation above a
density of particles that are conserved. The Lorentz force has this property, and the flow in phase
space is then incompressible. A drag force does not have it.

A function of the energy is a stationary solution in static fields. The converse fails. Without
fields every distribution that depends on the velocity alone is stationary, and it can take
different values at velocities with equal energy.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.kineticDeriv` : The left side of the kinetic equation.
- `ClassicalMechanics.IsNewtonianTrajectory.deriv_comp_phaseSpace` : It is the rate of change
  along a trajectory.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution` : Solutions of the kinetic equation without
  collisions.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.eq_on_trajectory` : They are constant on
  trajectories.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.comp` : Functions of solutions are solutions.
- `ClassicalMechanics.ChargedParticle.isVlasovSolution_energy` : The energy in static fields is a
  solution.
- `ClassicalMechanics.ChargedParticle.sum_deriv_lorentzForce` : The Lorentz force is divergence free
  in velocity space.
- `ClassicalMechanics.ChargedParticle.exists_stationary_not_function_of_energy` : A stationary
  solution need not be a function of the energy.

## iii. Table of contents

- A. The rate of change along a trajectory
- B. The Vlasov equation
- C. Functions of first integrals
- D. The energy as a first integral
- E. The divergence of the force in velocity space
- F. Stationary solutions that do not depend on the energy alone

## iv. References

* J. H. Jeans, On the theory of star-streaming and the structure of the universe, Mon. Not. R.
  Astron. Soc. 76, 70 (1915). [ref: jeans_1915]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 35, for the kinetic
  equation with a collision term. [ref: beresnyak_2023]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle) {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-!

## A. The rate of change along a trajectory

-/

/-- The left side `∂f/∂t + v ⬝ ∇ f + (F / m) ⬝ ∂f/∂v` of the kinetic equation for particles of
species `s` under the force `F`. It is the rate of change of `f` along a trajectory for every force.
For a density of particles the force must have no divergence in velocity space, as is shown for the
Lorentz force in `sum_deriv_lorentzForce`. -/
noncomputable def kineticDeriv
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : Time → Space → EuclideanSpace ℝ (Fin 3) → M) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : M :=
  ∂ₜ (fun t => f t x v) t + ∑ j, v j • ∂[j] (fun x => f t x v) x +
    s.mass⁻¹ • fderiv ℝ (f t x) v (F t x v)

/-- The left side of the kinetic equation in terms of the derivative in all variables. -/
lemma kineticDeriv_eq_fderiv {f : Time → Space → EuclideanSpace ℝ (Fin 3) → M} {t : Time}
    {x : Space} {v : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ ↿f (t, x, v)) :
    s.kineticDeriv F f t x v =
      fderiv ℝ ↿f (t, x, v) (1, ∑ j, v j • basis j, s.mass⁻¹ • F t x v) := by
  have ht : HasFDerivAt (fun t => f t x v) ((fderiv ℝ ↿f (t, x, v)).comp
      ((ContinuousLinearMap.id ℝ Time).prod 0)) t :=
    HasFDerivAt.comp (f := fun t => (t, x, v)) t hf.hasFDerivAt ((hasFDerivAt_id t).prodMk
      (hasFDerivAt_const (x, v) t))
  have hx : HasFDerivAt (fun x => f t x v) ((fderiv ℝ ↿f (t, x, v)).comp
      ((0 : Space →L[ℝ] Time).prod ((ContinuousLinearMap.id ℝ Space).prod 0))) x :=
    HasFDerivAt.comp (f := fun x => (t, x, v)) x hf.hasFDerivAt ((hasFDerivAt_const t x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)))
  have hv : HasFDerivAt (f t x) ((fderiv ℝ ↿f (t, x, v)).comp
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Time).prod
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ _)))) v :=
    HasFDerivAt.comp (f := fun v => (t, x, v)) v hf.hasFDerivAt ((hasFDerivAt_const t v).prodMk
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
  have hsplit : ((1 : Time), ∑ j, v j • (basis j : Space), s.mass⁻¹ • F t x v) =
      (1, 0, 0) + (0, ∑ j, v j • (basis j : Space), 0) + (0, 0, s.mass⁻¹ • F t x v) := by simp
  have hsum : ∑ j, v j • ∂[j] (fun x => f t x v) x =
      fderiv ℝ (fun x => f t x v) x (∑ j, v j • basis j) := by
    simp only [map_sum, map_smul, Space.deriv_eq]
  rw [hsplit, map_add, map_add, kineticDeriv, Time.deriv_eq, hsum, ← map_smul, ht.fderiv,
    hx.fderiv, hv.fderiv]
  rfl

variable {s}

/-- The left side of the kinetic equation is the rate of change along the trajectory of a
particle. -/
lemma _root_.ClassicalMechanics.IsNewtonianTrajectory.deriv_comp_phaseSpace
    {x : Time → Space} (h : IsNewtonianTrajectory s.mass F x)
    {f : Time → Space → EuclideanSpace ℝ (Fin 3) → M} (hf : Differentiable ℝ ↿f) (t : Time) :
    ∂ₜ (fun t => f t (x t) (∂ₜᵥ x t)) t = s.kineticDeriv F f t (x t) (∂ₜᵥ x t) := by
  have hx := h.differentiable_position
  have hv := h.differentiable_velocity
  have hcomp := (hf (t, x t, ∂ₜᵥ x t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).prodMk ((hx t).hasFDerivAt.prodMk (hv t).hasFDerivAt))
  have hpos : fderiv ℝ x t 1 = ∑ j, ∂ₜᵥ x t j • basis j := by
    ext i
    simp [derivVec_space hx, deriv_space hx, Time.deriv_eq, basis_apply]
  have hvel : fderiv ℝ (∂ₜᵥ x) t 1 = s.mass⁻¹ • F t (x t) (∂ₜᵥ x t) := by
    rw [← h.newton_second_law t, inv_smul_smul₀ s.mass_ne_zero, Time.deriv_eq]
  rw [kineticDeriv_eq_fderiv s (hf _), ← hpos, ← hvel, Time.deriv_eq]
  exact congrArg (fun L => L 1) hcomp.fderiv

/-!

## B. The Vlasov equation

-/

variable (s) in
/-- The function `f` satisfies the kinetic equation with the force `F` and the collision term `C`
for particles of species `s`. -/
structure IsKineticSolution (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (C f : Time → Space → EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The kinetic equation. -/
  equation : ∀ t x v, s.kineticDeriv F f t x v = C t x v
  /-- The function is differentiable in time, space and velocity. -/
  differentiable : Differentiable ℝ ↿f

variable (s) in
/-- The function `f` satisfies the kinetic equation without collisions, known as the Vlasov
equation, with the force `F`. -/
structure IsVlasovSolution (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : Time → Space → EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The Vlasov equation. -/
  equation : ∀ t x v, s.kineticDeriv F f t x v = 0
  /-- The function is differentiable in time, space and velocity. -/
  differentiable : Differentiable ℝ ↿f

/-- A solution of the Vlasov equation solves the kinetic equation without collisions. -/
lemma IsVlasovSolution.isKineticSolution {f : Time → Space → EuclideanSpace ℝ (Fin 3) → M}
    (hf : s.IsVlasovSolution F f) : s.IsKineticSolution F (fun _ _ _ => 0) f :=
  ⟨hf.equation, hf.differentiable⟩

/-- A solution of the Vlasov equation is constant on every trajectory. -/
lemma IsVlasovSolution.eq_on_trajectory {f : Time → Space → EuclideanSpace ℝ (Fin 3) → M}
    (hf : s.IsVlasovSolution F f) {x : Time → Space}
    (h : IsNewtonianTrajectory s.mass F x) (t t' : Time) :
    f t (x t) (∂ₜᵥ x t) = f t' (x t') (∂ₜᵥ x t') := by
  have hfd := hf.differentiable
  have hd : Differentiable ℝ fun t => f t (x t) (∂ₜᵥ x t) :=
    hfd.comp (differentiable_id.prodMk (h.differentiable_position.prodMk h.differentiable_velocity))
  refine Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t'
  rw [h.deriv_comp_phaseSpace hfd, hf.equation]

/-!

## C. Functions of first integrals

-/

/-- The chain rule for the left side of the kinetic equation. -/
lemma kineticDeriv_comp {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {I : Time → Space → EuclideanSpace ℝ (Fin 3) → M} {G : M → N} {t : Time} {x : Space}
    {v : EuclideanSpace ℝ (Fin 3)} (hI : DifferentiableAt ℝ ↿I (t, x, v))
    (hG : DifferentiableAt ℝ G (I t x v)) :
    s.kineticDeriv F (fun t x v => G (I t x v)) t x v =
      fderiv ℝ G (I t x v) (s.kineticDeriv F I t x v) := by
  have hc : HasFDerivAt ↿(fun t x v => G (I t x v))
      ((fderiv ℝ G (I t x v)).comp (fderiv ℝ ↿I (t, x, v))) (t, x, v) :=
    HasFDerivAt.comp (t, x, v) (f := ↿I) hG.hasFDerivAt hI.hasFDerivAt
  rw [kineticDeriv_eq_fderiv s hc.differentiableAt, kineticDeriv_eq_fderiv s hI, hc.fderiv,
    ContinuousLinearMap.comp_apply]

/-- **Jeans's theorem.** A differentiable function of differentiable first integrals satisfies the
Vlasov equation. Several first integrals are combined into one with values in a product space. The
first integrals are given here as solutions of the Vlasov equation. -/
theorem IsVlasovSolution.comp {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {I : Time → Space → EuclideanSpace ℝ (Fin 3) → M} (hI : s.IsVlasovSolution F I)
    {G : M → N} (hG : Differentiable ℝ G) :
    s.IsVlasovSolution F fun t x v => G (I t x v) := by
  refine ⟨fun t x v => ?_, hG.comp hI.differentiable⟩
  rw [kineticDeriv_comp (hI.differentiable _) (hG _), hI.equation, map_zero]

/-!

## D. The energy as a first integral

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
    s.IsVlasovSolution (s.lorentzForce (fun _ x => -(∇ φ x)) B) (fun _ => s.energy φ) := by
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
    s.IsVlasovSolution (s.lorentzForce (fun _ x => -(∇ φ x)) B)
      fun _ x v => G (s.energy φ x v) :=
  (isVlasovSolution_energy hφ B).comp hG

/-!

## E. The divergence of the force in velocity space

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

## F. Stationary solutions that do not depend on the energy alone

-/

/-- Without fields a differentiable function of the velocity is a stationary solution. -/
lemma isVlasovSolution_of_velocity {G : EuclideanSpace ℝ (Fin 3) → M} (hG : Differentiable ℝ G) :
    s.IsVlasovSolution (s.lorentzForce 0 0) fun _ _ v => G v := by
  refine ⟨fun t x v => ?_, hG.comp (differentiable_snd.comp differentiable_snd)⟩
  have hF : s.lorentzForce 0 0 t x v = 0 := by
    simp [lorentzForce]
  simp [kineticDeriv, hF, Time.deriv_eq, Space.deriv_eq]

variable (s) in
/-- Without fields there is a nonnegative stationary solution that is not a function of the
energy. -/
lemma exists_stationary_not_function_of_energy :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ v, 0 < G v) ∧
      s.IsVlasovSolution (s.lorentzForce 0 0) (fun _ _ v => G v) ∧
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
