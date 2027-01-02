/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
public import Alpha.KineticTheory.VelocityDistribution.Basic
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# The kinetic equation of charged particles

The evolution of the distribution function of a species in given electric and magnetic fields.

## i. Overview

The distribution function `f(t, x, v)` of particles of mass `m` and charge `q` changes by the motion
of the particles in position and velocity and by collisions. The kinetic equation states that
`∂f/∂t + v ⬝ ∇ f + (q / m) (E + v ⨯ B) ⬝ ∂f/∂v = C`, in SI units, where `C` is the rate of change by
collisions. Without collisions this is the Vlasov equation. The motion is nonrelativistic. The
fields are given here. The equations for fields that the particles produce are in
`Alpha/Plasma/KineticEquation/`.

The left side is the rate of change of `f` along the trajectory of a particle, so that a solution of
the Vlasov equation is constant on trajectories. The Lorentz force has no divergence in velocity
space. The left side is therefore also a divergence in phase space, and the equation expresses the
conservation of particles.

Particles without charge are included, and move freely. Other forces, such as gravity, are not
included.

## ii. Key results

- `ChargedParticle.vlasovOperator` : The left side of the kinetic equation.
- `ChargedParticle.IsSolution.deriv_distribution` : It is the rate of change along a trajectory.
- `ChargedParticle.sum_deriv_lorentzForce` : The Lorentz force has no divergence in velocity space.
- `ChargedParticle.vlasovOperator_eq_divergence` : The operator as a divergence in phase space.
- `ChargedParticle.IsKineticSolution` : Solutions of the kinetic equation.
- `ChargedParticle.IsVlasovSolution` : Solutions of the kinetic equation without collisions.
- `ChargedParticle.IsVlasovSolution.eq_on_trajectory` : They are constant on trajectories.

## iii. Table of contents

- A. The Vlasov operator
- B. The rate of change along a trajectory
- C. The conservative form
- D. Solutions of the kinetic equation

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 35, for the kinetic
  equation with a collision term. [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open KineticTheory
open Time Space Electromagnetism Matrix

/-!

## A. The Vlasov operator

-/

/-- The left side `∂f/∂t + v ⬝ ∇ f + (q / m) (E + v ⨯ B) ⬝ ∂f/∂v` of the kinetic equation, for the
distribution function `f` of particles of mass `m` and charge `q` in the electric field `E` and the
magnetic field `B`, in SI units. -/
noncomputable def vlasovOperator (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (f : Time → Space → VelocityDistribution) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∂ₜ (fun t => f t x v) t + ∑ j, v j * ∂[j] (fun x => f t x v) x +
    S.mass⁻¹ * fderiv ℝ (f t x) v (S.lorentzForce E B t x v)

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {f C : Time → Space → VelocityDistribution}

/-- The Vlasov operator in terms of the derivative in all variables. -/
lemma vlasovOperator_eq_fderiv {t : Time} {x : Space} {v : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ ↿f (t, x, v)) :
    S.vlasovOperator E B f t x v = fderiv ℝ ↿f (t, x, v)
      (1, ∑ j, v j • basis j, S.mass⁻¹ • S.lorentzForce E B t x v) := by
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
  have hsplit : ((1 : Time), ∑ j, v j • (basis j : Space), S.mass⁻¹ • S.lorentzForce E B t x v) =
      (1, 0, 0) + (0, ∑ j, v j • (basis j : Space), 0) +
        (0, 0, S.mass⁻¹ • S.lorentzForce E B t x v) := by
    simp
  have hsum : ∑ j, v j * ∂[j] (fun x => f t x v) x =
      fderiv ℝ (fun x => f t x v) x (∑ j, v j • basis j) := by
    simp only [map_sum, map_smul, Space.deriv_eq, smul_eq_mul]
  rw [hsplit, map_add, map_add, vlasovOperator, ← smul_eq_mul, Time.deriv_eq, hsum, ← map_smul,
    ht.fderiv, hx.fderiv, hv.fderiv]
  rfl

/-!

## B. The rate of change along a trajectory

-/

/-- The Vlasov operator gives the rate of change of a distribution function along the trajectory of
a particle. -/
lemma IsSolution.deriv_distribution {x : Time → Space} (h : S.IsSolution E B x)
    (hf : Differentiable ℝ ↿f) (t : Time) :
    ∂ₜ (fun t => f t (x t) (∂ₜᵥ x t)) t = S.vlasovOperator E B f t (x t) (∂ₜᵥ x t) := by
  have hx := h.differentiable_position
  have hcomp := (hf (t, x t, ∂ₜᵥ x t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).prodMk
      ((hx t).hasFDerivAt.prodMk (h.differentiable_velocity t).hasFDerivAt))
  have hpos : fderiv ℝ x t 1 = ∑ j, ∂ₜᵥ x t j • basis j := by
    ext i
    simp [derivVec_space hx, deriv_space hx, Time.deriv_eq, basis_apply]
  rw [vlasovOperator_eq_fderiv (hf _), ← hpos, ← h.acceleration_eq, Time.deriv_eq, Time.deriv_eq]
  exact congrArg (fun L => L 1) hcomp.fderiv

/-!

## C. The conservative form

-/

/-- The components of the Lorentz force are differentiable functions of the velocity. -/
lemma differentiable_lorentzForce_apply (t : Time) (x : Space) (i : Fin 3) :
    Differentiable ℝ fun v => S.lorentzForce E B t x v i := by
  fin_cases i <;>
  simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
  fun_prop

/-- The Lorentz force has no divergence in velocity space. Since the velocity does not depend on
the position, the flow of particles in phase space is incompressible. -/
lemma sum_deriv_lorentzForce (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, fderiv ℝ (fun v => S.lorentzForce E B t x v i) v (EuclideanSpace.single i 1) = 0 := by
  have h (i : Fin 3) : fderiv ℝ (fun v => S.lorentzForce E B t x v i) v
      (EuclideanSpace.single i 1) = S.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i := by
    have hline : HasDerivAt (fun r : ℝ =>
        S.lorentzForce E B t x (v + r • EuclideanSpace.single i 1) i)
        (S.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i) 0 := by
      have hl (r : ℝ) : S.lorentzForce E B t x (v + r • EuclideanSpace.single i 1) i =
          S.lorentzForce E B t x v i +
            r * (S.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i) := by
        simp only [lorentzForce, cross_add_left, cross_smul_left, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul]
        ring
      simp only [hl]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (S.charge * (EuclideanSpace.single i 1 ⨯ₑ₃ B t x) i)).const_add
          (S.lorentzForce E B t x v i)
    exact (differentiable_lorentzForce_apply t x i v).lineDeriv_eq_fderiv.symm.trans
      (HasLineDerivAt.lineDeriv hline)
  simp only [h, Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  simp

/-- The Vlasov operator is a divergence in phase space, because the Lorentz force has no divergence
in velocity space. -/
lemma vlasovOperator_eq_divergence {t : Time} {x : Space} {v : EuclideanSpace ℝ (Fin 3)}
    (hx : DifferentiableAt ℝ (fun x => f t x v) x) (hv : DifferentiableAt ℝ (f t x) v) :
    S.vlasovOperator E B f t x v =
      ∂ₜ (fun t => f t x v) t + ∑ j, ∂[j] (fun x => v j * f t x v) x + ∑ i, fderiv ℝ
        (fun v => S.mass⁻¹ * S.lorentzForce E B t x v i * f t x v) v (.single i 1) := by
  have h1 (j : Fin 3) : ∂[j] (fun x => v j * f t x v) x = v j * ∂[j] (fun x => f t x v) x := by
    rw [Space.deriv_eq, fderiv_const_mul hx, _root_.smul_apply, smul_eq_mul, Space.deriv_eq]
  have h2 (i : Fin 3) : fderiv ℝ (fun v => S.mass⁻¹ * S.lorentzForce E B t x v i * f t x v) v
      (.single i 1) = S.mass⁻¹ * (S.lorentzForce E B t x v i * fderiv ℝ (f t x) v (.single i 1)) +
        S.mass⁻¹ * f t x v *
          fderiv ℝ (fun v => S.lorentzForce E B t x v i) v (.single i 1) := by
    have hF := differentiable_lorentzForce_apply (S := S) (E := E) (B := B) t x i v
    rw [((hF.hasFDerivAt.const_mul S.mass⁻¹).fun_mul hv.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have h3 : fderiv ℝ (f t x) v (S.lorentzForce E B t x v) =
      ∑ i, S.lorentzForce E B t x v i * fderiv ℝ (f t x) v (.single i 1) := by
    have hw : S.lorentzForce E B t x v =
        ∑ i, S.lorentzForce E B t x v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [vlasovOperator, h1, h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_deriv_lorentzForce, mul_zero, add_zero]

/-!

## D. Solutions of the kinetic equation

-/

/-- The distribution function `f` satisfies the kinetic equation with the collision term `C` for
particles of species `S` in the electric field `E` and the magnetic field `B`. -/
structure IsKineticSolution (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (C f : Time → Space → VelocityDistribution) : Prop where
  /-- The kinetic equation. -/
  equation : ∀ t x v, S.vlasovOperator E B f t x v = C t x v
  /-- The function is differentiable in time, space and velocity. -/
  differentiable : Differentiable ℝ ↿f

/-- The distribution function `f` satisfies the kinetic equation without collisions, known as the
Vlasov equation. -/
abbrev IsVlasovSolution (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (f : Time → Space → VelocityDistribution) : Prop := S.IsKineticSolution E B 0 f

/-- The Vlasov equation. -/
lemma IsVlasovSolution.vlasovOperator_eq_zero (hf : S.IsVlasovSolution E B f) (t : Time)
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : S.vlasovOperator E B f t x v = 0 :=
  hf.equation t x v

/-- A solution of the Vlasov equation is constant on every trajectory. -/
lemma IsVlasovSolution.eq_on_trajectory (hf : S.IsVlasovSolution E B f) {x : Time → Space}
    (h : S.IsSolution E B x) (t t' : Time) : f t (x t) (∂ₜᵥ x t) = f t' (x t') (∂ₜᵥ x t') := by
  have hd : Differentiable ℝ fun t => f t (x t) (∂ₜᵥ x t) := hf.differentiable.comp
    (differentiable_id.prodMk (h.differentiable_position.prodMk h.differentiable_velocity))
  refine Time.eq_of_deriv_eq_zero hd (fun t => ?_) t t'
  rw [h.deriv_distribution hf.differentiable, hf.vlasovOperator_eq_zero]

end ClassicalMechanics.ChargedParticle
