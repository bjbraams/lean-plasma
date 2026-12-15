/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Physlib.Electromagnetism.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
public import Plasma.Species.Basic
public import Plasma.VectorCalculus.CrossProduct
/-!

# The motion of a charged particle

## i. Overview

A particle of charge `q` and mass `m` at position `x` with velocity `v` obeys Newton's equation
`m dv/dt = q (E(t, x) + v ⨯ B(t, x))` in prescribed electric and magnetic fields. The motion is
taken to be nonrelativistic, and radiation by the particle is neglected.

The magnetic force does no work. The rate of change of the kinetic energy is therefore the power
`q E ⬝ v` delivered by the electric field. The kinetic energy is constant in a purely magnetic
field, even when that field depends on time and space, and the total energy is constant in an
electrostatic field given by a potential that does not depend on time.

## ii. Key results

- `Plasma.Species.IsTrajectory` : Newton's equation for a force that depends on time, position and
  velocity.
- `Plasma.Species.lorentzForce` : The Lorentz force.
- `Plasma.Species.IsTrajectory.deriv_kineticEnergy` : The rate of change of the kinetic energy is
  the power delivered by the force.
- `Plasma.Species.IsTrajectory.kineticEnergy_eq_of_magnetic` : The kinetic energy is constant in a
  magnetic field.
- `Plasma.Species.IsTrajectory.energy_eq_of_electrostatic` : The total energy is constant in a
  magnetic field and a static electrostatic potential.

## iii. Table of contents

- A. Calculus along a trajectory
- B. Newton's equation
- C. The Lorentz force
- D. The kinetic energy
- E. The total energy in an electrostatic potential

## iv. References

* None.
-/

@[expose] public section

/-!

## A. Calculus along a trajectory

-/

namespace Time

open InnerProductSpace

/-- A function of time with vanishing derivative is constant. -/
lemma eq_of_deriv_eq_zero {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    (hf : Differentiable ℝ f) (h : ∀ t, ∂ₜ f t = 0) (t t' : Time) : f t = f t' := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hf (fun t => ?_) t t'
  ext y
  have hy : y = y.val • (1 : Time) := by
    ext
    simp
  rw [hy, map_smul, ← Time.deriv_eq, h]
  simp

/-- The product rule for the inner product of two time-dependent vectors. -/
lemma deriv_inner {f g : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∂ₜ (fun t => ⟪f t, g t⟫_ℝ) t = ⟪f t, ∂ₜ g t⟫_ℝ + ⟪∂ₜ f t, g t⟫_ℝ :=
  fderiv_inner_apply ℝ hf hg 1

end Time

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

namespace Species

variable (s : Species)

/-!

## B. Newton's equation

-/

/-- The trajectory `x` satisfies Newton's equation for a particle of species `s` under the force
`F t x v`, which may depend on time, position and velocity. -/
structure IsTrajectory (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) : Prop where
  differentiable_position : Differentiable ℝ x
  differentiable_velocity : Differentiable ℝ (∂ₜᵥ x)
  newton : ∀ t, s.mass • ∂ₜ (∂ₜᵥ x) t = F t (x t) (∂ₜᵥ x t)

/-!

## C. The Lorentz force

-/

/-- The Lorentz force `q (E(t, x) + v ⨯ B(t, x))` on a particle of species `s`. -/
noncomputable def lorentzForce (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  s.charge • (E t x + v ⨯ₑ₃ B t x)

/-- The magnetic part of the Lorentz force does no work. -/
lemma inner_lorentzForce_self (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.lorentzForce E B t x v, v⟫_ℝ = s.charge * ⟪E t x, v⟫_ℝ := by
  rw [lorentzForce, real_inner_smul_left, inner_add_left, inner_cross_left_self, add_zero]

/-!

## D. The kinetic energy

-/

/-- The kinetic energy `m |v|² / 2` of a particle of species `s` with velocity `v`. -/
noncomputable def kineticEnergy (v : EuclideanSpace ℝ (Fin 3)) : ℝ := s.mass * ⟪v, v⟫_ℝ / 2

/-- The kinetic energy in terms of the speed. -/
lemma kineticEnergy_eq_norm (v : EuclideanSpace ℝ (Fin 3)) :
    s.kineticEnergy v = s.mass * ‖v‖ ^ 2 / 2 := by
  rw [kineticEnergy, real_inner_self_eq_norm_sq]

namespace IsTrajectory

variable {s} {x : Time → Space}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {E : ElectricField} {B : MagneticField}

/-- The kinetic energy is a differentiable function of time along a trajectory. -/
lemma differentiable_kineticEnergy (h : s.IsTrajectory F x) :
    Differentiable ℝ fun t => s.kineticEnergy (∂ₜᵥ x t) := by
  have hv := h.differentiable_velocity
  simp only [kineticEnergy, div_eq_mul_inv]
  exact ((hv.inner ℝ hv).const_mul s.mass).mul_const _

/-- The rate of change of the kinetic energy is the power delivered by the force. -/
lemma deriv_kineticEnergy (h : s.IsTrajectory F x) (t : Time) :
    ∂ₜ (fun t => s.kineticEnergy (∂ₜᵥ x t)) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  have hv := h.differentiable_velocity t
  have key : (fun t => s.kineticEnergy (∂ₜᵥ x t)) =
      fun t => (s.mass / 2) • ⟪∂ₜᵥ x t, ∂ₜᵥ x t⟫_ℝ := by
    funext t
    rw [kineticEnergy, smul_eq_mul]
    ring
  rw [key, Time.deriv_eq, fderiv_fun_const_smul (hv.inner ℝ hv), _root_.smul_apply,
    ← Time.deriv_eq, Time.deriv_inner hv hv, ← h.newton t, real_inner_smul_left,
    real_inner_comm (∂ₜ (∂ₜᵥ x) t), smul_eq_mul]
  ring

/-- In electric and magnetic fields the kinetic energy changes at the rate `q E ⬝ v`. -/
lemma deriv_kineticEnergy_lorentzForce (h : s.IsTrajectory (s.lorentzForce E B) x) (t : Time) :
    ∂ₜ (fun t => s.kineticEnergy (∂ₜᵥ x t)) t = s.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [h.deriv_kineticEnergy, inner_lorentzForce_self]

/-- The kinetic energy is constant in a magnetic field, which may depend on time and space. -/
lemma kineticEnergy_eq_of_magnetic (h : s.IsTrajectory (s.lorentzForce 0 B) x) (t t' : Time) :
    s.kineticEnergy (∂ₜᵥ x t) = s.kineticEnergy (∂ₜᵥ x t') := by
  refine Time.eq_of_deriv_eq_zero h.differentiable_kineticEnergy (fun t => ?_) t t'
  rw [h.deriv_kineticEnergy_lorentzForce]
  simp

/-- The speed is constant in a magnetic field, which may depend on time and space. -/
lemma speed_eq_of_magnetic (h : s.IsTrajectory (s.lorentzForce 0 B) x) (t t' : Time) :
    ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ := by
  have hE := h.kineticEnergy_eq_of_magnetic t t'
  rw [kineticEnergy_eq_norm, kineticEnergy_eq_norm, div_left_inj₀ two_ne_zero,
    mul_right_inj' s.mass_ne_zero] at hE
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hE

/-!

## E. The total energy in an electrostatic potential

-/

/-- The rate of change along a trajectory of a function of position. -/
lemma deriv_comp_position (h : s.IsTrajectory F x) {f : Space → ℝ} (hf : Differentiable ℝ f)
    (t : Time) : ∂ₜ (fun t => f (x t)) t = ⟪(∇ f) (x t), ∂ₜᵥ x t⟫_ℝ := by
  have hx := h.differentiable_position
  rw [Time.deriv_eq, fderiv_fun_comp t (hf _) (hx t), ContinuousLinearMap.comp_apply,
    ← Time.deriv_eq, Space.fderiv_eq_sum_deriv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivVec_space hx, deriv_space hx]
  rfl

/-- The energy `m |v|² / 2 + q φ(x)` is constant in a magnetic field, which may depend on time and
space, and an electric field `-∇ φ` whose potential does not depend on time. -/
lemma energy_eq_of_electrostatic {φ : Space → ℝ} (hφ : Differentiable ℝ φ)
    (h : s.IsTrajectory (s.lorentzForce (fun _ => -∇ φ) B) x) (t t' : Time) :
    s.kineticEnergy (∂ₜᵥ x t) + s.charge * φ (x t) =
      s.kineticEnergy (∂ₜᵥ x t') + s.charge * φ (x t') := by
  have hK := h.differentiable_kineticEnergy
  have hP : Differentiable ℝ fun t => φ (x t) := hφ.comp h.differentiable_position
  refine Time.eq_of_deriv_eq_zero (hK.add (hP.const_mul s.charge)) (fun t => ?_) t t'
  have hadd := Time.deriv_eq (fun t => s.kineticEnergy (∂ₜᵥ x t) + s.charge * φ (x t)) t
  rw [fderiv_fun_add (hK t) ((hP t).const_mul _), fderiv_const_mul (hP t),
    _root_.add_apply, _root_.smul_apply, ← Time.deriv_eq,
    ← Time.deriv_eq, h.deriv_kineticEnergy_lorentzForce, h.deriv_comp_position hφ,
    Pi.neg_apply, inner_neg_left, smul_eq_mul, mul_neg, neg_add_cancel] at hadd
  exact hadd

end IsTrajectory

end Species

end Plasma
