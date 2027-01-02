/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Lagrangian
public import Alpha.ClassicalMechanics.ChargedParticle.UniformMagneticField
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# The motion of the guiding center

The Lagrangian and the equations of motion of a guiding center.

## i. Overview

In a strong magnetic field a charged particle gyrates rapidly about a guiding center `X`. The motion
of the guiding center, averaged over the gyration, follows to leading order from the Lagrangian
`(q A + m u b) ⬝ dX/dt + (m / q) μ dθ/dt - (m u² / 2 + μ B + q φ)`. Here `b` is the direction of
the magnetic field, `B` is its strength, `u` is the parallel velocity, `μ` is the magnetic moment
and `θ` is the gyrophase. The variables `X`, `u`, `μ` and `θ` are independent.

The phase is cyclic, and the magnetic moment is therefore an exact constant of the reduced motion.
The variation of `μ` gives `dθ/dt = q B / m`, the gyrofrequency. The variation of `u` gives
`b ⬝ dX/dt = u`. With the modified fields `B* = ∇ ⨯ A + (m u / q) ∇ ⨯ b` and
`E* = E - (μ / q) ∇B - (m u / q) ∂b/∂t` the remaining equation is
`m (du/dt) b = q (E* + dX/dt ⨯ B*)`. At each point with `B*∥ = b ⬝ B* ≠ 0` it is solved by
`dX/dt = (u B* + E* ⨯ b) / B*∥` and `m du/dt = q E* ⬝ B* / B*∥`.

For potentials that do not depend on time the energy `m u² / 2 + μ B + q φ` is constant. These
statements are exact for the reduced Lagrangian. They do not state how well the reduced motion
approximates the motion of the particle.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.guidingCenterLagrangian` : The Lagrangian.
- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion` : The Euler–Lagrange equations.
- `ClassicalMechanics.ChargedParticle.isGuidingCenterMotion_iff` : The equations of motion before
  they are solved for the velocity.
- `ClassicalMechanics.guidingCenter_solve` : The solution for the velocity and the parallel
  acceleration.
- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.velocity_eq` : The velocity of the
  guiding center.
- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.magneticMoment_eq` : The magnetic moment
  is constant.
- `ClassicalMechanics.ChargedParticle.IsGuidingCenterMotion.energy_eq` : The energy is constant.
- `ClassicalMechanics.ChargedParticle.gyrophaseVelocity_iff` : The sign of the gyrophase.

## iii. Table of contents

- A. The Lagrangian
- B. The equations of motion
- C. The velocity of the guiding center
- D. Conservation laws
- E. The gyrophase in a uniform field

## iv. References

* R. G. Littlejohn, Variational principles of guiding centre motion. [ref: littlejohn_1983]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace ClassicalMechanics

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (φ : Time → Space → ℝ)
  (A b : Time → Space → EuclideanSpace ℝ (Fin 3))
  (B : Time → Space → ℝ)

/-!

## A. The Lagrangian

-/

/-- The canonical momentum `q A + m u b` of the guiding center. -/
noncomputable def guidingCenterMomentum (t : Time) (x : Space) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) := s.charge • A t x + (s.mass * u) • b t x

/-- The Hamiltonian `m u² / 2 + μ B + q φ` of the guiding center. -/
noncomputable def guidingCenterEnergy (t : Time) (x : Space) (u μ : ℝ) : ℝ :=
  s.mass * u ^ 2 / 2 + μ * B t x + s.charge * φ t x

/-- The Lagrangian of the guiding center as a function of the time, the position, the parallel
velocity, the magnetic moment, the velocity `w` of the guiding center and the rate of change `θ'` of
the gyrophase. -/
noncomputable def guidingCenterLagrangian (t : Time) (x : Space) (u μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (θ' : ℝ) : ℝ :=
  ⟪s.guidingCenterMomentum A b t x u, w⟫_ℝ + s.mass / s.charge * μ * θ' -
    s.guidingCenterEnergy φ B t x u μ

/-- The Euler–Lagrange equations for the position `X`, the parallel velocity `u`, the magnetic
moment `μ` and the gyrophase `θ`. The Lagrangian does not depend on the rates of change of `u` and
`μ`, and it does not depend on `θ`. -/
structure IsGuidingCenterMotion (X : Time → Space) (u μ θ : Time → ℝ) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ X
  /-- The parallel velocity is a differentiable function of time. -/
  differentiable_velocity : Differentiable ℝ u
  /-- The magnetic moment is a differentiable function of time. -/
  differentiable_moment : Differentiable ℝ μ
  /-- The variation of the position. -/
  position_eq : ∀ t i, ∂ₜ (fun t => s.guidingCenterMomentum A b t (X t) (u t) i) t =
    ∂[i] (fun y => s.guidingCenterLagrangian φ A b B t y (u t) (μ t) (∂ₜᵥ X t) (∂ₜ θ t)) (X t)
  /-- The variation of the parallel velocity. -/
  velocity_eq_zero : ∀ t, _root_.deriv (fun u' =>
    s.guidingCenterLagrangian φ A b B t (X t) u' (μ t) (∂ₜᵥ X t) (∂ₜ θ t)) (u t) = 0
  /-- The variation of the magnetic moment. -/
  moment_eq_zero : ∀ t, _root_.deriv (fun μ' =>
    s.guidingCenterLagrangian φ A b B t (X t) (u t) μ' (∂ₜᵥ X t) (∂ₜ θ t)) (μ t) = 0
  /-- The variation of the gyrophase. -/
  phase_eq_zero : ∀ t, ∂ₜ (fun t => s.mass / s.charge * μ t) t = 0

/-!

## B. The equations of motion

-/

/-- The modified magnetic field `B* = ∇ ⨯ A + (m u / q) ∇ ⨯ b`. -/
noncomputable def modifiedMagneticField (t : Time) (x : Space) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  magneticFieldOfPotential A t x + (s.mass * u / s.charge) • (∇ ⨯ (b t)) x

/-- The modified electric field `E* = E - (μ / q) ∇B - (m u / q) ∂b/∂t`. -/
noncomputable def modifiedElectricField (t : Time) (x : Space) (u μ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  electricFieldOfPotentials φ A t x - (μ / s.charge) • ∇ (B t) x -
    (s.mass * u / s.charge) • ∂ₜ (fun t => b t x) t

variable {s φ A b B} {X : Time → Space} {u μ θ : Time → ℝ}

/-- The variation of the parallel velocity. -/
lemma deriv_guidingCenterLagrangian_velocity (t : Time) (x : Space) (u μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (θ' : ℝ) :
    _root_.deriv (fun u' => s.guidingCenterLagrangian φ A b B t x u' μ w θ') u =
      s.mass * (⟪b t x, w⟫_ℝ - u) := by
  have h : (fun u' => s.guidingCenterLagrangian φ A b B t x u' μ w θ') = fun u' =>
      s.mass * ⟪b t x, w⟫_ℝ * u' - s.mass / 2 * u' ^ 2 + (s.charge * ⟪A t x, w⟫_ℝ +
        s.mass / s.charge * μ * θ' - μ * B t x - s.charge * φ t x) := by
    funext u'
    rw [guidingCenterLagrangian, guidingCenterMomentum, guidingCenterEnergy, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    ring
  rw [h]
  refine HasDerivAt.deriv ?_
  refine ((((hasDerivAt_id u).const_mul (s.mass * ⟪b t x, w⟫_ℝ)).fun_sub
    ((hasDerivAt_pow 2 u).const_mul (s.mass / 2))).add_const _).congr_deriv ?_
  push_cast
  ring

/-- The variation of the magnetic moment. -/
lemma deriv_guidingCenterLagrangian_moment (t : Time) (x : Space) (u μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (θ' : ℝ) :
    _root_.deriv (fun μ' => s.guidingCenterLagrangian φ A b B t x u μ' w θ') μ =
      s.mass / s.charge * θ' - B t x := by
  have h : (fun μ' => s.guidingCenterLagrangian φ A b B t x u μ' w θ') = fun μ' =>
      (s.mass / s.charge * θ' - B t x) * μ' + (⟪s.guidingCenterMomentum A b t x u, w⟫_ℝ -
        s.mass * u ^ 2 / 2 - s.charge * φ t x) := by
    funext μ'
    rw [guidingCenterLagrangian, guidingCenterEnergy]
    ring
  rw [h]
  refine HasDerivAt.deriv ?_
  simpa using ((hasDerivAt_id μ).const_mul (s.mass / s.charge * θ' - B t x)).add_const
    (⟪s.guidingCenterMomentum A b t x u, w⟫_ℝ - s.mass * u ^ 2 / 2 - s.charge * φ t x)

/-- The components of a differentiable vector field are differentiable. -/
private lemma differentiable_component {f : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hf : Differentiable ℝ ↿f) (i : Fin 3) : Differentiable ℝ ↿(fun t x => f t x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hf

/-- The derivative of the Lagrangian with respect to a coordinate of the position. -/
lemma deriv_guidingCenterLagrangian_position (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A)
    (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B) (t : Time) (x : Space) (u μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (θ' : ℝ) (i : Fin 3) :
    ∂[i] (fun y => s.guidingCenterLagrangian φ A b B t y u μ w θ') x =
      s.charge * ∑ j, w j * ∂[i] (fun x => A t x j) x +
        s.mass * u * ∑ j, w j * ∂[i] (fun x => b t x j) x -
          μ * ∂[i] (B t) x - s.charge * ∂[i] (φ t) x := by
  have hφx := (differentiable_fixedTime hφ t x).hasFDerivAt
  have hBx := (differentiable_fixedTime hB t x).hasFDerivAt
  have hAj (j : Fin 3) := (differentiable_fixedTime (differentiable_component hA j) t x).hasFDerivAt
  have hbj (j : Fin 3) := (differentiable_fixedTime (differentiable_component hb j) t x).hasFDerivAt
  have hL : (fun y => s.guidingCenterLagrangian φ A b B t y u μ w θ') = fun y =>
      s.charge * (A t y 0 * w 0 + A t y 1 * w 1 + A t y 2 * w 2) +
        s.mass * u * (b t y 0 * w 0 + b t y 1 * w 1 + b t y 2 * w 2) +
          (s.mass / s.charge * μ * θ' - s.mass * u ^ 2 / 2) - μ * B t y - s.charge * φ t y := by
    funext y
    rw [guidingCenterLagrangian, guidingCenterMomentum, guidingCenterEnergy, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_eq_three, inner_eq_three]
    ring
  have hA' := (((hAj 0).mul_const (w 0)).fun_add ((hAj 1).mul_const (w 1))).fun_add
    ((hAj 2).mul_const (w 2))
  have hb' := (((hbj 0).mul_const (w 0)).fun_add ((hbj 1).mul_const (w 1))).fun_add
    ((hbj 2).mul_const (w 2))
  have h := ((((hA'.const_mul s.charge).fun_add (hb'.const_mul (s.mass * u))).add_const
    (s.mass / s.charge * μ * θ' - s.mass * u ^ 2 / 2)).fun_sub (hBx.const_mul μ)).fun_sub
      (hφx.const_mul s.charge) |>.fderiv
  rw [hL, Space.deriv_eq]
  refine (congrArg (fun L => L (basis i)) h).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Space.deriv_eq]

/-- The rate of change of a component of the canonical momentum along a path. -/
private lemma deriv_guidingCenterMomentum (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b)
    (hX : Differentiable ℝ X) (hu : Differentiable ℝ u) (t : Time) (i : Fin 3) :
    ∂ₜ (fun t => s.guidingCenterMomentum A b t (X t) (u t) i) t =
      s.charge * (∂ₜ (fun t' => A t' (X t)) t i + ∑ j, ∂ₜᵥ X t j * ∂[j] (fun x => A t x i) (X t)) +
        s.mass * (∂ₜ u t * b t (X t) i + u t * (∂ₜ (fun t' => b t' (X t)) t i +
          ∑ j, ∂ₜᵥ X t j * ∂[j] (fun x => b t x i) (X t))) := by
  have hAi := differentiable_component hA i
  have hbi := differentiable_component hb i
  have hAX : DifferentiableAt ℝ (fun t => A t (X t) i) t :=
    (hAi.comp (differentiable_id.prodMk hX)) t
  have hbX : DifferentiableAt ℝ (fun t => b t (X t) i) t :=
    (hbi.comp (differentiable_id.prodMk hX)) t
  have hAt : Differentiable ℝ fun t' => A t' (X t) :=
    differentiable_fixedPosition hA _
  have hbt : Differentiable ℝ fun t' => b t' (X t) :=
    differentiable_fixedPosition hb _
  have h1 : (fun t => s.guidingCenterMomentum A b t (X t) (u t) i) =
      fun t => s.charge * A t (X t) i + s.mass * (u t * b t (X t) i) := by
    funext t
    simp only [guidingCenterMomentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h1, Time.deriv_eq, fderiv_fun_add (hAX.const_mul _) (((hu t).fun_mul hbX).const_mul _),
    fderiv_const_mul hAX, fderiv_const_mul ((hu t).fun_mul hbX), fderiv_fun_mul (hu t) hbX]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq]
  rw [TimeAndSpace.deriv_field_path hX hAi, TimeAndSpace.deriv_field_path hX hbi,
    Time.deriv_euclid hAt, Time.deriv_euclid hbt]
  ring

/-- The components of the force `q (E* + dX/dt ⨯ B*)` in terms of the potentials and the unit vector
along the magnetic field. -/
private lemma guidingCenterForce_apply (hq : s.charge ≠ 0) (t : Time) (i : Fin 3) :
    (s.charge • (s.modifiedElectricField φ A b B t (X t) (u t) (μ t) +
      ∂ₜᵥ X t ⨯ₑ₃ s.modifiedMagneticField A b t (X t) (u t))) i =
      s.charge * (-∂[i] (φ t) (X t) - ∂ₜ (fun t' => A t' (X t)) t i +
        (∑ j, ∂ₜᵥ X t j * ∂[i] (fun x => A t x j) (X t) -
          ∑ j, ∂ₜᵥ X t j * ∂[j] (fun x => A t x i) (X t))) - μ t * ∂[i] (B t) (X t) +
        s.mass * u t * (-∂ₜ (fun t' => b t' (X t)) t i +
          (∑ j, ∂ₜᵥ X t j * ∂[i] (fun x => b t x j) (X t) -
            ∑ j, ∂ₜᵥ X t j * ∂[j] (fun x => b t x i) (X t))) := by
  have hcross : ∂ₜᵥ X t ⨯ₑ₃ s.modifiedMagneticField A b t (X t) (u t) =
      ∂ₜᵥ X t ⨯ₑ₃ (∇ ⨯ (A t)) (X t) +
        (s.mass * u t / s.charge) • (∂ₜᵥ X t ⨯ₑ₃ (∇ ⨯ (b t)) (X t)) := by
    rw [modifiedMagneticField, magneticFieldOfPotential, cross_anticomm, cross_add_left,
      cross_smul_left, neg_add, ← cross_anticomm, ← smul_neg, ← cross_anticomm]
  rw [hcross]
  simp only [modifiedElectricField, electricFieldOfPotentials, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, cross_curl_apply, smul_eq_mul, grad_apply]
  field_simp
  ring

/-- The Euler–Lagrange equation for the position is the equation `m (du/dt) b = q (E* + dX/dt ⨯ B*)`
for the momentum. -/
private lemma momentum_equation_iff (hq : s.charge ≠ 0) (hφ : Differentiable ℝ ↿φ)
    (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B)
    (hX : Differentiable ℝ X) (hu : Differentiable ℝ u) (t : Time) :
    (∀ i, ∂ₜ (fun t => s.guidingCenterMomentum A b t (X t) (u t) i) t =
      ∂[i] (fun y => s.guidingCenterLagrangian φ A b B t y (u t) (μ t) (∂ₜᵥ X t) (∂ₜ θ t)) (X t)) ↔
      (s.mass * ∂ₜ u t) • b t (X t) = s.charge •
        (s.modifiedElectricField φ A b B t (X t) (u t) (μ t) +
          ∂ₜᵥ X t ⨯ₑ₃ s.modifiedMagneticField A b t (X t) (u t)) := by
  constructor
  · intro h
    ext i
    have hi := h i
    rw [deriv_guidingCenterMomentum hA hb hX hu,
      deriv_guidingCenterLagrangian_position hφ hA hb hB] at hi
    rw [guidingCenterForce_apply hq, PiLp.smul_apply, smul_eq_mul]
    linear_combination hi
  · intro h i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
    simp only [guidingCenterForce_apply hq, PiLp.smul_apply, smul_eq_mul] at hi
    rw [deriv_guidingCenterMomentum hA hb hX hu,
      deriv_guidingCenterLagrangian_position hφ hA hb hB]
    linear_combination hi

/-- The Euler–Lagrange equations are equivalent to the equations
`m (du/dt) b = q (E* + dX/dt ⨯ B*)`, `b ⬝ dX/dt = u`, `dθ/dt = q B / m` and `dμ/dt = 0`. -/
lemma isGuidingCenterMotion_iff (hq : s.charge ≠ 0) (hφ : Differentiable ℝ ↿φ)
    (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b) (hB : Differentiable ℝ ↿B)
    (hX : Differentiable ℝ X) (hu : Differentiable ℝ u) (hμ : Differentiable ℝ μ) :
    s.IsGuidingCenterMotion φ A b B X u μ θ ↔
      (∀ t, (s.mass * ∂ₜ u t) • b t (X t) = s.charge •
        (s.modifiedElectricField φ A b B t (X t) (u t) (μ t) +
          ∂ₜᵥ X t ⨯ₑ₃ s.modifiedMagneticField A b t (X t) (u t))) ∧
      (∀ t, ⟪b t (X t), ∂ₜᵥ X t⟫_ℝ = u t) ∧ (∀ t, ∂ₜ θ t = s.charge * B t (X t) / s.mass) ∧
        ∀ t, ∂ₜ μ t = 0 := by
  have hm := s.mass_ne_zero
  have hpos (t : Time) := momentum_equation_iff (s := s) (μ := μ) (θ := θ) hq hφ hA hb hB hX hu t
  have hvel (t : Time) : s.mass * (⟪b t (X t), ∂ₜᵥ X t⟫_ℝ - u t) = 0 ↔
      ⟪b t (X t), ∂ₜᵥ X t⟫_ℝ = u t := by
    rw [mul_eq_zero, or_iff_right hm, sub_eq_zero]
  have hmom (t : Time) : s.mass / s.charge * ∂ₜ θ t - B t (X t) = 0 ↔
      ∂ₜ θ t = s.charge * B t (X t) / s.mass := by
    rw [sub_eq_zero, eq_div_iff hm, div_mul_eq_mul_div, div_eq_iff hq]
    constructor <;> intro h <;> linarith
  have hphase (t : Time) : ∂ₜ (fun t => s.mass / s.charge * μ t) t = 0 ↔ ∂ₜ μ t = 0 := by
    rw [Time.deriv_eq, fderiv_const_mul (hμ t), _root_.smul_apply, ← Time.deriv_eq, smul_eq_zero,
      or_iff_right (div_ne_zero hm hq)]
  constructor
  · intro h
    refine ⟨fun t => (hpos t).mp (h.position_eq t), fun t => (hvel t).mp ?_,
      fun t => (hmom t).mp ?_, fun t => (hphase t).mp (h.phase_eq_zero t)⟩
    · rw [← deriv_guidingCenterLagrangian_velocity]
      exact h.velocity_eq_zero t
    · rw [← deriv_guidingCenterLagrangian_moment]
      exact h.moment_eq_zero t
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hX, hu, hμ, fun t => (hpos t).mpr (h1 t), fun t => ?_, fun t => ?_,
      fun t => (hphase t).mpr (h4 t)⟩
    · rw [deriv_guidingCenterLagrangian_velocity]
      exact (hvel t).mpr (h2 t)
    · rw [deriv_guidingCenterLagrangian_moment]
      exact (hmom t).mpr (h3 t)

end ChargedParticle

/-!

## C. The velocity of the guiding center

-/

/-- The solution of the equations `m u' b = q (E + w ⨯ B)` and `b ⬝ w = u` for the velocity `w` and
the parallel acceleration `u'`. The vector `b` has unit length, and `b ⬝ B` is not zero. -/
lemma guidingCenter_solve {m q u u' : ℝ} (hq : q ≠ 0) {b E B w : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖b‖ = 1) (hB : ⟪b, B⟫_ℝ ≠ 0) :
    ((m * u') • b = q • (E + w ⨯ₑ₃ B) ∧ ⟪b, w⟫_ℝ = u) ↔
      w = (⟪b, B⟫_ℝ)⁻¹ • (u • B + E ⨯ₑ₃ b) ∧ m * u' = q * ⟪E, B⟫_ℝ / ⟪b, B⟫_ℝ := by
  have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  constructor
  · rintro ⟨h, hu⟩
    constructor
    · -- The cross product with `b` removes the acceleration.
      have h2 := congrArg (fun v => v ⨯ₑ₃ b) h
      rw [cross_smul_left, cross_smul_left, cross_self_eq_zero, smul_zero] at h2
      have h3 := (smul_eq_zero.mp h2.symm).resolve_left hq
      rw [cross_add_left, cross_cross_eq, real_inner_comm b w, hu, real_inner_comm b B] at h3
      rw [eq_inv_smul_iff₀ hB, ← sub_eq_zero, ← neg_eq_zero, ← h3]
      module
    · have h2 := congrArg (fun v => ⟪v, B⟫_ℝ) h
      simp only [real_inner_smul_left, inner_add_left, inner_cross_right_self, add_zero] at h2
      rw [eq_div_iff hB, h2]
  · rintro ⟨rfl, h⟩
    constructor
    · rw [h, cross_smul_left, cross_add_left, cross_smul_left, cross_self_eq_zero, smul_zero,
        zero_add, cross_cross_eq]
      match_scalars <;> field_simp
      ring
    · have h2 : ⟪b, E ⨯ₑ₃ b⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right_self]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, h2, add_zero]
      field_simp

namespace ChargedParticle

variable {s : ChargedParticle} {φ : Time → Space → ℝ}
  {A b : Time → Space → EuclideanSpace ℝ (Fin 3)}
  {B : Time → Space → ℝ} {X : Time → Space} {u μ θ : Time → ℝ}

namespace IsGuidingCenterMotion

/-- The velocity of the guiding center and the parallel acceleration at each time with
`b ⬝ B* ≠ 0`. -/
lemma velocity_eq (h : s.IsGuidingCenterMotion φ A b B X u μ θ) (hq : s.charge ≠ 0)
    (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b)
    (hB : Differentiable ℝ ↿B) {t : Time} (hunit : ‖b t (X t)‖ = 1)
    (hpar : ⟪b t (X t), s.modifiedMagneticField A b t (X t) (u t)⟫_ℝ ≠ 0) :
    ∂ₜᵥ X t = (⟪b t (X t), s.modifiedMagneticField A b t (X t) (u t)⟫_ℝ)⁻¹ •
        (u t • s.modifiedMagneticField A b t (X t) (u t) +
          s.modifiedElectricField φ A b B t (X t) (u t) (μ t) ⨯ₑ₃ b t (X t)) ∧
      s.mass * ∂ₜ u t = s.charge * ⟪s.modifiedElectricField φ A b B t (X t) (u t) (μ t),
        s.modifiedMagneticField A b t (X t) (u t)⟫_ℝ /
          ⟪b t (X t), s.modifiedMagneticField A b t (X t) (u t)⟫_ℝ := by
  obtain ⟨h1, h2, -, -⟩ := (isGuidingCenterMotion_iff hq hφ hA hb hB h.differentiable_position
    h.differentiable_velocity h.differentiable_moment).mp h
  exact (guidingCenter_solve hq hunit hpar).mp ⟨h1 t, h2 t⟩

/-!

## D. Conservation laws

-/

/-- The magnetic moment is constant. -/
lemma magneticMoment_eq (h : s.IsGuidingCenterMotion φ A b B X u μ θ) (hq : s.charge ≠ 0)
    (t t' : Time) : μ t = μ t' := by
  have h1 := Time.eq_of_deriv_eq_zero (h.differentiable_moment.const_mul (s.mass / s.charge))
    h.phase_eq_zero t t'
  exact mul_left_cancel₀ (div_ne_zero s.mass_ne_zero hq) h1

/-- The energy of the guiding center is constant if the potentials and the direction and strength of
the magnetic field do not depend on time. -/
lemma energy_eq {φ : Space → ℝ} {A b : Space → EuclideanSpace ℝ (Fin 3)} {B : Space → ℝ}
    (h : s.IsGuidingCenterMotion (fun _ => φ) (fun _ => A) (fun _ => b) (fun _ => B) X u μ θ)
    (hq : s.charge ≠ 0) (hφ : Differentiable ℝ φ) (hA : Differentiable ℝ A)
    (hb : Differentiable ℝ b) (hB : Differentiable ℝ B) (t t' : Time) :
    s.guidingCenterEnergy (fun _ => φ) (fun _ => B) t (X t) (u t) (μ t) =
      s.guidingCenterEnergy (fun _ => φ) (fun _ => B) t' (X t') (u t') (μ t') := by
  have hX := h.differentiable_position
  have hu := h.differentiable_velocity
  have hμ := h.differentiable_moment
  have hφ' : Differentiable ℝ ↿(fun (_ : Time) => φ) := hφ.comp differentiable_snd
  have hB' : Differentiable ℝ ↿(fun (_ : Time) => B) := hB.comp differentiable_snd
  have hA' : Differentiable ℝ ↿(fun (_ : Time) => A) := hA.comp differentiable_snd
  have hb' : Differentiable ℝ ↿(fun (_ : Time) => b) := hb.comp differentiable_snd
  obtain ⟨h1, h2, -, h4⟩ := (isGuidingCenterMotion_iff hq hφ' hA' hb' hB' hX hu hμ).mp h
  have hφX : Differentiable ℝ fun t => φ (X t) := hφ.comp hX
  have hBX : Differentiable ℝ fun t => B (X t) := hB.comp hX
  simp only [guidingCenterEnergy]
  refine Time.eq_of_deriv_eq_zero (f := fun t => s.mass * u t ^ 2 / 2 + μ t * B (X t) +
    s.charge * φ (X t)) (by fun_prop) (fun t => ?_) t t'
  have hconst (c : ℝ) (t : Time) : ∂ₜ (fun _ => c) t = 0 := by simp [Time.deriv_eq]
  have hcφ := TimeAndSpace.deriv_field_path hX hφ' t
  have hcB := TimeAndSpace.deriv_field_path hX hB' t
  simp only [hconst, zero_add] at hcφ hcB
  have hpow := congrArg (fun w => ⟪w, ∂ₜᵥ X t⟫_ℝ) (h1 t)
  have hcA (c : EuclideanSpace ℝ (Fin 3)) : ∂ₜ (fun _ => c) t = 0 := by simp [Time.deriv_eq]
  simp only [real_inner_smul_left, inner_add_left, inner_cross_left_self, add_zero, h2 t,
    modifiedElectricField, electricFieldOfPotentials, hcA, smul_zero, sub_zero, inner_sub_left,
    inner_neg_left, grad_inner_eq] at hpow
  have hd := ((((hu t).hasFDerivAt.pow 2).const_mul (s.mass / 2)).fun_add
    ((hμ t).hasFDerivAt.mul (hBX t).hasFDerivAt)).fun_add ((hφX t).hasFDerivAt.const_mul s.charge)
  have hf : (fun t => s.mass * u t ^ 2 / 2 + μ t * B (X t) + s.charge * φ (X t)) = fun t =>
      s.mass / 2 * u t ^ 2 + μ t * B (X t) + s.charge * φ (X t) := by
    funext t
    ring
  rw [hf, Time.deriv_eq]
  refine (congrArg (fun L => L 1) hd.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Time.deriv_eq, h4 t, hcφ, hcB,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp at hpow
  linear_combination hpow

end IsGuidingCenterMotion

/-!

## E. The gyrophase in a uniform field

-/

/-- The perpendicular velocity `-v (sin θ e₁ + cos θ e₂)` of a particle with gyrophase `θ`. -/
noncomputable def gyrophaseVelocity (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (v θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := -(v * Real.sin θ) • e₁ - (v * Real.cos θ) • e₂

/-- In a uniform magnetic field with the right-handed frame `e₁`, `e₂`, `b` the velocity with
gyrophase `θ` satisfies the equation of motion `dv/dt = Ω v ⨯ b` if and only if the gyrophase
increases at the rate `Ω`. -/
lemma gyrophaseVelocity_iff {e₁ e₂ b : EuclideanSpace ℝ (Fin 3)} (h₁ : ‖e₁‖ = 1)
    (h₂ : e₂ ⨯ₑ₃ b = e₁) (h₃ : b ⨯ₑ₃ e₁ = e₂) {v Ω θ' : ℝ} (hv : v ≠ 0) {θ : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun t => gyrophaseVelocity e₁ e₂ v (θ t))
      (Ω • (gyrophaseVelocity e₁ e₂ v (θ t) ⨯ₑ₃ b)) t ↔ θ' = Ω := by
  have h4 : e₁ ⨯ₑ₃ b = -e₂ := by rw [cross_anticomm, h₃]
  have h5 : gyrophaseVelocity e₁ e₂ v (θ t) ⨯ₑ₃ b =
      (v * Real.sin (θ t)) • e₂ - (v * Real.cos (θ t)) • e₁ := by
    rw [gyrophaseVelocity, cross_sub_left, cross_smul_left, cross_smul_left, h₂, h4]
    module
  have h6 : HasDerivAt (fun t => gyrophaseVelocity e₁ e₂ v (θ t))
      (θ' • ((v * Real.sin (θ t)) • e₂ - (v * Real.cos (θ t)) • e₁)) t := by
    refine (((hθ.sin.const_mul v).fun_neg.smul_const e₁).fun_sub
      ((hθ.cos.const_mul v).smul_const e₂)).congr_deriv ?_
    module
  rw [h5]
  constructor
  · intro h
    have h7 := h6.unique h
    have h8 : (v * Real.sin (θ t)) • e₂ - (v * Real.cos (θ t)) • e₁ ≠ 0 := by
      intro h9
      have h10 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [← h₃, inner_cross_right_self]
      have h11 := congrArg (fun w => ⟪w, e₁⟫_ℝ) h9
      simp only [inner_sub_left, real_inner_smul_left, h10, real_inner_self_eq_norm_sq, h₁,
        inner_zero_left] at h11
      have hcos : Real.cos (θ t) = 0 := by
        have h12 : v * Real.cos (θ t) = 0 := by linarith
        exact (mul_eq_zero.mp h12).resolve_left hv
      have hsin : Real.sin (θ t) ≠ 0 := by
        intro h12
        have h13 := Real.sin_sq_add_cos_sq (θ t)
        rw [h12, hcos] at h13
        norm_num at h13
      rw [hcos, mul_zero, zero_smul, sub_zero, smul_eq_zero] at h9
      have h14 := h9.resolve_left (mul_ne_zero hv hsin)
      rw [← h₂, h14] at h₁
      have h15 : (0 : EuclideanSpace ℝ (Fin 3)) ⨯ₑ₃ b = 0 := by simp
      rw [h15, norm_zero] at h₁
      exact zero_ne_one h₁
    exact smul_left_injective ℝ h8 h7
  · rintro rfl
    exact h6

end ChargedParticle

end ClassicalMechanics
