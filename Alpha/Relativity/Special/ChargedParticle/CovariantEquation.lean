/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Relativity.Special.ChargedParticle.EquationOfMotion
public import PhyslibAlpha.Relativity.Special.ChargedParticle.FourVelocity
public import PhyslibAlpha.Relativity.Special.Worldline.Basic
public import Physlib.Electromagnetism.Kinematics.MagneticField
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The covariant equation of motion of a charged particle

The equation `m dU^μ/dτ = q F^{μν} U_ν` on a worldline, and its equivalence with the equation of
motion in a fixed frame.

## i. Overview

A charged particle of rest mass `m` and charge `q` moves in the electromagnetic field of the
potential `A`, with the field-strength tensor `F^{μν}` of Physlib. Its worldline `X(τ)` in spacetime
is a `SpaceTime.Worldline`, parametrized by the proper time `τ`, and its four-velocity
`U = dX/dτ = c u` is `c` times the dimensionless four-velocity `u` of the worldline. The covariant
equation of motion is `m dU^μ/dτ = q F^{μν} U_ν`, with the index lowered by the Minkowski metric
`η = diag(1, -1, -1, -1)` of Physlib. Physlib's conventions give `F^{0i} = -E_i / c` and
`F^{ij} = -ε_{ijk} B_k`, so the contraction `F^{μν} η_{νν} w^ν` of a four-vector `w` is
`((1 / c) E · w_s, (1 / c) w₀ E + w_s × B)`, where `w₀` and `w_s` are the time component and the
spatial part of `w`. The equation is in SI units.

In a fixed inertial frame the particle has the position `x(t)` and the momentum `p(t)` with
`dp/dt = q (E + v × B)`, where `v = p / (γ m)` and `γ` is the Lorentz factor. Its proper time `τ`
runs with `dt/dτ = γ`. The worldline `X(τ) = (c t(τ), x(t(τ)))` with the four-velocity
`u = (γ, p / (m c))` then satisfies the covariant equation. The function `t(τ)` is given here, and
its existence is not proved. Conversely, every solution of the
covariant equation defines a solution in the frame.

## ii. Key results

- `Electromagnetism.ElectromagneticPotential.fieldStrengthMulVec` : The contraction
  `F^{μν} η_{νν} w^ν`.
- `Electromagnetism.ElectromagneticPotential.fieldStrengthMulVec_inl` and
  `Electromagnetism.ElectromagneticPotential.fieldStrengthMulVec_inr` : The components of the
  contraction in terms of the electric and magnetic fields.
- `ClassicalMechanics.ChargedParticle.IsCovariantTrajectory` : A worldline that satisfies the
  covariant equation of motion.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.worldline` : The worldline of a
  solution in a fixed frame, followed with its proper time.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.isCovariantTrajectory` : A solution
  in a fixed frame, followed with its proper time, solves the covariant equation.
- `ClassicalMechanics.ChargedParticle.IsCovariantTrajectory.exists_isRelativisticTrajectory` : A
  solution of the covariant equation defines a solution in a fixed frame.

## iii. Table of contents

- A. The contraction of the field strength with a four-vector
- B. The covariant equation of motion
- C. From the fixed frame to the worldline
- D. From the worldline to the fixed frame

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.9, equation
  (11.144) on page 557, the covariant Lorentz force equation in Gaussian units with the same
  metric and the same sign of `F^{μν}`. [ref: jackson_1999]
-/

@[expose] public section

/-!

## A. The contraction of the field strength with a four-vector

-/

namespace Electromagnetism

namespace ElectromagneticPotential

open Module realLorentzTensor TensorSpecies Tensor SpaceTime minkowskiMatrix
open InnerProductSpace Matrix Space Lorentz.Vector

/-- The contraction `F^{μν} η_{νν} w^ν` of the field-strength tensor `F` of the potential `A` at
the event `x` with a four-vector `w`. The index of `w` is lowered with the Minkowski metric. -/
noncomputable def fieldStrengthMulVec (A : ElectromagneticPotential 3) (x : SpaceTime 3)
    (w : Lorentz.Vector 3) : Lorentz.Vector 3 := ⟨fun μ =>
  ∑ ν, toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ * minkowskiMatrix ν ν * w ν⟩

variable {A : ElectromagneticPotential 3} {c : SpeedOfLight}

/-- The time component of the contraction `F^{μν} η_{νν} w^ν` is `(1 / c) E · w_s`, where `E` is
the electric field at the event and `w_s` the spatial part of `w`. -/
lemma fieldStrengthMulVec_inl (hA : Differentiable ℝ A) (x : SpaceTime 3) (w : Lorentz.Vector 3) :
    A.fieldStrengthMulVec x w (Sum.inl 0) =
      (1 / c) * ⟪A.electricField c (x.time c) x.space, w.spatialPart⟫_ℝ := by
  simp only [fieldStrengthMulVec, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, toFieldStrength_eval_diag_eq_zero, zero_mul, zero_add, inr_i_inr_i]
  simp only [toFieldStrength_eval_inl_inr_eq_electricField (c := c) A x _ hA]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- The spatial components of the contraction `F^{μν} η_{νν} w^ν` are
`(1 / c) w₀ E + w_s × B`, where `E` and `B` are the electric and magnetic fields at the event and
`w₀` and `w_s` are the time component and the spatial part of `w`. -/
lemma fieldStrengthMulVec_inr (hA : Differentiable ℝ A) (x : SpaceTime 3) (w : Lorentz.Vector 3)
    (i : Fin 3) :
    A.fieldStrengthMulVec x w (Sum.inr i) =
      (1 / c) * w (Sum.inl 0) * A.electricField c (x.time c) x.space i +
        (w.spatialPart ⨯ₑ₃ A.magneticField c (x.time c) x.space) i := by
  set F : Fin 3 → Fin 3 → ℝ :=
    fun j k => toScalar {A.toFieldStrength x | [Sum.inr j] [Sum.inr k]}ᵀ with hF
  have hB (j : Fin 3) : A.magneticField c (x.time c) x.space j = - F (j + 1) (j + 2) := by
    rw [magneticField_coord_eq_toFieldStrength_eval A _ _ hA, toTimeAndSpace_symm_apply_time_space]
  have hanti (j k : Fin 3) : F j k = - F k j := toFieldStrength_eval_antisymm A x _ _
  have hdiag (j : Fin 3) : F j j = 0 := toFieldStrength_eval_diag_eq_zero A x _
  have hB0 : A.magneticField c (x.time c) x.space 0 = - F 1 2 := hB 0
  have hB1 : A.magneticField c (x.time c) x.space 1 = F 0 2 := by
    rw [hB 1, hanti, neg_neg]
    rfl
  have hB2 : A.magneticField c (x.time c) x.space 2 = - F 0 1 := hB 2
  simp only [fieldStrengthMulVec, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, inl_0_inl_0, inr_i_inr_i, Fin.sum_univ_three]
  simp only [toFieldStrength_eval_inr_inl_eq_electricField (c := c) A x _ hA]
  change _ + (F i 0 * -1 * w (Sum.inr 0) + F i 1 * -1 * w (Sum.inr 1) + F i 2 * -1 * w (Sum.inr 2))
    = _
  fin_cases i
  · simp only [Fin.zero_eta, cross_apply_zero, hB1, hB2, hdiag]
    ring
  · simp only [Fin.mk_one, cross_apply_one, hB0, hB2, hdiag, hanti 1 0]
    ring
  · simp only [Fin.reduceFinMk, cross_apply_two, hB0, hB1, hdiag, hanti 2 0, hanti 2 1]
    ring

end ElectromagneticPotential

end Electromagnetism

/-!

## B. The covariant equation of motion

-/

namespace ClassicalMechanics

namespace ChargedParticle

open Filter Topology Electromagnetism Time Space InnerProductSpace Matrix SpaceTime Lorentz.Vector

variable (s : ChargedParticle) (c : SpeedOfLight)

/-- The worldline `X`, parametrized by the proper time `τ`, satisfies the covariant equation of
motion `m dU^μ/dτ = q F^{μν} U_ν` of the particle `s` in the field of the potential `A`. Here
`U = c u` is the four-velocity, with `u` the dimensionless four-velocity of the worldline. -/
structure IsCovariantTrajectory (A : ElectromagneticPotential 3) (X : Worldline 3 c) : Prop where
  /-- The covariant equation of motion `m dU^μ/dτ = q F^{μν} U_ν`. -/
  equation_of_motion : ∀ τ, HasDerivAt (fun τ => s.mass • (c : ℝ) • (X.fourVelocity τ).1)
    (s.charge • A.fieldStrengthMulVec (X τ) ((c : ℝ) • (X.fourVelocity τ).1)) τ

/-!

## C. From the fixed frame to the worldline

-/

/-- The time component of `ofTemporalComponent a` is `a`. -/
private lemma ofTemporalComponent_inl (a : ℝ) :
    (ofTemporalComponent a : Lorentz.Vector 3) (Sum.inl 0) = a := by
  simp [ofTemporalComponent, Lorentz.Vector.basis_apply]

/-- The spatial components of `ofTemporalComponent a` vanish. -/
private lemma ofTemporalComponent_inr (a : ℝ) (i : Fin 3) :
    (ofTemporalComponent a : Lorentz.Vector 3) (Sum.inr i) = 0 := by
  simp [ofTemporalComponent, Lorentz.Vector.basis_apply]

/-- The time component of `ofSpatialComponent w` vanishes. -/
private lemma ofSpatialComponent_inl (w : EuclideanSpace ℝ (Fin 3)) :
    (ofSpatialComponent w : Lorentz.Vector 3) (Sum.inl 0) = 0 := by
  simp [ofSpatialComponent, Lorentz.Vector.basis_apply, apply_sum, apply_smul]

/-- The spatial components of `ofSpatialComponent w` are those of `w`. -/
private lemma ofSpatialComponent_inr (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (ofSpatialComponent w : Lorentz.Vector 3) (Sum.inr i) = w i := by
  simp [ofSpatialComponent, Lorentz.Vector.basis_apply, apply_sum, apply_smul]

variable {s c} {A : ElectromagneticPotential 3} {x : Time → Space}
  {p : Time → EuclideanSpace ℝ (Fin 3)} {t : ℝ → ℝ}

/-- Along a solution in a fixed frame, the event `(c t(τ), x(t(τ)))` moves with the four-velocity
`c u`, where `u = (γ, p / (m c))` and the clock `t` runs with `dt/dτ = γ`. -/
lemma IsRelativisticTrajectory.hasDerivAt_event
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) (τ : ℝ) :
    HasDerivAt (fun τ => (toTimeAndSpace c).symm (⟨t τ⟩, x ⟨t τ⟩))
      ((c : ℝ) • (s.fourVelocity c (p ⟨t τ⟩)).1) τ := by
  set T : Time := ⟨t τ⟩
  have hy : HasDerivAt (fun τ => (x ⟨t τ⟩ -ᵥ (0 : Space) : EuclideanSpace ℝ (Fin 3)))
      (s.lorentzFactor c (p T) • ∂ₜᵥ x T) τ := by
    have hd : Differentiable ℝ (fun s => (x s -ᵥ (0 : Space) : EuclideanSpace ℝ (Fin 3))) := by
      have := h.differentiable_position
      fun_prop
    have h1 := hasDerivAt_comp_toRealCLE_symm _ (t τ) (hd (toRealCLE.symm (t τ)))
    rw [show ∂ₜ (fun s => (x s -ᵥ (0 : Space) : EuclideanSpace ℝ (Fin 3))) (toRealCLE.symm (t τ))
      = ∂ₜᵥ x T from (derivVec_eq_fderiv_vsub x 0 T).symm] at h1
    exact h1.scomp τ (ht τ)
  have hX : (fun τ => (toTimeAndSpace c).symm ((⟨t τ⟩ : Time), x ⟨t τ⟩)) =
      fun τ => ofTemporalComponent ((c : ℝ) * t τ) +
        ofSpatialComponent (x ⟨t τ⟩ -ᵥ (0 : Space) : EuclideanSpace ℝ (Fin 3)) := by
    funext τ
    ext μ
    rcases μ with i | i
    · fin_cases i
      simp [apply_add, ofTemporalComponent_inl, ofSpatialComponent_inl,
        toTimeAndSpace_symm_apply_inl]
    · simp [apply_add, ofTemporalComponent_inr, ofSpatialComponent_inr,
        toTimeAndSpace_symm_apply_inr, Space.vsub_apply]
  rw [hX]
  refine ((ofTemporalComponent.hasFDerivAt.comp_hasDerivAt τ ((ht τ).const_mul (c : ℝ))).add
    (ofSpatialComponent.hasFDerivAt.comp_hasDerivAt τ hy)).congr_deriv ?_
  ext μ
  rcases μ with i | i
  · fin_cases i
    simp [apply_add, apply_smul, ofTemporalComponent_inl, ofSpatialComponent_inl]
    rfl
  · simp [apply_add, apply_smul, ofTemporalComponent_inr, ofSpatialComponent_inr,
      h.velocity_eq]
    rw [← Lorentz.Vector.spatialPart_apply_eq_toCoord (s.fourVelocity c (p T)).1 i,
      spatialPart_fourVelocity, relativisticVelocity]
    have hm := s.mass_ne_zero
    have hc := c.pos.ne'
    have hg := s.lorentzFactor_ne_zero c (p T)
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp

/-- Along a solution in a fixed frame, followed with the clock `t` that runs with `dt/dτ = γ`, the
four-momentum `m c u` changes at the rate `q F^{μν} c u_ν`. -/
private lemma hasDerivAt_fourMomentum_of_isRelativisticTrajectory (hA : Differentiable ℝ A)
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) (τ : ℝ) :
    HasDerivAt (fun τ => s.mass • (c : ℝ) • (s.fourVelocity c (p ⟨t τ⟩)).1)
      (s.charge • A.fieldStrengthMulVec ((toTimeAndSpace c).symm (⟨t τ⟩, x ⟨t τ⟩))
        ((c : ℝ) • (s.fourVelocity c (p ⟨t τ⟩)).1)) τ := by
  set T : Time := ⟨t τ⟩
  have hP : HasDerivAt (fun τ => p ⟨t τ⟩) (s.lorentzFactor c (p T) • ∂ₜ p T) τ :=
    (hasDerivAt_comp_toRealCLE_symm p (t τ) (h.differentiable_momentum _)).scomp τ (ht τ)
  refine (((s.hasDerivAt_fourVelocity c hP).const_smul (c : ℝ)).const_smul s.mass).congr_deriv ?_
  set γ := s.lorentzFactor c (p T)
  set v := s.relativisticVelocity c (p T)
  set E := A.electricField c T (x T)
  set B := A.magneticField c T (x T)
  have hm := s.mass_ne_zero
  have hc := c.pos.ne'
  have hg : γ ≠ 0 := s.lorentzFactor_ne_zero c (p T)
  have hF : ∂ₜ p T = s.lorentzForce (A.electricField c) (A.magneticField c) T (x T) v := by
    rw [h.newton_second_law, h.velocity_eq]
  have hpv : p T = (γ * s.mass) • v :=
    (s.lorentzFactor_mul_mass_smul_relativisticVelocity c _).symm
  have hsp : ((c : ℝ) • (s.fourVelocity c (p T)).1).spatialPart = γ • v := by
    ext i
    rw [Lorentz.Vector.spatialPart_apply_eq_toCoord, apply_smul,
      ← Lorentz.Vector.spatialPart_apply_eq_toCoord (s.fourVelocity c (p T)).1 i,
      spatialPart_fourVelocity, hpv]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  ext μ
  rcases μ with i | i
  · fin_cases i
    simp only [Fin.zero_eta, apply_smul, apply_add, ofTemporalComponent_inl,
      ofSpatialComponent_inl]
    rw [ElectromagneticPotential.fieldStrengthMulVec_inl (c := c) hA, time_toTimeAndSpace_symm,
      space_toTimeAndSpace_symm, hsp, hF]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_lorentzForce_velocity,
      add_zero]
    field_simp
  · simp only [apply_smul, apply_add, ofTemporalComponent_inr, ofSpatialComponent_inr]
    rw [ElectromagneticPotential.fieldStrengthMulVec_inr (c := c) hA, time_toTimeAndSpace_symm,
      space_toTimeAndSpace_symm, hsp, hF]
    simp only [lorentzForce, cross_smul_left, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      zero_add, apply_smul]
    rw [show (s.fourVelocity c (p T)).1 (Sum.inl 0) = γ from s.timeComponent_fourVelocity c _]
    field_simp

/-- The worldline `τ ↦ (c t(τ), x(t(τ)))` of a solution `x(t)`, `p(t)` in a fixed frame, followed
with a clock `t(τ)` that runs with `dt/dτ = γ`. Its parameter `τ` is the proper time of the
particle, and its four-velocity is `u = (γ, p / (m c))`. -/
noncomputable def IsRelativisticTrajectory.worldline
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) : Worldline 3 c :=
  Worldline.ofHasDerivAt (fun τ => (toTimeAndSpace c).symm (⟨t τ⟩, x ⟨t τ⟩))
    (fun τ => s.fourVelocity c (p ⟨t τ⟩)) (h.hasDerivAt_event ht)

/-- The event of the worldline at the proper time `τ` is `(c t(τ), x(t(τ)))`. -/
@[simp]
lemma worldline_apply
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) (τ : ℝ) :
    h.worldline ht τ = (toTimeAndSpace c).symm (⟨t τ⟩, x ⟨t τ⟩) := rfl

/-- The four-velocity of the worldline at the proper time `τ` is `(γ, p / (m c))` at the time
`t(τ)`. -/
@[simp]
lemma fourVelocity_worldline
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) (τ : ℝ) :
    (h.worldline ht).fourVelocity τ = s.fourVelocity c (p ⟨t τ⟩) :=
  Worldline.fourVelocity_ofHasDerivAt _ _ _ τ

/-- **The equation of motion in a fixed frame implies the covariant equation of motion.**
Let `x(t)`, `p(t)` solve the relativistic equation of motion `dp/dt = q (E + v × B)` in the
fields of the potential `A`, and let the clock `t(τ)` run with `dt/dτ = γ`, so that `τ` is the
proper time of the particle. Then the worldline `X(τ) = (c t(τ), x(t(τ)))`, whose
four-velocity is `u = (γ, p / (m c))`, satisfies `m dU^μ/dτ = q F^{μν} U_ν` with `U = c u`. -/
lemma IsRelativisticTrajectory.isCovariantTrajectory (hA : Differentiable ℝ A)
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p)
    (ht : ∀ τ, HasDerivAt t (s.lorentzFactor c (p ⟨t τ⟩)) τ) :
    s.IsCovariantTrajectory c A (h.worldline ht) where
  equation_of_motion τ := by
    simp only [fourVelocity_worldline, worldline_apply]
    exact hasDerivAt_fourMomentum_of_isRelativisticTrajectory hA h ht τ

/-!

## D. From the worldline to the fixed frame

-/

/-- A function on the real line with derivative at least one everywhere is strictly increasing
and onto. Applied to the clock `t(τ)`, whose derivative is the Lorentz factor. -/
private lemma strictMono_surjective_of_one_le_deriv {t d : ℝ → ℝ}
    (ht : ∀ τ, HasDerivAt t (d τ) τ) (hd : ∀ τ, 1 ≤ d τ) :
    StrictMono t ∧ Function.Surjective t := by
  have hmono : StrictMono t :=
    strictMono_of_deriv_pos fun τ => (ht τ).deriv ▸ lt_of_lt_of_le one_pos (hd τ)
  have hsub (τ : ℝ) : HasDerivAt (fun τ => t τ - τ) (d τ - 1) τ := (ht τ).sub (hasDerivAt_id' τ)
  have hm : Monotone fun τ => t τ - τ :=
    monotone_of_deriv_nonneg (fun τ => (hsub τ).differentiableAt)
      fun τ => by rw [(hsub τ).deriv]; linarith [hd τ]
  have hcont : Continuous t := continuous_iff_continuousAt.2 fun τ => (ht τ).continuousAt
  refine ⟨hmono, hcont.surjective ?_ ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (t 0) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    have := hm hτ
    simp only [sub_zero] at this
    simp only [id]
    linarith
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left atBot (t 0) tendsto_id)
    filter_upwards [eventually_le_atBot 0] with τ hτ
    have := hm hτ
    simp only [sub_zero] at this
    simp only [id]
    linarith

variable {X : Worldline 3 c}

/-- **The covariant equation of motion implies the equation of motion in a fixed frame.**
A worldline `X(τ)` with the four-velocity `u(τ)` that solves the covariant equation
`m dU^μ/dτ = q F^{μν} U_ν` defines the position `x(t)` and the momentum `p(t) = m c u_s` in the
frame as functions of the time `t = X⁰ / c`. They satisfy `dx/dt = p / (γ m)` and
`dp/dt = q (E + v × B)`, the four-velocity is `u = (γ, p / (m c))`, and the worldline passes through
`x(t)` at the time `t`. -/
lemma IsCovariantTrajectory.exists_isRelativisticTrajectory (hA : Differentiable ℝ A)
    (h : s.IsCovariantTrajectory c A X) :
    ∃ (x : Time → Space) (p : Time → EuclideanSpace ℝ (Fin 3)),
      s.IsRelativisticTrajectory c (s.lorentzForce (A.electricField c) (A.magneticField c)) x p ∧
      ∀ τ, x ((X τ).time c) = (X τ).space ∧
        X.fourVelocity τ = s.fourVelocity c (p ((X τ).time c)) := by
  set u := X.fourVelocity with hu_def
  have hW (τ : ℝ) : HasDerivAt X ((c : ℝ) • (u τ).1) τ := X.hasDerivAt τ
  set t : ℝ → ℝ := fun τ => ((X τ).time c).val with ht_def
  have hu0 (τ : ℝ) : 1 ≤ (u τ).1 (Sum.inl 0) := by
    have := s.one_le_lorentzFactor c ((s.mass * c) • (u τ).1.spatialPart)
    rwa [← s.timeComponent_fourVelocity, fourVelocity_mass_mul_smul_spatialPart] at this
  have ht (τ : ℝ) : HasDerivAt t ((u τ).1 (Sum.inl 0)) τ := by
    have := ((temporalCLM 3).hasFDerivAt.comp_hasDerivAt τ (hW τ)).div_const
      (c : ℝ)
    convert this using 1
    · rfl
    · rw [map_smul, smul_eq_mul, temporalCLM_apply_eq_timeComponent,
        mul_div_cancel_left₀ _ c.pos.ne']
  obtain ⟨hmono, hsurj⟩ := strictMono_surjective_of_one_le_deriv ht hu0
  set φ := StrictMono.orderIsoOfSurjective t hmono hsurj
  set g : ℝ → ℝ := ⇑φ.symm with hg_def
  have hg_t (r : ℝ) : t (g r) = r := φ.apply_symm_apply r
  have hg (r : ℝ) : HasDerivAt g ((u (g r)).1 (Sum.inl 0))⁻¹ r :=
    HasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt (ht (g r))
      (by linarith [hu0 (g r)]) (Eventually.of_forall hg_t)
  set U : ℝ → Lorentz.Vector 3 := fun τ => s.mass • (c : ℝ) • (u τ).1 with hU_def
  set x : Time → Space := fun T => (X (g T.val)).space with hx_def
  set p : Time → EuclideanSpace ℝ (Fin 3) := fun T => spatialCLM 3 (U (g (toRealCLE T)))
    with hp_def
  have hp_eq (T : Time) : p T = (s.mass * c) • (u (g T.val)).1.spatialPart := by
    ext i
    simp [hp_def, hU_def, spatialCLM_apply_eq_spatialPart, smul_smul]
    rfl
  have hfv (T : Time) : s.fourVelocity c (p T) = u (g T.val) := by
    rw [hp_eq, fourVelocity_mass_mul_smul_spatialPart]
  have hγ (T : Time) : s.lorentzFactor c (p T) = (u (g T.val)).1 (Sum.inl 0) := by
    rw [← s.timeComponent_fourVelocity, hfv]
  have htime (T : Time) : (X (g T.val)).time c = T := Time.ext (hg_t T.val)
  have hXr (r : ℝ) : HasDerivAt (fun r => spatialCLM 3 (X (g r)))
      (((u (g r)).1 (Sum.inl 0))⁻¹ • spatialCLM 3 ((c : ℝ) • (u (g r)).1)) r := by
    have := (spatialCLM 3).hasFDerivAt.comp_hasDerivAt r ((hW (g r)).scomp r
      (hg r))
    rw [map_smul, map_smul] at this
    exact this
  have hPr (r : ℝ) : HasDerivAt (fun r => spatialCLM 3 (U (g r)))
      (((u (g r)).1 (Sum.inl 0))⁻¹ •
        spatialCLM 3 (s.charge • A.fieldStrengthMulVec (X (g r)) ((c : ℝ) • (u (g r)).1))) r := by
    have := (spatialCLM 3).hasFDerivAt.comp_hasDerivAt r ((h.equation_of_motion (g r)).scomp r
      (hg r))
    rw [map_smul, map_smul] at this
    exact this
  have hxs : (fun T => (x T -ᵥ (0 : Space) : EuclideanSpace ℝ (Fin 3))) =
      fun T => spatialCLM 3 (X (g (toRealCLE T))) := by
    funext T
    ext i
    simp [Space.vsub_apply, hx_def, spatialCLM_apply_eq_spatialPart]
    rfl
  have hv (T : Time) : ∂ₜᵥ x T =
      ((u (g T.val)).1 (Sum.inl 0))⁻¹ • spatialCLM 3 ((c : ℝ) • (u (g T.val)).1) := by
    rw [derivVec_eq_fderiv_vsub x 0, ← Time.deriv_eq, hxs]
    exact deriv_comp_toRealCLE_of_hasDerivAt _ T _ (hXr T.val)
  have hdp (T : Time) : ∂ₜ p T = ((u (g T.val)).1 (Sum.inl 0))⁻¹ •
      spatialCLM 3 (s.charge • A.fieldStrengthMulVec (X (g T.val)) ((c : ℝ) • (u (g T.val)).1)) :=
    deriv_comp_toRealCLE_of_hasDerivAt (fun r => spatialCLM 3 (U (g r))) T _ (hPr T.val)
  have hgt (τ : ℝ) : g (t τ) = τ := φ.symm_apply_apply τ
  have hsc (w : Lorentz.Vector 3) : spatialCLM 3 ((c : ℝ) • w) = (c : ℝ) • w.spatialPart := by
    ext i
    rfl
  refine ⟨x, p, ⟨fun T => ?_, fun T => ?_, fun T => ?_, fun T => ?_⟩, fun τ => ⟨?_, ?_⟩⟩
  · exact SpaceTime.space.differentiableAt.comp T ((hW _).differentiableAt.comp
      T ((hg T.val).differentiableAt.comp T toRealCLE.differentiableAt))
  · exact (hPr (toRealCLE T)).differentiableAt.comp T toRealCLE.differentiableAt
  · rw [hv, relativisticVelocity, hγ, hp_eq, hsc, smul_smul, smul_smul]
    congr 1
    have := s.mass_ne_zero
    have := (hu0 (g T.val))
    field_simp
  · rw [hdp, hv, lorentzForce, hsc, smul_smul, cross_smul_left]
    set w := (u (g T.val)).1
    have hw : ((c : ℝ) • w).spatialPart = (c : ℝ) • w.spatialPart := hsc w
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change (w (Sum.inl 0))⁻¹ *
      (s.charge * A.fieldStrengthMulVec (X (g T.val)) ((c : ℝ) • w) (Sum.inr i)) = _
    rw [ElectromagneticPotential.fieldStrengthMulVec_inr hA, htime, hw, cross_smul_left,
      apply_smul]
    have hne : w (Sum.inl 0) ≠ 0 := by linarith [hu0 (g T.val)]
    simp only [PiLp.smul_apply, smul_eq_mul, hx_def]
    field_simp
  · show (X (g (t τ))).space = _
    rw [hgt]
  · show _ = s.fourVelocity c (p ⟨t τ⟩)
    rw [hfv]
    exact congrArg u (hgt τ).symm


end ChargedParticle

end ClassicalMechanics
