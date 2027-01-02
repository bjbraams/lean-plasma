/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Alpha.SpaceAndTime.Space.Integrals.Box
public import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
import PhyslibAlpha.SpaceAndTime.Space.FieldLineCurvature
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# The cross helicity

The conservation of the integral of the velocity along the magnetic field.

## i. Overview

The cross helicity is the integral `∫ u ⬝ B` of the product of the velocity and the magnetic field.
It is a constant of the motion of an ideal plasma whose pressure is a function `π(ρ)` of the density
alone. Let `w` be the enthalpy per unit mass, with `dw/dρ = (dπ/dρ) / ρ`. The local balance is

`∂(u ⬝ B)/∂t + ∇ ⬝ ((u ⬝ B) u + (w - u² / 2) B) = 0`.

The Lorentz force does not contribute because it is perpendicular to the magnetic field. If the
velocity and the magnetic field are tangent to the walls, there is no flux through the walls and the
integral is constant.

A general ideal plasma has the equation of motion of this model when its pressure is a function of
the density alone, for example when its entropy is uniform.

## ii. Key results

- `FluidDynamics.MagnetohydrodynamicFlow.IsBarotropic` :
  The equations of an ideal plasma with a pressure `π(ρ)`.
- `FluidDynamics.MagnetohydrodynamicFlow.IsBarotropic.deriv_inner_velocity_magneticField` :
  The local balance.
- `FluidDynamics.MagnetohydrodynamicFlow.IsBarotropic.crossHelicity_eq` :
  The conservation of the cross helicity.

## iii. Table of contents

- A. The equations
- B. The local balance
- C. The conservation of the cross helicity

## iv. References

* L. Woltjer, A theorem on force-free magnetic fields. [ref: woltjer_1958]
* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open Time Space Electromagnetism MeasureTheory Matrix InnerProductSpace

/-!

## A. The equations

-/

/-- The equations of an ideal plasma whose pressure `π(ρ)` is a function of the density. They are
the balance laws of mass and momentum and the equations of the field in a perfectly conducting
fluid. -/
structure MagnetohydrodynamicFlow.IsBarotropic (𝓕 : FreeSpace) (π : ℝ → ℝ)
    (M : MagnetohydrodynamicFlow) : Prop extends
    M.SatisfiesBalanceLaws 𝓕, M.IsPerfectlyConducting where
  /-- The pressure is a function of the density. -/
  pressure_eq : ∀ t x, M.pressure t x = π (M.rho t x)

variable {𝓕 : FreeSpace} {π w : ℝ → ℝ} {M : MagnetohydrodynamicFlow}

/-- An ideal plasma whose pressure is a function of the density. -/
lemma MagnetohydrodynamicFlow.IsIdeal.isBarotropic {γ : ℝ} (h : M.IsIdeal 𝓕 γ)
    (hp : ∀ t x, M.pressure t x = π (M.rho t x)) : M.IsBarotropic 𝓕 π where
  toSatisfiesBalanceLaws := h.toSatisfiesBalanceLaws
  ohm := h.ohm
  pressure_eq := hp

/-!

## B. The local balance

-/

/-- The product rule for the derivative of the inner product of two vector fields, written in
components. -/
private lemma space_deriv_inner {v v' : Space → EuclideanSpace ℝ (Fin 3)}
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ v') (i : Fin 3) (x : Space) :
    ∂[i] (fun x => ⟪v x, v' x⟫_ℝ) x =
      ∑ j, (v x j * ∂[i] (fun x => v' x j) x + v' x j * ∂[i] (fun x => v x j) x) := by
  have d (j : Fin 3) : DifferentiableAt ℝ (fun x => v x j) x := by fun_prop
  have d' (j : Fin 3) : DifferentiableAt ℝ (fun x => v' x j) x := by fun_prop
  have h := (((d 0).hasFDerivAt.mul (d' 0).hasFDerivAt).fun_add
    ((d 1).hasFDerivAt.mul (d' 1).hasFDerivAt)).fun_add
      ((d 2).hasFDerivAt.mul (d' 2).hasFDerivAt)
  simp only [inner_eq_three, Space.deriv_eq]
  refine (congrArg (fun L => L (basis i)) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Fin.sum_univ_three]

/-- The gradient of the pressure `π(f)` is `f` times the gradient of `w(f)` if `π'(r) = r w'(r)`.
The function `w` is the enthalpy per unit mass for the density `f`. -/
private lemma space_deriv_pressure {f : Space → ℝ} {x : Space}
    (hw : DifferentiableAt ℝ w (f x)) (hπ : HasDerivAt π (f x * _root_.deriv w (f x)) (f x))
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    ∂[i] (fun x => π (f x)) x = f x * ∂[i] (fun x => w (f x)) x := by
  have h1 := hπ.comp_hasFDerivAt x hf.hasFDerivAt
  have h2 := hw.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  refine (congrArg (fun L => L (basis i)) h1.fderiv).trans ?_
  refine Eq.trans ?_ (congrArg (fun L => f x * L (basis i)) h2.fderiv).symm
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The divergence of the flux `-(a u + c B)` of the cross helicity for a field `B` without
divergence. -/
private lemma div_neg_smul_add_smul {a c : Space → ℝ} {v v' : Space → EuclideanSpace ℝ (Fin 3)}
    (ha : Differentiable ℝ a) (hc : Differentiable ℝ c) (hv : Differentiable ℝ v)
    (hv' : Differentiable ℝ v') {x : Space} (hdiv : (∇ ⬝ v') x = 0) :
    (∇ ⬝ fun x => -(a x • v x + c x • v' x)) x =
      -((a x * (∇ ⬝ v) x + ⟪∇ a x, v x⟫_ℝ) + ⟪∇ c x, v' x⟫_ℝ) := by
  have h1 : (fun x => -(a x • v x + c x • v' x)) =
      (-1 : ℝ) • ((fun x => a x • v x) + fun x => c x • v' x) := by
    funext x
    exact (neg_one_smul ℝ _).symm
  have d1 : Differentiable ℝ fun x => a x • v x := ha.smul hv
  have d2 : Differentiable ℝ fun x => c x • v' x := hc.smul hv'
  rw [h1, div_smul _ _ (d1.add d2), div_add _ _ d1 d2]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, neg_one_mul]
  rw [div_fun_smul _ _ ha hv, div_fun_smul _ _ hc hv', hdiv, mul_zero, add_zero,
    add_comm (a x * _)]

/-- The local balance of the cross helicity. The function `w` is the enthalpy per unit mass. -/
lemma MagnetohydrodynamicFlow.IsBarotropic.deriv_inner_velocity_magneticField (h : M.IsBarotropic 𝓕
    π)
    (hw : ContDiffOn ℝ 1 w (Set.Ioi 0)) (hπ : ∀ r > 0, HasDerivAt π (r * _root_.deriv w r) r)
    (hρ0 : ∀ t x, 0 < M.rho t x) (hρ : ContDiff ℝ 1 ↿M.rho) (hu : ContDiff ℝ 1 ↿M.velocity)
      (hB : ContDiff ℝ 1 ↿M.magneticField)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => ⟪M.velocity t x, M.magneticField t x⟫_ℝ) t =
      (∇ ⬝ fun x => -(⟪M.velocity t x, M.magneticField t x⟫_ℝ • M.velocity t x +
        (w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) • M.magneticField t x)) x := by
  have dρ : Differentiable ℝ (M.rho t) := (contDiff_fixedTime hρ t).differentiable one_ne_zero
  have du : Differentiable ℝ (M.velocity t) := (contDiff_fixedTime hu t).differentiable one_ne_zero
  have dB : Differentiable ℝ (M.magneticField t) := (contDiff_fixedTime hB t).differentiable
      one_ne_zero
  have dw (x : Space) : DifferentiableAt ℝ w (M.rho t x) :=
    (hw.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds (hρ0 t x))
  have dwρ : Differentiable ℝ fun x => w (M.rho t x) := fun x => (dw x).comp x (dρ x)
  have dinner : Differentiable ℝ fun x => ⟪M.velocity t x, M.magneticField t x⟫_ℝ := du.inner ℝ dB
  have dkin : Differentiable ℝ fun x => ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2 := by
    simpa only [div_eq_mul_inv] using (du.inner ℝ du).mul_const (2⁻¹ : ℝ)
  have dc : Differentiable ℝ fun x => w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2 :=
      dwρ.sub dkin
  have hc (i : Fin 3) : ∂[i] (fun x => w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) x =
      ∂[i] (fun x => w (M.rho t x)) x - ∑ j, M.velocity t x j * ∂[i] (fun x => M.velocity t x j)
        x := by
    rw [← deriv_inner_self_div_two (du x) i]
    exact congrArg (fun L => L (basis i)) (fderiv_fun_sub (dwρ x) (dkin x))
  -- The time derivative.
  have ht : Differentiable ℝ fun t : Time => (t, x) := by fun_prop
  have dut : Differentiable ℝ fun t => M.velocity t x := (hu.differentiable one_ne_zero).comp ht
  have dBt : DifferentiableAt ℝ (fun t => M.magneticField t x) t :=
    (hB.differentiable one_ne_zero).comp ht t
  have htime : ∂ₜ (fun t => ⟪M.velocity t x, M.magneticField t x⟫_ℝ) t =
      ⟪M.velocity t x, ∂ₜ (fun t => M.magneticField t x) t⟫_ℝ + ⟪∂ₜ (fun t => M.velocity t x) t,
        M.magneticField t x⟫_ℝ := by
    simp only [Time.deriv_eq]
    exact congrArg (fun L => L (1 : Time)) ((dut t).hasFDerivAt.inner ℝ dBt.hasFDerivAt).fderiv
  have hBt (i : Fin 3) : ∂ₜ (fun t => M.magneticField t x) t i = -(M.magneticField t x i *
      (∇ ⬝ M.velocity t) x) +
      ∑ j, M.magneticField t x j * ∂[j] (fun y => M.velocity t y i) x - ∑ j, M.velocity t x j *
        ∂[j] (fun y => M.magneticField t y i) x := by
    rw [h.induction, curl_cross_apply du dB,
      h.div_magneticField t x]
    ring
  have hut (i : Fin 3) : ∂ₜ (fun t => M.velocity t x) t i = (M.rho t x)⁻¹ *
      (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x) i -
      ∂[i] (fun x => w (M.rho t x)) x - ∑ j, M.velocity t x j * ∂[j] (fun y => M.velocity t y i)
        x := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (h.momentum t x)
    have hp : M.pressure t = fun x => π (M.rho t x) := funext (h.pressure_eq t)
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Space.grad_apply, hp] at h1
    rw [FluidFlow.materialAcceleration_apply h.differentiable_velocity,
      FluidFlow.materialDerivative_apply, space_deriv_pressure (dw x) (hπ _ (hρ0 t x)) (dρ x),
      Time.deriv_euclid dut] at h1
    have h2 := (hρ0 t x).ne'
    field_simp
    linear_combination h1
  have hJB : ⟪M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x, M.magneticField t x⟫_ℝ = 0 :=
      inner_cross_right_self _ _
  rw [inner_eq_three] at hJB
  have hg (i : Fin 3) := (grad_apply (fun x => ⟪M.velocity t x, M.magneticField t x⟫_ℝ) x i).trans
    (space_deriv_inner du dB i x)
  have hg' (i : Fin 3) := (grad_apply (fun x => w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ
      / 2) x i).trans (hc i)
  rw [htime, div_neg_smul_add_smul dinner dc du dB (h.div_magneticField t x)]
  generalize ∇ (fun x => ⟪M.velocity t x, M.magneticField t x⟫_ℝ) x = G at hg ⊢
  generalize ∇ (fun x => w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) x = G' at hg' ⊢
  simp only [inner_eq_three, hg, hg', hBt, hut, Fin.sum_univ_three]
  linear_combination (M.rho t x)⁻¹ * hJB

/-!

## C. The conservation of the cross helicity

-/

/-- The cross helicity `∫ u ⬝ B` in the box with the corners `a` and `b`. -/
noncomputable def crossHelicity (u B : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : ℝ :=
  ∫ y in Set.Icc a b, ⟪u (pointOfCoord y), B (pointOfCoord y)⟫_ℝ

/-- The cross helicity is constant if the velocity and the magnetic field are tangent to the
walls. -/
lemma MagnetohydrodynamicFlow.IsBarotropic.crossHelicity_eq (h : M.IsBarotropic 𝓕 π)
    (hw : ContDiffOn ℝ 1 w (Set.Ioi 0)) (hπ : ∀ r > 0, HasDerivAt π (r * _root_.deriv w r) r)
    (hρ0 : ∀ t x, 0 < M.rho t x) (hρ : ContDiff ℝ 1 ↿M.rho) (hu : ContDiff ℝ 1 ↿M.velocity)
      (hB : ContDiff ℝ 1 ↿M.magneticField)
    {a b : Fin 3 → ℝ} (hab : a ≤ b) (huw : ∀ t, IsTangentToBox (M.velocity t) a b)
    (hBw : ∀ t, IsTangentToBox (M.magneticField t) a b) (t t' : Time) :
    crossHelicity (M.velocity t) (M.magneticField t) a b = crossHelicity (M.velocity t')
      (M.magneticField t') a b := by
  have h1 : ContDiff ℝ 1 ↿(fun t x => ⟪M.velocity t x, M.magneticField t x⟫_ℝ) := hu.inner ℝ hB
  refine Time.eq_of_deriv_eq_zero (deriv_integral_box h1 a b).1 (fun t => ?_) t t'
  have cu := contDiff_fixedTime hu t
  have cB := contDiff_fixedTime hB t
  have cw : ContDiff ℝ 1 fun x => w (M.rho t x) :=
    hw.comp_contDiff (contDiff_fixedTime hρ t) (hρ0 t)
  have hv : ContDiff ℝ 1 fun x => -(⟪M.velocity t x, M.magneticField t x⟫_ℝ • M.velocity t x +
      (w (M.rho t x) - ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) • M.magneticField t x) :=
    (((cu.inner ℝ cB).smul cu).add ((cw.sub ((cu.inner ℝ cu).div_const 2)).smul cB)).neg
  refine ((deriv_integral_box h1 a b).2 t).trans ?_
  simp only [h.deriv_inner_velocity_magneticField hw hπ hρ0 hρ hu hB t]
  have hwall (z : Space) (i : Fin 3) (hz : M.velocity t z i = 0) (hz' : M.magneticField t z i = 0) :
      (-(⟪M.velocity t z, M.magneticField t z⟫_ℝ • M.velocity t z +
        (w (M.rho t z) - ⟪M.velocity t z, M.velocity t z⟫_ℝ / 2) • M.magneticField t z)) i = 0 := by
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, hz, hz', smul_zero, add_zero,
      neg_zero]
  exact integral_box_div_eq_zero (contDiff_euclidean.mp hv) hab fun i y hy =>
    (hwall _ i (huw t i y hy).1 (hBw t i y hy).1).trans
      (hwall _ i (huw t i y hy).2 (hBw t i y hy).2).symm

end FluidDynamics
