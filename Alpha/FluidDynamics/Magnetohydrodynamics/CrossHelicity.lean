/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Alpha.SpaceAndTime.Space.Integrals.Box
public import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
import Alpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import Alpha.SpaceAndTime.Space.Derivatives.Curl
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

- `FluidDynamics.IsBarotropicMHD` : The equations of an ideal plasma with a pressure `π(ρ)`.
- `FluidDynamics.IsBarotropicMHD.deriv_inner_velocity_magneticField` : The local balance.
- `FluidDynamics.IsBarotropicMHD.crossHelicity_eq` : The conservation of the cross helicity.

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

open Plasma

open TimeAndSpace

open Time Space Electromagnetism MeasureTheory Matrix InnerProductSpace

/-!

## A. The equations

-/

/-- The equations of ideal magnetohydrodynamics for a fluid with the mass density `ρ` and the
velocity `u` of `fluid` and the pressure `π(ρ)`, in the fields `E` and `B` with the current density
`J`. -/
structure IsBarotropicMHD (𝓕 : FreeSpace) (π : ℝ → ℝ) (fluid : FluidFlow 3) (E : ElectricField)
    (B : MagneticField) (J : CurrentDensity) : Prop where
  /-- Faraday's law and Ampère's law without the displacement current. -/
  lowFrequency : IsLowFrequencyEvolution 𝓕 E B J
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0
  /-- The continuity equation `∂ρ/∂t + ∇ ⬝ (ρ u) = 0`. -/
  continuity : ∀ t x, FluidFlow.continuityResidual 3 fluid t x = 0
  /-- The equation of motion `ρ Du/Dt = J ⨯ B - ∇π(ρ)`. -/
  momentum : ∀ t x, fluid.rho t x • FluidFlow.materialAcceleration 3 fluid t x =
    J t x ⨯ₑ₃ B t x - ∇ (fun x => π (fluid.rho t x)) x
  /-- The electric field vanishes in the frame of the fluid. -/
  ohm : ∀ t x, E t x + fluid.velocity t x ⨯ₑ₃ B t x = 0
  /-- The mass density is differentiable in time and space. -/
  differentiable_density : Differentiable ℝ ↿fluid.rho
  /-- The pressure is differentiable in time and space. -/
  differentiable_pressure : Differentiable ℝ ↿(fun t x => π (fluid.rho t x))
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿fluid.velocity

variable {𝓕 : FreeSpace} {π w : ℝ → ℝ} {ρ p : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {E : ElectricField} {B : MagneticField}
  {J : CurrentDensity}

/-- An ideal plasma whose pressure is a function of the density. -/
lemma IsIdealMHD.isBarotropicMHD {γ : ℝ} (h : IsIdealMHD 𝓕 γ ⟨ρ, u⟩ p E B J)
    (hp : ∀ t x, p t x = π (ρ t x)) : IsBarotropicMHD 𝓕 π ⟨ρ, u⟩ E B J where
  lowFrequency := h.lowFrequency
  div_magneticField := h.div_magneticField
  continuity := h.continuity
  momentum t x := by
    rw [h.momentum t x, funext (hp t)]
  ohm := h.ohm
  differentiable_density := h.differentiable_density
  differentiable_pressure := by
    have h1 : (fun t x => π (ρ t x)) = p := funext fun t => funext fun x => (hp t x).symm
    rw [h1]
    exact h.differentiable_pressure
  differentiable_velocity := h.differentiable_velocity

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
lemma IsBarotropicMHD.deriv_inner_velocity_magneticField (h : IsBarotropicMHD 𝓕 π ⟨ρ, u⟩ E B J)
    (hw : ContDiffOn ℝ 1 w (Set.Ioi 0)) (hπ : ∀ r > 0, HasDerivAt π (r * _root_.deriv w r) r)
    (hρ0 : ∀ t x, 0 < ρ t x) (hρ : ContDiff ℝ 1 ↿ρ) (hu : ContDiff ℝ 1 ↿u) (hB : ContDiff ℝ 1 ↿B)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => ⟪u t x, B t x⟫_ℝ) t =
      (∇ ⬝ fun x => -(⟪u t x, B t x⟫_ℝ • u t x +
        (w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2) • B t x)) x := by
  have dρ : Differentiable ℝ (ρ t) := (contDiff_fixedTime hρ t).differentiable one_ne_zero
  have du : Differentiable ℝ (u t) := (contDiff_fixedTime hu t).differentiable one_ne_zero
  have dB : Differentiable ℝ (B t) := (contDiff_fixedTime hB t).differentiable one_ne_zero
  have dw (x : Space) : DifferentiableAt ℝ w (ρ t x) :=
    (hw.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds (hρ0 t x))
  have dwρ : Differentiable ℝ fun x => w (ρ t x) := fun x => (dw x).comp x (dρ x)
  have dinner : Differentiable ℝ fun x => ⟪u t x, B t x⟫_ℝ := du.inner ℝ dB
  have dkin : Differentiable ℝ fun x => ⟪u t x, u t x⟫_ℝ / 2 := by
    simpa only [div_eq_mul_inv] using (du.inner ℝ du).mul_const (2⁻¹ : ℝ)
  have dc : Differentiable ℝ fun x => w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2 := dwρ.sub dkin
  have hc (i : Fin 3) : ∂[i] (fun x => w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2) x =
      ∂[i] (fun x => w (ρ t x)) x - ∑ j, u t x j * ∂[i] (fun x => u t x j) x := by
    rw [← deriv_inner_self_div_two (du x) i]
    exact congrArg (fun L => L (basis i)) (fderiv_fun_sub (dwρ x) (dkin x))
  -- The time derivative.
  have ht : Differentiable ℝ fun t : Time => (t, x) := by fun_prop
  have dut : Differentiable ℝ fun t => u t x := (hu.differentiable one_ne_zero).comp ht
  have dBt : DifferentiableAt ℝ (fun t => B t x) t :=
    (hB.differentiable one_ne_zero).comp ht t
  have htime : ∂ₜ (fun t => ⟪u t x, B t x⟫_ℝ) t =
      ⟪u t x, ∂ₜ (fun t => B t x) t⟫_ℝ + ⟪∂ₜ (fun t => u t x) t, B t x⟫_ℝ := by
    simp only [Time.deriv_eq]
    exact congrArg (fun L => L (1 : Time)) ((dut t).hasFDerivAt.inner ℝ dBt.hasFDerivAt).fderiv
  have hBt (i : Fin 3) : ∂ₜ (fun t => B t x) t i = -(B t x i * (∇ ⬝ u t) x) +
      ∑ j, B t x j * ∂[j] (fun y => u t y i) x - ∑ j, u t x j * ∂[j] (fun y => B t y i) x := by
    rw [h.lowFrequency.ideal_induction du (h.ohm t), curl_cross_apply du dB,
      h.div_magneticField t x]
    ring
  have hut (i : Fin 3) : ∂ₜ (fun t => u t x) t i = (ρ t x)⁻¹ * (J t x ⨯ₑ₃ B t x) i -
      ∂[i] (fun x => w (ρ t x)) x - ∑ j, u t x j * ∂[j] (fun y => u t y i) x := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (h.momentum t x)
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Space.grad_apply] at h1
    rw [FluidFlow.materialAcceleration_apply h.differentiable_velocity,
      FluidFlow.materialDerivative_apply, space_deriv_pressure (dw x) (hπ _ (hρ0 t x)) (dρ x),
      Time.deriv_euclid dut] at h1
    have h2 := (hρ0 t x).ne'
    field_simp
    linear_combination h1
  have hJB : ⟪J t x ⨯ₑ₃ B t x, B t x⟫_ℝ = 0 := inner_cross_right_self _ _
  rw [inner_eq_three] at hJB
  have hg (i : Fin 3) := (grad_apply (fun x => ⟪u t x, B t x⟫_ℝ) x i).trans
    (space_deriv_inner du dB i x)
  have hg' (i : Fin 3) := (grad_apply (fun x => w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2) x i).trans (hc i)
  rw [htime, div_neg_smul_add_smul dinner dc du dB (h.div_magneticField t x)]
  generalize ∇ (fun x => ⟪u t x, B t x⟫_ℝ) x = G at hg ⊢
  generalize ∇ (fun x => w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2) x = G' at hg' ⊢
  simp only [inner_eq_three, hg, hg', hBt, hut, Fin.sum_univ_three]
  linear_combination (ρ t x)⁻¹ * hJB

/-!

## C. The conservation of the cross helicity

-/

/-- The cross helicity `∫ u ⬝ B` in the box with the corners `a` and `b`. -/
noncomputable def crossHelicity (u B : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : ℝ :=
  ∫ y in Set.Icc a b, ⟪u (pointOfCoord y), B (pointOfCoord y)⟫_ℝ

/-- The cross helicity is constant if the velocity and the magnetic field are tangent to the
walls. -/
lemma IsBarotropicMHD.crossHelicity_eq (h : IsBarotropicMHD 𝓕 π ⟨ρ, u⟩ E B J)
    (hw : ContDiffOn ℝ 1 w (Set.Ioi 0)) (hπ : ∀ r > 0, HasDerivAt π (r * _root_.deriv w r) r)
    (hρ0 : ∀ t x, 0 < ρ t x) (hρ : ContDiff ℝ 1 ↿ρ) (hu : ContDiff ℝ 1 ↿u) (hB : ContDiff ℝ 1 ↿B)
    {a b : Fin 3 → ℝ} (hab : a ≤ b) (huw : ∀ t, IsTangentToBox (u t) a b)
    (hBw : ∀ t, IsTangentToBox (B t) a b) (t t' : Time) :
    crossHelicity (u t) (B t) a b = crossHelicity (u t') (B t') a b := by
  have h1 : ContDiff ℝ 1 ↿(fun t x => ⟪u t x, B t x⟫_ℝ) := hu.inner ℝ hB
  refine Time.eq_of_deriv_eq_zero (deriv_integral_box h1 a b).1 (fun t => ?_) t t'
  have cu := contDiff_fixedTime hu t
  have cB := contDiff_fixedTime hB t
  have cw : ContDiff ℝ 1 fun x => w (ρ t x) :=
    hw.comp_contDiff (contDiff_fixedTime hρ t) (hρ0 t)
  have hv : ContDiff ℝ 1 fun x => -(⟪u t x, B t x⟫_ℝ • u t x +
      (w (ρ t x) - ⟪u t x, u t x⟫_ℝ / 2) • B t x) :=
    (((cu.inner ℝ cB).smul cu).add ((cw.sub ((cu.inner ℝ cu).div_const 2)).smul cB)).neg
  refine ((deriv_integral_box h1 a b).2 t).trans ?_
  simp only [h.deriv_inner_velocity_magneticField hw hπ hρ0 hρ hu hB t]
  have hwall (z : Space) (i : Fin 3) (hz : u t z i = 0) (hz' : B t z i = 0) :
      (-(⟪u t z, B t z⟫_ℝ • u t z + (w (ρ t z) - ⟪u t z, u t z⟫_ℝ / 2) • B t z)) i = 0 := by
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, hz, hz', smul_zero, add_zero,
      neg_zero]
  exact integral_box_div_eq_zero (contDiff_euclidean.mp hv) hab fun i y hy =>
    (hwall _ i (huw t i y hy).1 (hBw t i y hy).1).trans
      (hwall _ i (huw t i y hy).2 (hBw t i y hy).2).symm

end FluidDynamics
