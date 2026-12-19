/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Alpha.SpaceAndTime.Space.Cylindrical
import Mathlib.Analysis.Calculus.FDeriv.Pow
/-!

# Cylindrical pinches

The radial pressure balance in a straight plasma column.

## i. Overview

In a straight cylindrical plasma column the pressure and the magnetic field depend only on the
distance `R` from the axis. The magnetic field has an azimuthal component `b_φ` and an axial
component `b_Z`. In equilibrium the sum of the pressure and the magnetic pressure satisfies
`d/dR (p + (b_φ² + b_Z²) / (2 μ₀)) = -b_φ² / (μ₀ R)`. The right-hand side is the tension of the
azimuthal field lines. In a theta pinch there is no azimuthal field, and the total pressure is
uniform.

The Lundquist field has `b_Z = B₀ J₀(k R)` and `b_φ = B₀ J₁(k R)` with Bessel functions. It
satisfies `∇ ⨯ B = k B` at each point, including the axis, so that the current is parallel to the
field and the magnetic force vanishes.

## ii. Key results

- `Plasma.IsCylindricalField` : A field with components that depend only on the radius.
- `Plasma.IsCylindricalField.pressure_balance` : The radial balance of forces.
- `Plasma.IsCylindricalField.thetaPinch` : The total pressure of a theta pinch is uniform.
- `Plasma.lundquistField` : The force-free field of a cylinder.
- `Plasma.curl_lundquistField` : The curl of the Lundquist field.
- `Plasma.lundquistField_cylindricalPoint` : Its components in cylindrical coordinates.

## iii. Table of contents

- A. Fields that depend on the radius
- B. The balance of forces
- C. The Lundquist field

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* S. Lundquist, Magneto-hydrostatic fields. [ref: lundquist_1950]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open Electromagnetism Filter InnerProductSpace Matrix Space Topology

/-!

## A. Fields that depend on the radius

-/

/-- The magnetic field `B` has the azimuthal component `bφ R` and the axial component `bZ R` at
distance `R` from the axis, and no radial component. -/
def IsCylindricalField (B : Space → EuclideanSpace ℝ (Fin 3)) (bφ bZ : ℝ → ℝ) : Prop :=
  ∀ R φ Z, 0 < R → B (cylindricalPoint R φ Z) = bφ R • azimuthalUnit φ + bZ R • axialUnit

namespace IsCylindricalField

variable {B : Space → EuclideanSpace ℝ (Fin 3)} {bφ bZ : ℝ → ℝ} {R φ Z : ℝ}

/-- The components of a cylindrical field are `0`, `b_φ` and `b_Z`. -/
private lemma components (h : IsCylindricalField B bφ bZ) (hR : 0 < R) (φ Z : ℝ) :
    radialComponent B R φ Z = 0 ∧ azimuthalComponent B R φ Z = bφ R ∧
      axialComponent B R φ Z = bZ R := by
  have h0 := Real.sin_sq_add_cos_sq φ
  simp only [radialComponent, azimuthalComponent, axialComponent, h R φ Z hR, inner_eq_three]
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.isValue, Matrix.cons_val]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination bφ R * h0

/-- The curl of a field that depends only on the radius. -/
lemma curl_eq (h : IsCylindricalField B bφ bZ) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z)) :
    (∇ ⨯ B) (cylindricalPoint R φ Z) =
      (-deriv bZ R) • azimuthalUnit φ + (deriv bφ R + bφ R / R) • axialUnit := by
  have hev : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have h1 : (fun r => axialComponent B r φ Z) =ᶠ[𝓝 R] bZ :=
    hev.mono fun r hr => (h.components hr φ Z).2.2
  have h2 : (fun r => azimuthalComponent B r φ Z) =ᶠ[𝓝 R] bφ :=
    hev.mono fun r hr => (h.components hr φ Z).2.1
  rw [curl_cylindrical hR.ne' hB, h1.deriv_eq, h2.deriv_eq]
  simp only [fun φ Z => (h.components hR φ Z).1, fun φ Z => (h.components hR φ Z).2.1,
    fun φ Z => (h.components hR φ Z).2.2, _root_.deriv_const, mul_zero, sub_zero, zero_sub,
    zero_smul,
    zero_add]

/-!

## B. The balance of forces

-/

/-- The magnetic force on a field that depends only on the radius is radial. -/
lemma curl_cross_eq (h : IsCylindricalField B bφ bZ) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z)) :
    (∇ ⨯ B) (cylindricalPoint R φ Z) ⨯ₑ₃ B (cylindricalPoint R φ Z) =
      (-(bZ R * deriv bZ R + bφ R * deriv bφ R + bφ R ^ 2 / R)) • radialUnit φ := by
  have h0 := Real.sin_sq_add_cos_sq φ
  rw [h.curl_eq hR hB, h R φ Z hR]
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two] <;>
  simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val] <;>
  ring

/-- In an equilibrium that depends only on the radius the gradient of the sum of the pressure and
the magnetic pressure balances the tension of the azimuthal field. -/
lemma pressure_balance {𝓕 : FreeSpace} {J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
    {P : ℝ → ℝ} (h : IsCylindricalField B bφ bZ) (heq : IsStaticEquilibrium 𝓕 B J p)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R) (hR : 0 < R)
    (hbφ : DifferentiableAt ℝ bφ R) (hbZ : DifferentiableAt ℝ bZ R) :
    HasDerivAt (fun R => P R + (bφ R ^ 2 + bZ R ^ 2) / (2 * 𝓕.μ₀))
      (-(bφ R ^ 2 / (𝓕.μ₀ * R))) R := by
  have hμ := 𝓕.μ₀_ne_zero
  have hev : (fun r => p (cylindricalPoint r 0 0)) =ᶠ[𝓝 R] P :=
    (lt_mem_nhds hR).mono fun r hr => hP r 0 0 hr
  have hPd : HasDerivAt P (deriv P R) R := by
    rw [← hev.deriv_eq]
    exact ((hasDerivAt_cylindricalPoint_radius (hp _)).differentiableAt.hasDerivAt
      ).congr_of_eventuallyEq
      hev.symm
  have h1 := heq.curl_cross_eq (Set.mem_univ (cylindricalPoint R 0 0))
  rw [h.curl_cross_eq hR (hB _), grad_cylindrical hR.ne' (hp _), hev.deriv_eq] at h1
  simp only [fun φ Z => hP R φ Z hR, _root_.deriv_const, mul_zero, zero_smul, add_zero] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
  simp only [radialUnit, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, Real.cos_zero,
    mul_one] at h2
  refine (hPd.fun_add (((hbφ.hasDerivAt.fun_pow 2).fun_add
    (hbZ.hasDerivAt.fun_pow 2)).div_const (2 * 𝓕.μ₀))).congr_deriv ?_
  push_cast
  field_simp at h2 ⊢
  linear_combination -h2

/-- In a theta pinch, without an azimuthal field, the sum of the pressure and the magnetic pressure
has no radial gradient. -/
lemma thetaPinch {𝓕 : FreeSpace} {J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
    {P : ℝ → ℝ} (h : IsCylindricalField B 0 bZ) (heq : IsStaticEquilibrium 𝓕 B J p)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R) (hR : 0 < R)
    (hbZ : DifferentiableAt ℝ bZ R) :
    HasDerivAt (fun R => P R + bZ R ^ 2 / (2 * 𝓕.μ₀)) 0 R := by
  simpa using h.pressure_balance heq hB hp hP hR (differentiableAt_const 0) hbZ

end IsCylindricalField

/-!

## C. The Lundquist field

-/

/-- The Lundquist field with the value `B₀` on the axis. Its azimuthal component is
`B₀ J₁(k R)` and its axial component is `B₀ J₀(k R)`. The definition in Cartesian coordinates is
regular on the axis. -/
noncomputable def lundquistField (B₀ k : ℝ) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(B₀ * k * x 1 * Real.besselJOneSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))),
    B₀ * k * x 0 * Real.besselJOneSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)),
    B₀ * Real.besselJZeroSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))]

/-- The components of the Lundquist field in cylindrical coordinates. -/
lemma lundquistField_cylindricalPoint (B₀ k R φ Z : ℝ) :
    lundquistField B₀ k (cylindricalPoint R φ Z) =
      (B₀ * Real.besselJOne (k * R)) • azimuthalUnit φ +
        (B₀ * Real.besselJZero (k * R)) • axialUnit := by
  have h0 := Real.sin_sq_add_cos_sq φ
  have h1 : (cylindricalPoint R φ Z) 0 = R * Real.cos φ := by
    simp [cylindricalPoint, basis_apply]
  have h2 : (cylindricalPoint R φ Z) 1 = R * Real.sin φ := by
    simp [cylindricalPoint, basis_apply]
  have h3 : k ^ 2 * ((R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2) = (k * R) ^ 2 := by
    linear_combination k ^ 2 * R ^ 2 * h0
  rw [← Real.mul_besselJOneSq_sq, ← Real.besselJZeroSq_sq]
  simp only [lundquistField, h1, h2, h3]
  apply ext_three <;>
  simp only [azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val] <;>
  ring

/-- The curl of the Lundquist field is parallel to the field, `∇ ⨯ B = k B`. -/
lemma curl_lundquistField (B₀ k : ℝ) (x : Space) :
    (∇ ⨯ lundquistField B₀ k) x = k • lundquistField B₀ k x := by
  obtain ⟨k', hk', hrec⟩ := Real.hasDerivAt_mul_besselJOneSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))
  have hj := Real.hasDerivAt_besselJZeroSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))
  have hcoord (j : Fin 3) : HasFDerivAt (fun y : Space => y j) (fderiv ℝ (fun y : Space => y j) x)
      x := (by fun_prop : DifferentiableAt ℝ (fun y : Space => y j) x).hasFDerivAt
  have hs := (((hcoord 0).pow 2).fun_add ((hcoord 1).pow 2)).const_mul (k ^ 2)
  have hcomp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))) :
      HasFDerivAt (fun y : Space => g (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) _ x := hg.comp_hasFDerivAt x hs
  have hd (i j : Fin 3) : fderiv ℝ (fun y : Space => y j) x (basis i) = if j = i then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
    simp only [eq_comm]
  have h0 (i : Fin 3) : ∂[i] (fun y => B₀ * Real.besselJZeroSq (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) x =
      B₀ * (-(Real.besselJOneSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) / 2) * (k ^ 2 *
        (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0)))) := by
    rw [Space.deriv_eq, ((hcomp hj).const_mul B₀).fderiv]
    simp [hd]
    split_ifs <;> ring
  have h1 (i j : Fin 3) : ∂[i] (fun y => B₀ * k * y j * Real.besselJOneSq
      (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) x =
      B₀ * k * ((if j = i then 1 else 0) * Real.besselJOneSq (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) +
        x j * (k' * (k ^ 2 * (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0))))) := by
    rw [Space.deriv_eq, (((hcoord j).const_mul (B₀ * k)).fun_mul (hcomp hk')).fderiv]
    simp [hd]
    split_ifs <;> ring
  have h2 (i j : Fin 3) : ∂[i] (fun y => -(B₀ * k * y j * Real.besselJOneSq
      (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)))) x = -∂[i] (fun y => B₀ * k * y j * Real.besselJOneSq
        (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) x := by
    simp [Space.deriv_eq, fderiv_fun_neg]
  have c0 (y : Space) : lundquistField B₀ k y 0 =
      -(B₀ * k * y 1 * Real.besselJOneSq (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) := rfl
  have c1 (y : Space) : lundquistField B₀ k y 1 =
      B₀ * k * y 0 * Real.besselJOneSq (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) := rfl
  have c2 (y : Space) : lundquistField B₀ k y 2 =
      B₀ * Real.besselJZeroSq (k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) := rfl
  apply ext_three <;>
  simp only [curl, Fin.isValue, Fin.reduceAdd, PiLp.smul_apply, smul_eq_mul, c0, c1, c2, h0, h1, h2,
    Fin.reduceEq, ite_true, ite_false]
  · ring
  · ring
  · linear_combination 2 * B₀ * k * hrec

end Plasma
