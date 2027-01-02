/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import PhyslibAlpha.SpaceAndTime.Space.Cylindrical
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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

The pinch effect of an axial current holds the plasma together. If there is no axial field, or a
uniform one, and the pressure falls off faster than `1 / R²`, then the integral of the pressure over
the cross section is `μ₀ I² / (8 π)` with the total current `I`. This is the Bennett relation. It
holds for each profile of the pressure.

A field `(-y f(R²), x f(R²), h(R²))` with smooth functions `f` and `h` is regular on the axis. With
a pressure `q(R²)` it is a static equilibrium in all of space if and only if
`h h' + f (f + s f') = -μ₀ q'` for each value `s > 0` of `R²`.

## ii. Key results

- `Plasma.IsCylindricalField` : A field with components that depend only on the radius.
- `Plasma.IsCylindricalField.pressure_balance` : The radial balance of forces.
- `Plasma.IsCylindricalField.hasDerivAt_totalPressure_of_azimuthal_eq_zero` : The total pressure of
  a theta pinch is uniform.
- `Plasma.IsCylindricalField.bennett_relation` : The Bennett relation.
- `Plasma.pinchField` : A cylindrical field that is regular on the axis.
- `Plasma.isStaticEquilibrium_pinchField_iff` : The condition for a static equilibrium.

## iii. Table of contents

- A. Fields that depend on the radius
- B. The balance of forces
- C. The Bennett relation
- D. Fields that are regular on the axis

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* W. H. Bennett, Magnetically self-focussing streams. [ref: bennett_1934]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open Electromagnetism Filter InnerProductSpace Matrix MeasureTheory Set Space Topology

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

/-- The components of a cylindrical field in the half plane `φ = 0` are Cartesian components. -/
private lemma eq_components (h : IsCylindricalField B bφ bZ) (hR : 0 < R) :
    bφ R = B (cylindricalPoint R 0 0) 1 ∧ bZ R = B (cylindricalPoint R 0 0) 2 := by
  simp [h R 0 0 hR, azimuthalUnit, axialUnit]

/-- The components of a differentiable cylindrical field are differentiable for `R > 0`. -/
lemma differentiableAt_components (h : IsCylindricalField B bφ bZ) (hB : Differentiable ℝ B)
    (hR : 0 < R) : DifferentiableAt ℝ bφ R ∧ DifferentiableAt ℝ bZ R := by
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun r => B (cylindricalPoint r 0 0) i) R :=
    (hasDerivAt_cylindricalPoint_radius (f := fun x => B x i)
      (differentiable_euclidean.mp hB i _)).differentiableAt
  exact ⟨(hd 1).congr_of_eventuallyEq ((lt_mem_nhds hR).mono fun r hr => (h.eq_components hr).1),
    (hd 2).congr_of_eventuallyEq ((lt_mem_nhds hR).mono fun r hr => (h.eq_components hr).2)⟩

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
    (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R) (hR : 0 < R) :
    HasDerivAt (fun R => P R + (bφ R ^ 2 + bZ R ^ 2) / (2 * 𝓕.μ₀))
      (-(bφ R ^ 2 / (𝓕.μ₀ * R))) R := by
  have hμ := 𝓕.μ₀_ne_zero
  have hB := heq.differentiable_magneticField
  have hp : Differentiable ℝ p := fun x => heq.differentiableAt_pressure x (Set.mem_univ x)
  obtain ⟨hbφ, hbZ⟩ := h.differentiableAt_components hB hR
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
lemma hasDerivAt_totalPressure_of_azimuthal_eq_zero {𝓕 : FreeSpace}
    {J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} {P : ℝ → ℝ}
    (h : IsCylindricalField B 0 bZ) (heq : IsStaticEquilibrium 𝓕 B J p)
    (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R) (hR : 0 < R) :
    HasDerivAt (fun R => P R + bZ R ^ 2 / (2 * 𝓕.μ₀)) 0 R := by
  simpa using h.pressure_balance heq hP hR

/-!

## C. The Bennett relation

-/

/-- The function `R² P + (R b_φ)² / (2 μ₀)` has the derivative `2 R P` if the axial field is
uniform. -/
private lemma hasDerivAt_virial {𝓕 : FreeSpace} {J : Space → EuclideanSpace ℝ (Fin 3)}
    {p : Space → ℝ} {P : ℝ → ℝ} {b₀ : ℝ} (h : IsCylindricalField B bφ fun _ => b₀)
    (heq : IsStaticEquilibrium 𝓕 B J p)
    (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R) (hR : 0 < R) :
    HasDerivAt (fun R => R ^ 2 * P R + (R * bφ R) ^ 2 / (2 * 𝓕.μ₀)) (2 * R * P R) R := by
  have hμ := 𝓕.μ₀_ne_zero
  have h1 := (((hasDerivAt_id R).fun_pow 2).fun_mul (h.pressure_balance heq hP hR)).fun_sub
    (((hasDerivAt_id R).fun_pow 2).mul_const (b₀ ^ 2 / (2 * 𝓕.μ₀)))
  have h2 : (fun R => R ^ 2 * P R + (R * bφ R) ^ 2 / (2 * 𝓕.μ₀)) = fun R =>
      id R ^ 2 * (P R + (bφ R ^ 2 + b₀ ^ 2) / (2 * 𝓕.μ₀)) - id R ^ 2 * (b₀ ^ 2 / (2 * 𝓕.μ₀)) := by
    funext r
    simp only [id]
    ring
  rw [h2]
  refine h1.congr_deriv ?_
  simp only [id]
  push_cast
  field_simp
  ring

/-- The Bennett relation for a cylindrical plasma without axial field, or with a uniform one. If the
pressure is not negative and falls off faster than `1 / R²`, then the total current `I` and the
integral of the pressure over the cross section satisfy `μ₀ I² = 8 π ∫ p dA`. -/
theorem bennett_relation {𝓕 : FreeSpace} {J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
    {P : ℝ → ℝ} {b₀ I : ℝ} (h : IsCylindricalField B bφ fun _ => b₀)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hP : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = P R)
    (hP₀ : ∀ R, 0 < R → 0 ≤ P R) (hlim : Tendsto (fun R => R ^ 2 * P R) atTop (𝓝 0))
    (hI : Tendsto (fun R => 2 * Real.pi * R * bφ R / 𝓕.μ₀) atTop (𝓝 I)) :
    𝓕.μ₀ * I ^ 2 = 8 * Real.pi * ∫ R in Ioi (0 : ℝ), 2 * Real.pi * R * P R := by
  have hμ := 𝓕.μ₀_ne_zero
  have hπ := Real.pi_ne_zero
  have hc : Continuous fun R : ℝ => cylindricalPoint R 0 0 := by
    unfold cylindricalPoint
    fun_prop
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x =>
    (heq.differentiableAt_pressure x (mem_univ x)).continuousAt
  have hBc : Continuous fun x => B x 1 :=
    (differentiable_euclidean.mp heq.differentiable_magneticField 1).continuous
  have h0 : ContinuousWithinAt (fun R => R ^ 2 * P R + (R * bφ R) ^ 2 / (2 * 𝓕.μ₀)) (Ici 0) 0 := by
    have h1 : Continuous fun R : ℝ => R ^ 2 * p (cylindricalPoint R 0 0) +
        (R * B (cylindricalPoint R 0 0) 1) ^ 2 / (2 * 𝓕.μ₀) :=
      ((continuous_id.pow 2).mul (hpc.comp hc)).add
        (((continuous_id.mul (hBc.comp hc)).pow 2).div_const _)
    refine h1.continuousWithinAt.congr (fun R hR => ?_) (by simp)
    rcases (mem_Ici.mp hR).eq_or_lt with rfl | hR
    · simp
    · rw [hP R 0 0 hR, (h.eq_components hR).1]
  have h2 : Tendsto (fun R => R ^ 2 * P R + (R * bφ R) ^ 2 / (2 * 𝓕.μ₀)) atTop
      (𝓝 (0 + (𝓕.μ₀ * I / (2 * Real.pi)) ^ 2 / (2 * 𝓕.μ₀))) := by
    refine hlim.add (Tendsto.div_const (Tendsto.pow ?_ 2) _)
    refine ((hI.const_mul 𝓕.μ₀).div_const (2 * Real.pi)).congr fun R => ?_
    field_simp
  have h3 := integral_Ioi_of_hasDerivAt_of_nonneg h0
    (fun R hR => h.hasDerivAt_virial heq hP hR)
    (fun R hR => mul_nonneg (mul_nonneg zero_le_two (le_of_lt hR)) (hP₀ R hR)) h2
  have h4 : ∫ R in Ioi (0 : ℝ), 2 * Real.pi * R * P R =
      Real.pi * ∫ R in Ioi (0 : ℝ), 2 * R * P R := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun R => by ring)
  rw [h4, h3]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero,
    zero_add, sub_zero]
  field_simp
  ring

end IsCylindricalField

/-!

## D. Fields that are regular on the axis

-/

/-- The magnetic field with the azimuthal component `R f(R²)` and the axial component `h(R²)`. In
Cartesian coordinates it is regular on the axis. -/
noncomputable def pinchField (f h : ℝ → ℝ) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(x 1 * f (x 0 ^ 2 + x 1 ^ 2)), x 0 * f (x 0 ^ 2 + x 1 ^ 2), h (x 0 ^ 2 + x 1 ^ 2)]

/-- The square of the radius of a point with given cylindrical coordinates. -/
lemma sq_add_sq_cylindricalPoint (R φ Z : ℝ) :
    cylindricalPoint R φ Z 0 ^ 2 + cylindricalPoint R φ Z 1 ^ 2 = R ^ 2 := by
  have h0 := Real.sin_sq_add_cos_sq φ
  simp only [cylindricalPoint, Space.add_apply, Space.smul_apply, basis_apply]
  simp
  linear_combination R ^ 2 * h0

/-- The components of the field in cylindrical coordinates. -/
lemma isCylindricalField_pinchField (f h : ℝ → ℝ) :
    IsCylindricalField (pinchField f h) (fun R => R * f (R ^ 2)) fun R => h (R ^ 2) := by
  intro R φ Z _
  have h1 : cylindricalPoint R φ Z 0 = R * Real.cos φ := by simp [cylindricalPoint, basis_apply]
  have h2 : cylindricalPoint R φ Z 1 = R * Real.sin φ := by simp [cylindricalPoint, basis_apply]
  rw [pinchField, sq_add_sq_cylindricalPoint, h1, h2]
  apply ext_three <;>
  simp only [azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val] <;>
  ring

/-- The derivative of a function of the square of the radius. -/
private lemma hasFDerivAt_radiusSq {g : ℝ → ℝ} {g' : ℝ} {x : Space}
    (hg : HasDerivAt g g' (x 0 ^ 2 + x 1 ^ 2)) :
    DifferentiableAt ℝ (fun y : Space => g (y 0 ^ 2 + y 1 ^ 2)) x ∧ ∀ i : Fin 3,
      ∂[i] (fun y : Space => g (y 0 ^ 2 + y 1 ^ 2)) x = g' *
        (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0)) := by
  have hcoord (j : Fin 3) : HasFDerivAt (fun y : Space => y j) (fderiv ℝ (fun y : Space => y j) x)
      x := (by fun_prop : DifferentiableAt ℝ (fun y : Space => y j) x).hasFDerivAt
  have hs := ((hcoord 0).pow 2).fun_add ((hcoord 1).pow 2)
  have h1 : HasFDerivAt (fun y : Space => g (y 0 ^ 2 + y 1 ^ 2)) _ x := hg.comp_hasFDerivAt x hs
  refine ⟨h1.differentiableAt, fun i => ?_⟩
  have hd (j : Fin 3) : fderiv ℝ (fun y : Space => y j) x (basis i) = if j = i then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
    simp only [eq_comm]
  rw [Space.deriv_eq, h1.fderiv]
  simp [hd]
  split_ifs <;> ring

/-- The derivative of a coordinate times a function of the square of the radius. -/
private lemma deriv_coord_mul {g : ℝ → ℝ} {g' : ℝ} {x : Space}
    (hg : HasDerivAt g g' (x 0 ^ 2 + x 1 ^ 2)) (i j : Fin 3) :
    ∂[i] (fun y : Space => y j * g (y 0 ^ 2 + y 1 ^ 2)) x =
      (if j = i then 1 else 0) * g (x 0 ^ 2 + x 1 ^ 2) + x j * (g' *
        (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0))) := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_radiusSq hg
  have h3 : DifferentiableAt ℝ (fun y : Space => y j) x := by fun_prop
  have h4 : ∂[i] (fun y : Space => y j) x = if j = i then 1 else 0 := by
    rw [Space.deriv_component]
    simp only [eq_comm]
  rw [← h2 i, ← h4]
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul h3 h1]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The derivatives of the components of the field. -/
private lemma deriv_pinchField {f h : ℝ → ℝ} {f' h' : ℝ} {x : Space}
    (hf : HasDerivAt f f' (x 0 ^ 2 + x 1 ^ 2)) (hh : HasDerivAt h h' (x 0 ^ 2 + x 1 ^ 2))
    (i : Fin 3) :
    ∂[i] (fun y => pinchField f h y 0) x = -((if (1 : Fin 3) = i then 1 else 0) *
        f (x 0 ^ 2 + x 1 ^ 2) + x 1 * (f' * (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0)))) ∧
      ∂[i] (fun y => pinchField f h y 1) x = (if (0 : Fin 3) = i then 1 else 0) *
        f (x 0 ^ 2 + x 1 ^ 2) + x 0 * (f' * (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0))) ∧
      ∂[i] (fun y => pinchField f h y 2) x = h' * (2 * x 0 * (if (0 : Fin 3) = i then 1 else 0) +
          2 * x 1 * (if (1 : Fin 3) = i then 1 else 0)) := by
  refine ⟨?_, deriv_coord_mul hf i 0, (hasFDerivAt_radiusSq hh).2 i⟩
  rw [← deriv_coord_mul hf i 1]
  simp only [Space.deriv_eq]
  change fderiv ℝ (fun y : Space => -(y 1 * f (y 0 ^ 2 + y 1 ^ 2))) x (basis i) = _
  rw [fderiv_fun_neg]
  rfl

/-- The field is differentiable if the functions `f` and `h` are differentiable for `s ≥ 0`. -/
lemma differentiable_pinchField {f h : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → DifferentiableAt ℝ f s)
    (hh : ∀ s, 0 ≤ s → DifferentiableAt ℝ h s) : Differentiable ℝ (pinchField f h) := by
  refine differentiable_euclidean.mpr fun i x => ?_
  have hs : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have h1 := (hasFDerivAt_radiusSq (hf _ hs).hasDerivAt).1
  have h2 := (hasFDerivAt_radiusSq (hh _ hs).hasDerivAt).1
  fin_cases i
  · exact ((by fun_prop : DifferentiableAt ℝ (fun y : Space => y 1) x).fun_mul h1).fun_neg
  · exact (by fun_prop : DifferentiableAt ℝ (fun y : Space => y 0) x).fun_mul h1
  · exact h2

/-- The field has no divergence. -/
lemma div_pinchField {f h : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → DifferentiableAt ℝ f s)
    (hh : ∀ s, 0 ≤ s → DifferentiableAt ℝ h s) (x : Space) : (∇ ⬝ pinchField f h) x = 0 := by
  have hs : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have hd := deriv_pinchField (hf _ hs).hasDerivAt (hh _ hs).hasDerivAt
  simp only [div, Fin.sum_univ_three, (hd 0).1, (hd 1).2.1, (hd 2).2.2]
  simp
  ring

/-- The curl of the field. -/
lemma curl_pinchField {f h : ℝ → ℝ} {f' h' : ℝ} {x : Space}
    (hf : HasDerivAt f f' (x 0 ^ 2 + x 1 ^ 2)) (hh : HasDerivAt h h' (x 0 ^ 2 + x 1 ^ 2)) :
    (∇ ⨯ pinchField f h) x = !₂[2 * x 1 * h', -(2 * x 0 * h'),
      2 * (f (x 0 ^ 2 + x 1 ^ 2) + (x 0 ^ 2 + x 1 ^ 2) * f')] := by
  have hd := deriv_pinchField hf hh
  apply ext_three <;>
  simp only [curl, Fin.isValue, Fin.reduceAdd, (hd 0).2.1, (hd 0).2.2, (hd 1).1, (hd 1).2.2,
    (hd 2).1, (hd 2).2.1, Matrix.cons_val] <;>
  simp <;>
  ring

/-- The field with the components `R f(R²)` and `h(R²)`, its current density and the pressure
`q(R²)` are a static equilibrium in all of space if and only if `h h' + f (f + s f') = -μ₀ q'` for
each value `s > 0` of `R²`. -/
lemma isStaticEquilibrium_pinchField_iff (𝓕 : FreeSpace) {f h q : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → DifferentiableAt ℝ f s) (hh : ∀ s, 0 ≤ s → DifferentiableAt ℝ h s)
    (hq : ∀ s, 0 ≤ s → DifferentiableAt ℝ q s) :
    IsStaticEquilibrium 𝓕 (pinchField f h) (fun x => 𝓕.μ₀⁻¹ • (∇ ⨯ pinchField f h) x)
        (fun x => q (x 0 ^ 2 + x 1 ^ 2)) ↔
      ∀ s, 0 < s → h s * _root_.deriv h s + f s * (f s + s * _root_.deriv f s) =
        -(𝓕.μ₀ * _root_.deriv q s) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hs (x : Space) : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have hforce (x : Space) : (𝓕.μ₀⁻¹ • (∇ ⨯ pinchField f h) x) ⨯ₑ₃ pinchField f h x -
      (∇ fun x : Space => q (x 0 ^ 2 + x 1 ^ 2)) x =
        (-(2 * 𝓕.μ₀⁻¹ * (h (x 0 ^ 2 + x 1 ^ 2) * _root_.deriv h (x 0 ^ 2 + x 1 ^ 2) +
          f (x 0 ^ 2 + x 1 ^ 2) * (f (x 0 ^ 2 + x 1 ^ 2) + (x 0 ^ 2 + x 1 ^ 2) *
            _root_.deriv f (x 0 ^ 2 + x 1 ^ 2)) + 𝓕.μ₀ * _root_.deriv q (x 0 ^ 2 + x 1 ^ 2)))) •
          (!₂[x 0, x 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [curl_pinchField (hf _ (hs x)).hasDerivAt (hh _ (hs x)).hasDerivAt]
    have hg := (hasFDerivAt_radiusSq (hq _ (hs x)).hasDerivAt).2
    apply ext_three <;>
    simp only [PiLp.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two, grad_apply, hg,
      pinchField, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] <;>
    simp <;>
    field_simp <;>
    ring
  constructor
  · intro heq s hs0
    have h1 := hforce (√s • basis 0)
    have h2 := heq.force_balance (√s • basis 0) (mem_univ _)
    rw [h2, sub_self] at h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
    simp [Real.sq_sqrt hs0.le, basis_apply, hμ, (Real.sqrt_pos.mpr hs0).ne'] at h3
    linarith
  · intro hbal
    refine ⟨isOpen_univ, differentiable_pinchField hf hh,
      fun x _ => (hasFDerivAt_radiusSq (hq _ (hs x)).hasDerivAt).1, div_pinchField hf hh,
      fun x => (smul_inv_smul₀ hμ _).symm, fun x _ => ?_⟩
    rw [← sub_eq_zero, hforce x]
    rcases (hs x).eq_or_lt with h0 | h0
    · have h1 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h2 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply ext_three <;> simp [h1, h2]
    · rw [hbal _ h0]
      simp

end Plasma
