/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Alpha.SpaceAndTime.Space.AxisymmetricMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
/-!

# Pitch-angle scattering in the Lorentz model

Electron collisions with infinitely heavy ions change only the direction of velocity.

## i. Overview

Collisions of electrons with ions of infinite mass change the direction of the velocity but not the
speed. The collision operator of this Lorentz model is `C h = (1/2) ν(|v|) Δ_S h`, where `ν` is the
deflection frequency and `Δ_S` is the Laplacian on the sphere of constant speed. In terms of the
derivatives `R_i h = (e_i ⨯ v) ⬝ ∇h` along the rotations about the three axes, `Δ_S = ∑ R_i²`.

A solid spherical harmonic of degree `ℓ` is a harmonic function `p` with `p(t v) = t^ℓ p(v)`. The
product of `p` and a function of the speed is an eigenfunction of `Δ_S`, so that
`C h = -ν ℓ (ℓ + 1) / 2 h`. Functions of the speed alone are in the kernel of the operator. If `ν`
is positive, then the kernel contains no other functions that are twice continuously differentiable.
The equation `C h = φ(|v|) (a ⬝ v)` for the response to a force has the solution
`h = -φ(|v|) (a ⬝ v) / ν(|v|)`.

## ii. Key results

- `Plasma.rotationDeriv` : The derivative along the rotations about an axis.
- `Plasma.lorentzOperator` : The collision operator.
- `Plasma.sum_rotationDeriv_rotationDeriv` : The relation to the Laplacian.
- `Plasma.lorentzOperator_harmonic` : The eigenvalues.
- `Plasma.lorentzOperator_driven` : The response to a force.
- `Plasma.lorentzOperator_eq_zero_iff` : The kernel.

## iii. Table of contents

- A. Derivatives along rotations
- B. Spherical harmonics
- C. The response to a force
- D. Functions without derivatives along rotations
- E. The kernel

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open ContDiff InnerProductSpace Filter Laplacian Matrix MeasureTheory Space Topology

/-!

## A. Derivatives along rotations

-/

/-- The derivative of `h` at the velocity `v` along the rotations about the axis `i`. -/
noncomputable def rotationDeriv (i : Fin 3) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ h v (EuclideanSpace.single i 1 ⨯ₑ₃ v)

/-- The collision operator of the Lorentz model with the deflection frequency `ν`, which is a
function of the speed. -/
noncomputable def lorentzOperator (ν : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 2 * ν ‖v‖ * ∑ i, rotationDeriv i (rotationDeriv i h) v

/-- The vector field of the rotations about the axis `i` as a linear map. -/
private noncomputable def rotationField (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.mk ⟨fun v => EuclideanSpace.single i 1 ⨯ₑ₃ v, fun x y => by
      rw [Space.cross_anticomm, Space.cross_add_left, neg_add, ← Space.cross_anticomm,
        ← Space.cross_anticomm]⟩ fun c x => Space.cross_smul_right _ x c)

/-- The value of the linear map. -/
private lemma rotationField_apply (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    rotationField i v = EuclideanSpace.single i 1 ⨯ₑ₃ v := rfl

/-- The derivative of the norm vanishes along a rotation. -/
private lemma fderiv_norm_rotation (i : Fin 3) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) v (rotationField i v) = 0 := by
  have h1 := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  rw [h1.fderiv]
  have h2 : ⟪v, rotationField i v⟫_ℝ = 0 := by
    rw [rotationField_apply, real_inner_comm, Space.inner_cross_right_self]
  simp [h2]

/-- The derivative along a rotation of the product of a function of the speed and a function of the
velocity, at nonzero velocity. -/
lemma rotationDeriv_radial_mul (i : Fin 3) {φ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hφ : DifferentiableAt ℝ φ ‖v‖)
    (hp : DifferentiableAt ℝ p v) :
    rotationDeriv i (fun v => φ ‖v‖ * p v) v = φ ‖v‖ * rotationDeriv i p v := by
  have hn : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) v :=
    differentiableAt_id.norm ℝ hv
  have h1 := (hφ.hasFDerivAt.comp v hn.hasFDerivAt).mul hp.hasFDerivAt
  have h2 : fderiv ℝ (fun v => φ ‖v‖ * p v) v = _ := h1.fderiv
  rw [rotationDeriv, rotationDeriv, h2, ← rotationField_apply]
  simp [fderiv_norm_rotation i hv]

/-- The Lorentz operator acts on the dependence on the direction. A factor that depends on the speed
only is not changed. -/
lemma lorentzOperator_radial_mul (ν : ℝ → ℝ) {φ : ℝ → ℝ} (hφ : ∀ r, 0 < r → DifferentiableAt ℝ φ r)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : ContDiff ℝ 2 p) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) :
    lorentzOperator ν (fun v => φ ‖v‖ * p v) v = φ ‖v‖ * lorentzOperator ν p v := by
  have hd (i : Fin 3) : Differentiable ℝ (rotationDeriv i p) := by
    have h1 : Differentiable ℝ (fderiv ℝ p) :=
      (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    exact fun v => (h1 v).clm_apply (rotationField i).differentiableAt
  have h2 (i : Fin 3) : rotationDeriv i (rotationDeriv i fun v => φ ‖v‖ * p v) v =
      φ ‖v‖ * rotationDeriv i (rotationDeriv i p) v := by
    have heq : (rotationDeriv i fun v => φ ‖v‖ * p v) =ᶠ[𝓝 v]
        fun v => φ ‖v‖ * rotationDeriv i p v := by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact rotationDeriv_radial_mul i hw (hφ _ (norm_pos_iff.mpr hw))
        (hp.differentiable two_ne_zero w)
    rw [← rotationDeriv_radial_mul i hv (hφ _ (norm_pos_iff.mpr hv)) (hd i v), rotationDeriv,
      heq.fderiv_eq, rotationDeriv]
  rw [lorentzOperator, lorentzOperator, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum]
  ring

/-!

## B. Spherical harmonics

-/

/-- The second derivative along a rotation in terms of the first and second derivatives. -/
private lemma rotationDeriv_rotationDeriv (i : Fin 3) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : ContDiff ℝ 2 p) (v : EuclideanSpace ℝ (Fin 3)) :
    rotationDeriv i (rotationDeriv i p) v =
      fderiv ℝ (fderiv ℝ p) v (rotationField i v) (rotationField i v) +
        fderiv ℝ p v (rotationField i (rotationField i v)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ p) v :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  have h2 := h1.hasFDerivAt.clm_apply (rotationField i).hasFDerivAt
  have h3 : fderiv ℝ (rotationDeriv i p) v = _ := h2.fderiv
  rw [rotationDeriv, h3, ← rotationField_apply]
  simp [add_comm]

/-- The sum of the second derivatives along the rotations about the three axes is the angular part
of the Laplacian. -/
lemma sum_rotationDeriv_rotationDeriv {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : ContDiff ℝ 2 p)
    (v : EuclideanSpace ℝ (Fin 3)) : ∑ i, rotationDeriv i (rotationDeriv i p) v =
      ‖v‖ ^ 2 * Δ p v - fderiv ℝ (fderiv ℝ p) v v v - 2 * fderiv ℝ p v v := by
  set H := fderiv ℝ (fderiv ℝ p) v with hH
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1 with he
  have hsymm (x y : EuclideanSpace ℝ (Fin 3)) : H x y = H y x :=
    (hp.contDiffAt.isSymmSndFDerivAt (by simp)).eq x y
  have hlap : Δ p v = H (e 0) (e 0) + H (e 1) (e 1) + H (e 2) (e 2) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis p (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [Fin.sum_univ_three, iteratedFDeriv_two_apply, he, hH]
  have hv : v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := by
    apply Space.ext_three <;> simp [he]
  have hf0 : rotationField 0 v = v 1 • e 2 - v 2 • e 1 := by
    rw [rotationField_apply]
    apply Space.ext_three <;>
      simp only [he, Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp
  have hf1 : rotationField 1 v = v 2 • e 0 - v 0 • e 2 := by
    rw [rotationField_apply]
    apply Space.ext_three <;>
      simp only [he, Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp
  have hf2 : rotationField 2 v = v 0 • e 1 - v 1 • e 0 := by
    rw [rotationField_apply]
    apply Space.ext_three <;>
      simp only [he, Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp
  have hg : rotationField 0 (rotationField 0 v) + rotationField 1 (rotationField 1 v) +
      rotationField 2 (rotationField 2 v) = (-2 : ℝ) • v := by
    simp only [rotationField_apply]
    apply Space.ext_three <;>
      simp only [PiLp.add_apply, Space.cross_apply_zero, Space.cross_apply_one,
        Space.cross_apply_two] <;> simp <;> ring
  have hg' := congrArg (fderiv ℝ p v) hg
  simp only [map_add, map_smul, smul_eq_mul] at hg'
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Space.inner_eq_three]
    ring
  have hHv : H v v = v 0 ^ 2 * H (e 0) (e 0) + v 1 ^ 2 * H (e 1) (e 1) + v 2 ^ 2 * H (e 2) (e 2) +
      2 * (v 0 * v 1) * H (e 0) (e 1) + 2 * (v 0 * v 2) * H (e 0) (e 2) +
        2 * (v 1 * v 2) * H (e 1) (e 2) := by
    nth_rw 1 2 [hv]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hsymm (e 1) (e 0), hsymm (e 2) (e 0), hsymm (e 2) (e 1)]
    ring
  simp only [Fin.sum_univ_three, rotationDeriv_rotationDeriv _ hp, ← hH, hf0, hf1, hf2] at hg' ⊢
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hsymm (e 1) (e 0),
    hsymm (e 2) (e 0), hsymm (e 2) (e 1)]
  rw [hlap, hn, hHv]
  simp only [map_sub, map_smul, smul_eq_mul] at hg'
  linear_combination hg'

/-- Euler's relations for a homogeneous function of degree `ℓ`. -/
private lemma euler_relations {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : ContDiff ℝ 2 p) {ℓ : ℕ}
    (hom : ∀ (t : ℝ) v, p (t • v) = t ^ ℓ * p v) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ p v v = ℓ * p v ∧ fderiv ℝ (fderiv ℝ p) v v v = ℓ * (ℓ - 1) * p v := by
  have hd := hp.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ p) :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hray (t : ℝ) : HasDerivAt (fun t : ℝ => t • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h1 (t : ℝ) : fderiv ℝ p (t • v) v = ℓ * t ^ (ℓ - 1) * p v := by
    have h2 : HasDerivAt (fun t : ℝ => p (t • v)) (fderiv ℝ p (t • v) v) t :=
      (hd (t • v)).hasFDerivAt.comp_hasDerivAt t (hray t)
    rw [funext fun t => hom t v] at h2
    exact h2.unique ((hasDerivAt_pow ℓ t).mul_const (p v))
  have h4 : fderiv ℝ (fderiv ℝ p) v v v = ℓ * ((ℓ - 1 : ℕ) * p v) := by
    have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ p (t • v) v)
        (fderiv ℝ (fderiv ℝ p) ((1 : ℝ) • v) v v) 1 := by
      have h8 : HasDerivAt (fun t : ℝ => fderiv ℝ p (t • v))
          (fderiv ℝ (fderiv ℝ p) ((1 : ℝ) • v) v) 1 :=
        (hd2 ((1 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 1 (hray 1)
      simpa using h8.clm_apply (hasDerivAt_const (1 : ℝ) v)
    rw [funext h1, one_smul] at h5
    rw [h5.unique (((hasDerivAt_pow (ℓ - 1) (1 : ℝ)).const_mul (ℓ : ℝ)).mul_const (p v))]
    simp only [one_pow, mul_one]
    ring
  refine ⟨by simpa using h1 1, ?_⟩
  rw [h4]
  cases ℓ with
  | zero => simp
  | succ k =>
    push_cast
    simp only [add_sub_cancel_right]
    ring

/-- The product of a function of the speed and a solid spherical harmonic of degree `ℓ` is an
eigenfunction of the Lorentz operator at constant speed, with the eigenvalue `-ν ℓ (ℓ + 1) / 2`. -/
lemma lorentzOperator_harmonic (ν : ℝ → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ r, 0 < r → DifferentiableAt ℝ φ r) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : ContDiff ℝ 2 p) (hharm : Δ p = 0) {ℓ : ℕ} (hom : ∀ (t : ℝ) v, p (t • v) = t ^ ℓ * p v)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    lorentzOperator ν (fun v => φ ‖v‖ * p v) v =
      -(ν ‖v‖ * (ℓ * (ℓ + 1)) / 2) * (φ ‖v‖ * p v) := by
  obtain ⟨h1, h2⟩ := euler_relations hp hom v
  rw [lorentzOperator_radial_mul ν hφ hp hv, lorentzOperator, sum_rotationDeriv_rotationDeriv hp,
    hharm, h1, h2, Pi.zero_apply]
  ring

/-!

## C. The response to a force

-/

/-- The response to a force along the vector `a`. The source `φ(|v|) (a ⬝ v)` is balanced by
collisions for the function `-φ(|v|) (a ⬝ v) / ν(|v|)`. -/
lemma lorentzOperator_driven {ν φ : ℝ → ℝ} (hν : ∀ r, 0 < r → ν r ≠ 0)
    (hνd : ∀ r, 0 < r → DifferentiableAt ℝ ν r) (hφ : ∀ r, 0 < r → DifferentiableAt ℝ φ r)
    (a : EuclideanSpace ℝ (Fin 3)) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    lorentzOperator ν (fun v => -(φ ‖v‖ / ν ‖v‖) * ⟪a, v⟫_ℝ) v = φ ‖v‖ * ⟪a, v⟫_ℝ := by
  have hlin : ContDiff ℝ 2 fun v : EuclideanSpace ℝ (Fin 3) => ⟪a, v⟫_ℝ :=
    contDiff_const.inner ℝ contDiff_id
  have hdd (v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fderiv ℝ fun v : EuclideanSpace ℝ (Fin 3) => ⟪a, v⟫_ℝ) v = 0 := by
    have h1 : (fderiv ℝ fun v : EuclideanSpace ℝ (Fin 3) => ⟪a, v⟫_ℝ) = fun _ => innerSL ℝ a :=
      funext fun v => (innerSL ℝ a).fderiv
    rw [h1, fderiv_fun_const]
  have hharm : Δ (fun v : EuclideanSpace ℝ (Fin 3) => ⟪a, v⟫_ℝ) = 0 := by
    funext v
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [iteratedFDeriv_two_apply, hdd]
  have h := lorentzOperator_harmonic ν (φ := fun r => -(φ r / ν r)) (ℓ := 1)
    (fun r hr => ((hφ r hr).div (hνd r hr) (hν r hr)).neg) hlin hharm
    (fun t v => by rw [real_inner_smul_right, pow_one]) hv
  have hne := hν _ (norm_pos_iff.mpr hv)
  rw [h]
  field_simp
  push_cast
  ring

/-!

## D. Functions without derivatives along rotations

-/

/-- If the derivatives of a function along the rotations about the three axes vanish at the velocity
`x`, then its derivative vanishes in the directions perpendicular to `x`. -/
private lemma fderiv_eq_zero_of_inner_eq_zero {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x u : EuclideanSpace ℝ (Fin 3)} (h0 : ∀ i, rotationDeriv i h x = 0) (hx : x ≠ 0)
    (hu : ⟪x, u⟫_ℝ = 0) : fderiv ℝ h x u = 0 := by
  set c := (‖x‖ ^ 2)⁻¹ • (x ⨯ₑ₃ u) with hc
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : u = c 0 • rotationField 0 x + c 1 • rotationField 1 x + c 2 • rotationField 2 x := by
    have h2 : c ⨯ₑ₃ x = u := by
      rw [hc, Space.cross_smul_left, Space.cross_cross_eq, real_inner_self_eq_norm_sq,
        real_inner_comm, hu, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hx2, one_smul]
    rw [← h2]
    simp only [rotationField_apply]
    apply Space.ext_three <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, Space.cross_apply_zero, Space.cross_apply_one,
        Space.cross_apply_two] <;> simp <;> ring
  have h3 (i : Fin 3) : fderiv ℝ h x (rotationField i x) = 0 := h0 i
  rw [h1, map_add, map_add, map_smul, map_smul, map_smul, h3, h3, h3]
  simp

/-- A differentiable function without derivatives along the rotations about the three axes is
constant on the great circle through `v` and a perpendicular vector `u` of the same length. -/
private lemma eq_on_greatCircle {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : Differentiable ℝ h)
    (h0 : ∀ i v, rotationDeriv i h v = 0) {v u : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hu : ‖u‖ = ‖v‖) (huv : ⟪v, u⟫_ℝ = 0) (θ : ℝ) :
    h (Real.cos θ • v + Real.sin θ • u) = h v := by
  have hγ (θ : ℝ) : HasDerivAt (fun θ : ℝ => Real.cos θ • v + Real.sin θ • u)
      (-Real.sin θ • v + Real.cos θ • u) θ :=
    ((Real.hasDerivAt_cos θ).smul_const v).add ((Real.hasDerivAt_sin θ).smul_const u)
  have hne (θ : ℝ) : Real.cos θ • v + Real.sin θ • u ≠ 0 := by
    intro h1
    have h2 := congrArg (fun x => ‖x‖ ^ 2) h1
    simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, huv, hu,
      mul_pow, Real.norm_eq_abs, sq_abs, norm_zero] at h2
    have h3 : ‖v‖ ^ 2 = 0 := by linear_combination h2 - ‖v‖ ^ 2 * Real.sin_sq_add_cos_sq θ
    exact norm_ne_zero_iff.mpr hv (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have hd' (θ : ℝ) : HasDerivAt (fun θ : ℝ => h (Real.cos θ • v + Real.sin θ • u)) 0 θ := by
    have h1 := (hd (Real.cos θ • v + Real.sin θ • u)).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
    refine h1.congr_deriv (fderiv_eq_zero_of_inner_eq_zero (fun i => h0 i _) (hne θ) ?_)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v u, huv, hu]
    ring
  have h1 := is_const_of_deriv_eq_zero (fun θ => (hd' θ).differentiableAt)
    (fun θ => (hd' θ).deriv) θ 0
  simpa using h1

/-- For every nonzero vector in three-dimensional space there is a nonzero perpendicular vector. -/
private lemma exists_ne_zero_inner_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ∃ b : EuclideanSpace ℝ (Fin 3), b ≠ 0 ∧ ⟪v, b⟫_ℝ = 0 := by
  by_contra! hcon
  have e0 : (!₂[v 1, -v 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    by_contra hne
    exact hcon _ hne (by rw [Space.inner_eq_three]; simp; ring)
  have e1 : (!₂[0, v 2, -v 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    by_contra hne
    exact hcon _ hne (by rw [Space.inner_eq_three]; simp; ring)
  have a0 := congrFun (congrArg WithLp.ofLp e0) 1
  have a1 := congrFun (congrArg WithLp.ofLp e0) 0
  have a2 := congrFun (congrArg WithLp.ofLp e1) 1
  simp at a0 a1 a2
  exact hv (Space.ext_three a0 a1 a2)

/-- If `y` is perpendicular to `v`, it is a multiple of a vector `u` that is perpendicular to `v`
and has the same length as `v`. -/
private lemma exists_eq_smul_of_inner_eq_zero {v y : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hvy : ⟪v, y⟫_ℝ = 0) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (s : ℝ), ‖u‖ = ‖v‖ ∧ ⟪v, u⟫_ℝ = 0 ∧ y = s • u := by
  have hscale {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) (hvb : ⟪v, b⟫_ℝ = 0) :
      ‖(‖v‖ / ‖b‖) • b‖ = ‖v‖ ∧ ⟪v, (‖v‖ / ‖b‖) • b⟫_ℝ = 0 := by
    refine ⟨?_, by rw [real_inner_smul_right, hvb, mul_zero]⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)]
  by_cases hy0 : y = 0
  · obtain ⟨b, hb, hvb⟩ := exists_ne_zero_inner_eq_zero hv
    exact ⟨_, 0, (hscale hb hvb).1, (hscale hb hvb).2, by simp [hy0]⟩
  · refine ⟨_, ‖y‖ / ‖v‖, (hscale hy0 hvy).1, (hscale hy0 hvy).2, ?_⟩
    rw [smul_smul, div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hv),
      div_self (norm_ne_zero_iff.mpr hy0), one_smul]

/-- Two vectors of equal length lie on a great circle. -/
private lemma exists_greatCircle {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hvw : ‖v‖ = ‖w‖) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ), ‖u‖ = ‖v‖ ∧ ⟪v, u⟫_ℝ = 0 ∧
      w = Real.cos θ • v + Real.sin θ • u := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  -- The component of `w` perpendicular to `v`.
  set c := ⟪v, w⟫_ℝ / ‖v‖ ^ 2 with hc
  have hvy : ⟪v, w - c • v⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc,
      div_mul_cancel₀ _ hv2, sub_self]
  obtain ⟨u, s, hu, huv, hs⟩ := exists_eq_smul_of_inner_eq_zero hv hvy
  have hw : w = c • v + s • u := by rw [← hs, add_sub_cancel]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = (c ^ 2 + s ^ 2) * ‖v‖ ^ 2 := by
      conv_lhs => rw [hw]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, huv,
        hu, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [← hvw] at h1
    exact mul_right_cancel₀ hv2 (by rw [← h1, one_mul])
  -- The angle is the argument of `c + i s`.
  have hθ1 : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  have hne : (⟨c, s⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ1]; exact one_ne_zero)
  refine ⟨u, Complex.arg ⟨c, s⟩, hu, huv, ?_⟩
  rw [Complex.cos_arg hne, Complex.sin_arg, hθ1, div_one, div_one]
  exact hw

/-- A differentiable function without derivatives along the rotations about the three axes has the
same value at velocities of equal length. -/
lemma eq_of_rotationDeriv_eq_zero {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : Differentiable ℝ h)
    (h0 : ∀ i v, rotationDeriv i h v = 0) {v w : EuclideanSpace ℝ (Fin 3)} (hvw : ‖v‖ = ‖w‖) :
    h v = h w := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, eq_comm, norm_eq_zero] at hvw
    rw [hvw]
  obtain ⟨u, θ, hu, huv, rfl⟩ := exists_greatCircle hv hvw
  exact (eq_on_greatCircle hd h0 hv hu huv θ).symm

/-!

## E. The kernel

-/

/-- The integral of the derivative along a rotation vanishes for a function with compact
support. -/
private lemma integral_rotationDeriv (i : Fin 3) {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) : ∫ v, rotationDeriv i F v = 0 := by
  have hterm {a b : Fin 3} (hab : a ≠ b) :
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) =>
        v a * fderiv ℝ F v (EuclideanSpace.single b 1)) ∧
      ∫ v : EuclideanSpace ℝ (Fin 3), v a * fderiv ℝ F v (EuclideanSpace.single b 1) = 0 := by
    have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v a := by fun_prop
    have hd (v : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v a) v (EuclideanSpace.single b 1) = 0 := by
      have h1 := (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv (x := v)
      have h2 : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v a) v = EuclideanSpace.proj a := h1
      rw [h2]
      simp [hab]
    have hF' : Continuous fun v => fderiv ℝ F v (EuclideanSpace.single b 1) :=
      (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hc' : HasCompactSupport fun v => fderiv ℝ F v (EuclideanSpace.single b 1) :=
      hc.fderiv_apply (𝕜 := ℝ) _
    have h1 : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
        v a * fderiv ℝ F v (EuclideanSpace.single b 1) :=
      (hcoord.mul hF').integrable_of_hasCompactSupport hc'.mul_left
    refine ⟨h1, ?_⟩
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by simp [hd]) h1
      ((hcoord.mul hF.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun _ _ => by fun_prop) (fun v _ => hF.differentiable one_ne_zero v)]
    simp [hd]
  have hsplit (a b : Fin 3) (hab : a ≠ b)
      (h : ∀ v : EuclideanSpace ℝ (Fin 3), EuclideanSpace.single i 1 ⨯ₑ₃ v =
        v a • EuclideanSpace.single b 1 - v b • EuclideanSpace.single a 1) :
      ∫ v, rotationDeriv i F v = 0 := by
    simp only [rotationDeriv, h, map_sub, map_smul, smul_eq_mul]
    rw [integral_sub (hterm hab).1 (hterm hab.symm).1, (hterm hab).2, (hterm hab.symm).2, sub_zero]
  fin_cases i
  · refine hsplit 1 2 (by decide) fun v => ?_
    apply Space.ext_three <;>
      simp only [Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp
  · refine hsplit 2 0 (by decide) fun v => ?_
    apply Space.ext_three <;>
      simp only [Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp
  · refine hsplit 0 1 (by decide) fun v => ?_
    apply Space.ext_three <;>
      simp only [Space.cross_apply_zero, Space.cross_apply_one, Space.cross_apply_two] <;> simp

/-- A differentiable function of the speed has no derivative along rotations. -/
lemma rotationDeriv_radial (i : Fin 3) {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : Differentiable ℝ h)
    {φ : ℝ → ℝ} (hφ : ∀ v, h v = φ ‖v‖) (v : EuclideanSpace ℝ (Fin 3)) :
    rotationDeriv i h v = 0 := by
  set b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1 with hb
  have hb1 : ‖b‖ = 1 := by simp [hb]
  have hγ : HasDerivAt (fun θ => Space.rotation b θ v) (b ⨯ₑ₃ v) 0 := by
    have h1 := (((Real.hasDerivAt_cos 0).smul_const (v - ⟪b, v⟫_ℝ • b)).const_add
      (⟪b, v⟫_ℝ • b)).add ((Real.hasDerivAt_sin 0).smul_const (b ⨯ₑ₃ v))
    refine h1.congr_deriv ?_
    simp
  have h0 : Space.rotation b 0 v = v := by simp [Space.rotation]
  have h2 : HasDerivAt (fun θ => h (Space.rotation b θ v)) (fderiv ℝ h v (b ⨯ₑ₃ v)) 0 := by
    have h3 := (hd (Space.rotation b 0 v)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h0] at h3
    exact h3
  have h4 : (fun θ => h (Space.rotation b θ v)) = fun _ => h v := by
    funext θ
    rw [hφ, hφ, Space.norm_rotation hb1]
  rw [h4] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- The product rule for the derivative along a rotation. -/
private lemma rotationDeriv_mul (i : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    rotationDeriv i (fun v => f v * g v) v =
      f v * rotationDeriv i g v + g v * rotationDeriv i f v := by
  have h1 : fderiv ℝ (fun v => f v * g v) v = _ := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [rotationDeriv, h1]
  rfl

/-- For every velocity `v` there is a smooth nonnegative function of the speed with compact support
that is positive at `v`. -/
private lemma exists_radial_cutoff (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ w, 0 ≤ χ w) ∧
      χ v ≠ 0 ∧ ∀ i w, rotationDeriv i χ w = 0 := by
  have hχc : ContDiff ℝ 2 fun w : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (‖v‖ ^ 2 + 1 - ‖w‖ ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  refine ⟨_, hχc, ?_, fun w => Real.smoothTransition.nonneg _,
    by simp [Real.smoothTransition.one], fun i => rotationDeriv_radial i
      (hχc.differentiable two_ne_zero)
        (φ := fun r => Real.smoothTransition (‖v‖ ^ 2 + 1 - r ^ 2)) fun _ => rfl⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖v‖ + 1)) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  refine hw (Real.smoothTransition.zero_of_nonpos ?_)
  nlinarith [norm_nonneg v, norm_nonneg w]

/-- If the Laplacian of a function on the spheres of constant speed vanishes, then so do its
derivatives along the rotations. The proof multiplies the Laplacian with the function and with a
cutoff in the speed and integrates by parts. -/
private lemma rotationDeriv_eq_zero_of_sum_eq_zero {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiff ℝ 2 h) (hsum : ∀ v, ∑ i, rotationDeriv i (rotationDeriv i h) v = 0)
    (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) : rotationDeriv i h v = 0 := by
  by_contra hne
  have hR1 (j : Fin 3) : ContDiff ℝ 1 (rotationDeriv j h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply (rotationField j).contDiff
  have hR2 (j : Fin 3) : Continuous (rotationDeriv j (rotationDeriv j h)) :=
    ((hR1 j).continuous_fderiv one_ne_zero).clm_apply (rotationField j).continuous
  obtain ⟨χ, hχc, hχs, hχ0, hχv, hχR⟩ := exists_radial_cutoff v
  have hprod (j : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) :
      rotationDeriv j (fun w => χ w * (h w * rotationDeriv j h w)) w =
        χ w * rotationDeriv j h w ^ 2 + χ w * h w * rotationDeriv j (rotationDeriv j h) w := by
    have hd := hh.differentiable two_ne_zero w
    have hd' := (hR1 j).differentiable one_ne_zero w
    rw [rotationDeriv_mul j (hχc.differentiable two_ne_zero w) (hd.fun_mul hd'),
      rotationDeriv_mul j hd hd', hχR]
    ring
  have hi (j : Fin 3) :
      Integrable (rotationDeriv j fun w => χ w * (h w * rotationDeriv j h w)) := by
    rw [funext (hprod j)]
    exact (((hχc.continuous.mul ((hR1 j).continuous.pow 2)).integrable_of_hasCompactSupport
      hχs.mul_right)).add (((hχc.continuous.mul hh.continuous).mul
        (hR2 j)).integrable_of_hasCompactSupport (hχs.mul_right.mul_right))
  have htot : ∫ w, χ w * ∑ j, rotationDeriv j h w ^ 2 = 0 := by
    have h1 := integral_finsetSum Finset.univ fun j _ => hi j
    rw [Finset.sum_eq_zero fun j _ => integral_rotationDeriv j
      ((hχc.of_le one_le_two).mul ((hh.of_le one_le_two).mul (hR1 j))) hχs.mul_right] at h1
    rw [← h1]
    congr 1
    funext w
    simp only [hprod, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
  have hcont : Continuous fun w => χ w * ∑ j, rotationDeriv j h w ^ 2 :=
    hχc.continuous.mul (continuous_finsetSum _ fun j _ => (hR1 j).continuous.pow 2)
  refine (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hχs.mul_right
    (fun w => mul_nonneg (hχ0 w) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    (x := v) (mul_ne_zero hχv ?_)).ne' htot
  refine (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩).ne'
  positivity

/-- If the deflection frequency is positive, then the functions in the kernel of the Lorentz
operator that are twice continuously differentiable are those of the speed alone. -/
lemma lorentzOperator_eq_zero_iff {ν : ℝ → ℝ} (hν : ∀ r, 0 < r → 0 < ν r)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ 2 h) :
    (∀ v, lorentzOperator ν h v = 0) ↔ ∃ φ : ℝ → ℝ, ∀ v, h v = φ ‖v‖ := by
  have hd := hh.differentiable two_ne_zero
  constructor
  · intro h0
    have hsum (v : EuclideanSpace ℝ (Fin 3)) : ∑ i, rotationDeriv i (rotationDeriv i h) v = 0 := by
      rcases eq_or_ne v 0 with rfl | hv
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [rotationDeriv, ← rotationField_apply, map_zero, map_zero]
      · exact (mul_eq_zero.mp (h0 v)).resolve_left
          (mul_pos one_half_pos (hν _ (norm_pos_iff.mpr hv))).ne'
    refine ⟨fun r => h (r • EuclideanSpace.single 0 1), fun v => ?_⟩
    refine eq_of_rotationDeriv_eq_zero hd (rotationDeriv_eq_zero_of_sum_eq_zero hh hsum) ?_
    rw [norm_smul, norm_norm]
    simp
  · rintro ⟨φ, hφ⟩ v
    have h1 (i : Fin 3) : rotationDeriv i h = fun _ => 0 :=
      funext fun v => rotationDeriv_radial i hd hφ v
    rw [lorentzOperator, Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [h1 i, rotationDeriv, fderiv_fun_const]
    simp

end Plasma
