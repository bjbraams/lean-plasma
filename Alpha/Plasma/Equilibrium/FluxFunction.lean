/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Alpha.Mathematics.ForMathlib.FunctionalDependence
/-!

# Pressure and toroidal field function of an axisymmetric equilibrium

In axisymmetric equilibrium the pressure and `R B_φ` depend only on the poloidal flux.

## i. Overview

Let `B = (∇ψ ⨯ e_φ + F e_φ) / R` be an axisymmetric magnetic field in static equilibrium with an
axisymmetric pressure `p`. The component of the force balance along the field and the toroidal
component of the force balance are

`∂_R ψ ∂_Z p = ∂_Z ψ ∂_R p`, `∂_R ψ ∂_Z F = ∂_Z ψ ∂_R F`.

The gradients of `p` and `F` are therefore parallel to the gradient of `ψ`. Near a point with
`∇ψ ≠ 0` both are differentiable functions of `ψ`, as the Grad–Shafranov equation assumes. They are
constant on every connected part of a level set of `ψ` on which `∇ψ ≠ 0`. Different components of a
level set can have different values.

## ii. Key results

- `Plasma.IsAxisymmetricField.brackets_eq_zero` : The two components of the force balance.
- `Plasma.IsAxisymmetricField.IsEquilibriumOn` : An axisymmetric static equilibrium in a region.
- `Plasma.IsAxisymmetricField.exists_profiles` : The profiles `p(ψ)` and `F(ψ)` near a point.
- `Plasma.IsAxisymmetricField.eq_on_levelSet` : The values on a connected level set.

## iii. Table of contents

- A. The components of the force balance
- B. The profiles

## iv. References

* V. D. Shafranov, Plasma equilibrium in a magnetic field. [ref: shafranov_1966]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Electromagnetism FluidDynamics InnerProductSpace Matrix Space Filter Topology

namespace IsAxisymmetricField

variable {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F q : ℝ → ℝ → ℝ} {p : Space → ℝ} {𝓕 : FreeSpace}

/-!

## A. The components of the force balance

-/

/-- In a static equilibrium the gradients of the pressure `q(R, Z)` and of the toroidal field
function `F(R, Z)` are parallel to the gradient of the flux function. -/
lemma brackets_eq_zero {R φ Z : ℝ} (h : IsAxisymmetricField B ψ F) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hF : DifferentiableAt ℝ (fun r => F r Z) R)
    (hp : DifferentiableAt ℝ p (cylindricalPoint R φ Z))
    (hpq : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = q R Z)
    (hbal : (∇ ⨯ B) (cylindricalPoint R φ Z) ⨯ₑ₃ B (cylindricalPoint R φ Z) =
      𝓕.μ₀ • (∇ p) (cylindricalPoint R φ Z)) :
    deriv (fun r => ψ r Z) R * deriv (q R) Z = deriv (ψ R) Z * deriv (fun r => q r Z) R ∧
      deriv (fun r => ψ r Z) R * deriv (F R) Z = deriv (ψ R) Z * deriv (fun r => F r Z) R := by
  have hμ := 𝓕.μ₀_ne_zero
  have h0 := Real.sin_sq_add_cos_sq φ
  have hgrad : (∇ p) (cylindricalPoint R φ Z) =
      deriv (fun r => q r Z) R • radialUnit φ + deriv (q R) Z • axialUnit := by
    have e1 : (fun r => p (cylindricalPoint r φ Z)) =ᶠ[𝓝 R] fun r => q r Z :=
      (lt_mem_nhds hR).mono fun r hr => hpq r φ Z hr
    have e2 : (fun z => p (cylindricalPoint R φ z)) = q R := funext fun z => hpq R φ z hR
    have e3 : (fun φ => p (cylindricalPoint R φ Z)) = fun _ => q R Z :=
      funext fun φ => hpq R φ Z hR
    rw [grad_cylindrical hR.ne' hp, e1.deriv_eq, e2, e3]
    simp
  constructor
  · have h1 : ⟪𝓕.μ₀ • (∇ p) (cylindricalPoint R φ Z), B (cylindricalPoint R φ Z)⟫_ℝ = 0 := by
      rw [← hbal, inner_cross_right_self]
    rw [real_inner_smul_left, mul_eq_zero, or_iff_right hμ, hgrad, h R φ Z hR] at h1
    simp only [inner_eq_three, radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] at h1
    have hR' := hR.ne'
    field_simp at h1
    linear_combination h1 + deriv (ψ R) Z * deriv (fun r => q r Z) R * h0
  · have h1 := congrArg (fun v => ⟪v, azimuthalUnit φ⟫_ℝ) hbal
    simp only [h.curl_eq hR hB hF, h R φ Z hR, hgrad, inner_eq_three, cross_apply_zero,
      cross_apply_one, cross_apply_two] at h1
    simp only [radialUnit, azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val] at h1
    have hR' := hR.ne'
    field_simp at h1
    linear_combination h1 - (deriv (fun r => ψ r Z) R * deriv (F R) Z -
      deriv (ψ R) Z * deriv (fun r => F r Z) R) * h0

/-!

## B. The profiles

-/

/-- Two linear forms on the plane with zero determinant are proportional. -/
private lemma exists_eq_smul {L M : ℝ × ℝ →L[ℝ] ℝ} (hL : L ≠ 0)
    (h : L (1, 0) * M (0, 1) = L (0, 1) * M (1, 0)) : ∃ c : ℝ, M = c • L := by
  have hsplit (K : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : K w = w.1 * K (1, 0) + w.2 * K (0, 1) := by
    have e : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
  by_cases h1 : L (1, 0) = 0
  · have h2 : L (0, 1) ≠ 0 := fun h2 => hL (ContinuousLinearMap.ext fun w => by
      rw [hsplit, h1, h2]; simp)
    refine ⟨M (0, 1) / L (0, 1), ContinuousLinearMap.ext fun w => ?_⟩
    have h3 : M (1, 0) = 0 := by
      rw [h1, zero_mul, eq_comm, mul_eq_zero] at h
      exact h.resolve_left h2
    rw [_root_.smul_apply, hsplit M w, hsplit L w, h1, h3, smul_eq_mul]
    field_simp
    ring
  · refine ⟨M (1, 0) / L (1, 0), ContinuousLinearMap.ext fun w => ?_⟩
    rw [_root_.smul_apply, hsplit M w, hsplit L w, smul_eq_mul]
    field_simp
    linear_combination w.2 * h

/-- The region of space that the set `U` of the half plane of `(R, Z)` sweeps out by rotation. -/
def rotationRegion (U : Set (ℝ × ℝ)) : Set Space := {x | (√(x 0 ^ 2 + x 1 ^ 2), x 2) ∈ U}

/-- The point with the cylindrical coordinates `R ≥ 0`, `φ` and `Z` is in the region if `(R, Z)` is
in
`U`. -/
lemma cylindricalPoint_mem_rotationRegion {U : Set (ℝ × ℝ)} {R φ Z : ℝ} (hR : 0 ≤ R) :
    cylindricalPoint R φ Z ∈ rotationRegion U ↔ (R, Z) ∈ U := by
  have h1 : cylindricalPoint R φ Z 0 ^ 2 + cylindricalPoint R φ Z 1 ^ 2 = R ^ 2 := by
    have h0 := Real.sin_sq_add_cos_sq φ
    simp [cylindricalPoint, basis_apply]
    linear_combination R ^ 2 * h0
  have h2 : cylindricalPoint R φ Z 2 = Z := by simp [cylindricalPoint, basis_apply]
  rw [rotationRegion, Set.mem_ofPred_eq, h1, h2, Real.sqrt_sq hR]

/-- An axisymmetric static equilibrium in the region that an open set `U` of the half plane `R > 0`
sweeps out by rotation. The flux function `ψ`, the pressure `q(R, Z)` and the toroidal field
function
`F(R, Z)` need to be regular in `U` only, so that the current density may have a jump at the edge of
the plasma. -/
structure IsEquilibriumOn (𝓕 : FreeSpace) (B J : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ)
    (ψ F q : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The set `U` lies in the half-plane `R > 0`. -/
  radius_pos : ∀ x ∈ U, 0 < x.1
  /-- The fields and the pressure are a static equilibrium in the region of rotation of `U`. -/
  equilibrium : IsStaticEquilibriumOn 𝓕 B J p (rotationRegion U)
  /-- The magnetic field is axisymmetric with the flux function `ψ` and the toroidal field function
  `F`. -/
  field : IsAxisymmetricField B ψ F
  /-- The pressure is the function `q(R, Z)` in cylindrical coordinates. -/
  pressure : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = q R Z
  /-- The flux function is continuously differentiable in `U`. -/
  contDiffOn_flux : ContDiffOn ℝ 1 (Function.uncurry ψ) U
  /-- The toroidal field function is differentiable in `U`. -/
  differentiableOn_toroidal : DifferentiableOn ℝ (Function.uncurry F) U
  /-- The pressure `q(R, Z)` is differentiable in `U`. -/
  differentiableOn_pressure : DifferentiableOn ℝ (Function.uncurry q) U

variable {U : Set (ℝ × ℝ)} {𝓕 : FreeSpace} {J : Space → EuclideanSpace ℝ (Fin 3)}

/-- The partial derivatives of a function of two variables that is differentiable at a point. -/
private lemma hasDerivAt_partials {f : ℝ → ℝ → ℝ} {R Z : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (R, Z)) :
    HasDerivAt (fun r => f r Z) (fderiv ℝ (Function.uncurry f) (R, Z) (1, 0)) R ∧
      HasDerivAt (f R) (fderiv ℝ (Function.uncurry f) (R, Z) (0, 1)) Z :=
  ⟨hf.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, Z)) R
      ((hasDerivAt_id R).prodMk (hasDerivAt_const R Z)),
    hf.hasFDerivAt.comp_hasDerivAt (f := fun z => (R, z)) Z
      ((hasDerivAt_const Z R).prodMk (hasDerivAt_id Z))⟩

/-- The derivatives of the pressure and of the toroidal field function are multiples of that of the
flux function near a point of an equilibrium with `∇ψ ≠ 0`. -/
private lemma eventually_exists_eq_smul (h : IsEquilibriumOn 𝓕 B J p ψ F q U)
    {x : ℝ × ℝ} (hx : x ∈ U) (hreg : fderiv ℝ (Function.uncurry ψ) x ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      (∃ c : ℝ, fderiv ℝ (Function.uncurry q) y = c • fderiv ℝ (Function.uncurry ψ) y) ∧
        ∃ c : ℝ, fderiv ℝ (Function.uncurry F) y = c • fderiv ℝ (Function.uncurry ψ) y := by
  have hψ (y : ℝ × ℝ) (hy : y ∈ U) : ContDiffAt ℝ 1 (Function.uncurry ψ) y :=
    h.contDiffOn_flux.contDiffAt (h.isOpen.mem_nhds hy)
  have hc : ContinuousAt (fderiv ℝ (Function.uncurry ψ)) x :=
    ((hψ x hx).fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [h.isOpen.mem_nhds hx, hc.eventually_ne hreg] with ⟨R, Z⟩ hy hne
  have hU := h.isOpen.mem_nhds hy
  have hR := h.radius_pos _ hy
  have hΩ : cylindricalPoint R 0 Z ∈ rotationRegion U :=
    (cylindricalPoint_mem_rotationRegion hR.le).mpr hy
  obtain ⟨ψ₁, ψ₂⟩ := hasDerivAt_partials ((hψ _ hy).differentiableAt one_ne_zero)
  obtain ⟨F₁, F₂⟩ := hasDerivAt_partials (h.differentiableOn_toroidal.differentiableAt hU)
  obtain ⟨q₁, q₂⟩ := hasDerivAt_partials (h.differentiableOn_pressure.differentiableAt hU)
  have h1 := h.field.brackets_eq_zero (𝓕 := 𝓕) hR
    (h.equilibrium.differentiable_magneticField _) F₁.differentiableAt
    (h.equilibrium.differentiableAt_pressure _ hΩ) h.pressure (h.equilibrium.curl_cross_eq hΩ)
  rw [ψ₁.deriv, ψ₂.deriv, F₁.deriv, F₂.deriv, q₁.deriv, q₂.deriv] at h1
  exact ⟨exists_eq_smul hne h1.1, exists_eq_smul hne h1.2⟩

/-- Near a point of an equilibrium with `∇ψ ≠ 0` the pressure and the toroidal field function are
functions `P` and `G` of the flux function. These functions are differentiable at the value of the
flux function at this point. -/
lemma exists_profiles (h : IsEquilibriumOn 𝓕 B J p ψ F q U) {x : ℝ × ℝ} (hx : x ∈ U)
    (hreg : fderiv ℝ (Function.uncurry ψ) x ≠ 0) :
    ∃ P G : ℝ → ℝ, (∀ᶠ y in 𝓝 x, q y.1 y.2 = P (ψ y.1 y.2)) ∧
      (∀ᶠ y in 𝓝 x, F y.1 y.2 = G (ψ y.1 y.2)) ∧ DifferentiableAt ℝ P (ψ x.1 x.2) ∧
        DifferentiableAt ℝ G (ψ x.1 x.2) := by
  have hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) x :=
    h.contDiffOn_flux.contDiffAt (h.isOpen.mem_nhds hx)
  have hU := h.isOpen.eventually_mem hx
  have hev := eventually_exists_eq_smul h hx hreg
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hev.self_of_nhds
  obtain ⟨P, hP, hP'⟩ := exists_eventually_eq_comp_of_fderiv_eq_smul hψ hreg
    (hU.mono fun y hy => h.differentiableOn_pressure.differentiableAt (h.isOpen.mem_nhds hy))
    (hev.mono fun _ h => h.1) hc
  obtain ⟨G, hG, hG'⟩ := exists_eventually_eq_comp_of_fderiv_eq_smul hψ hreg
    (hU.mono fun y hy => h.differentiableOn_toroidal.differentiableAt (h.isOpen.mem_nhds hy))
    (hev.mono fun _ h => h.2) hd
  exact ⟨P, G, hP, hG, hP'.differentiableAt, hG'.differentiableAt⟩

/-- The pressure and the toroidal field function of an equilibrium are constant on every
preconnected set `S` on which the flux function has a constant value and its gradient does not
vanish. -/
lemma eq_on_levelSet (h : IsEquilibriumOn 𝓕 B J p ψ F q U) {S : Set (ℝ × ℝ)}
    (hSU : S ⊆ U) (hS : IsPreconnected S) {a : ℝ} (ha : ∀ x ∈ S, ψ x.1 x.2 = a)
    (hreg : ∀ x ∈ S, fderiv ℝ (Function.uncurry ψ) x ≠ 0) {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    q x.1 x.2 = q y.1 y.2 ∧ F x.1 x.2 = F y.1 y.2 := by
  have hψ : ∀ x ∈ S, ContDiffAt ℝ 1 (Function.uncurry ψ) x := fun x hx =>
    h.contDiffOn_flux.contDiffAt (h.isOpen.mem_nhds (hSU hx))
  have hev := fun x hx => eventually_exists_eq_smul h (hSU hx) (hreg x hx)
  exact ⟨hS.eq_of_fderiv_eq_smul (g := Function.uncurry q) ha hψ hreg
      (fun x hx => (h.isOpen.eventually_mem (hSU hx)).mono fun y hy =>
        h.differentiableOn_pressure.differentiableAt (h.isOpen.mem_nhds hy))
      (fun x hx => (hev x hx).mono fun _ h => h.1) hx hy,
    hS.eq_of_fderiv_eq_smul (g := Function.uncurry F) ha hψ hreg
      (fun x hx => (h.isOpen.eventually_mem (hSU hx)).mono fun y hy =>
        h.differentiableOn_toroidal.differentiableAt (h.isOpen.mem_nhds hy))
      (fun x hx => (hev x hx).mono fun _ h => h.2) hx hy⟩

end IsAxisymmetricField

end Plasma
