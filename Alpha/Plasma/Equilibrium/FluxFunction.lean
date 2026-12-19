/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Alpha.Mathematics.ForMathlib.FunctionalDependence
import Alpha.Mathematics.ForMathlib.MixedPartials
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

open InnerProductSpace Matrix Space Filter Topology

namespace IsAxisymmetricField

variable {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F q : ℝ → ℝ → ℝ} {p : Space → ℝ} {μ₀ : ℝ}

/-!

## A. The components of the force balance

-/

/-- In a static equilibrium the gradients of the pressure `q(R, Z)` and of the toroidal field
function `F(R, Z)` are parallel to the gradient of the flux function. -/
lemma brackets_eq_zero {R φ Z : ℝ} (h : IsAxisymmetricField B ψ F) (hμ : μ₀ ≠ 0) (hR : 0 < R)
    (hB : DifferentiableAt ℝ B (cylindricalPoint R φ Z))
    (hF : DifferentiableAt ℝ (fun r => F r Z) R)
    (hp : DifferentiableAt ℝ p (cylindricalPoint R φ Z))
    (hpq : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = q R Z)
    (hbal : (∇ ⨯ B) (cylindricalPoint R φ Z) ⨯ₑ₃ B (cylindricalPoint R φ Z) =
      μ₀ • (∇ p) (cylindricalPoint R φ Z)) :
    deriv (fun r => ψ r Z) R * deriv (q R) Z = deriv (ψ R) Z * deriv (fun r => q r Z) R ∧
      deriv (fun r => ψ r Z) R * deriv (F R) Z = deriv (ψ R) Z * deriv (fun r => F r Z) R := by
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
  · have h1 : ⟪μ₀ • (∇ p) (cylindricalPoint R φ Z), B (cylindricalPoint R φ Z)⟫_ℝ = 0 := by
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

/-- The conditions for an axisymmetric equilibrium on an open set `U` of the half plane `R > 0`.
The flux function has continuous second derivatives, and the pressure `q(R, Z)` and the toroidal
field function `F(R, Z)` are differentiable. -/
structure IsEquilibriumOn (μ₀ : ℝ) (B : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ)
    (ψ F q : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The set `U` lies in the half-plane `R > 0`. -/
  radius_pos : ∀ x ∈ U, 0 < x.1
  /-- The magnetic field is axisymmetric with the flux function `ψ` and the toroidal field function
  `F`. -/
  field : IsAxisymmetricField B ψ F
  /-- The pressure is the function `q(R, Z)` in cylindrical coordinates. -/
  pressure : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = q R Z
  /-- The flux function is twice continuously differentiable. -/
  contDiff_flux : ContDiff ℝ 2 (Function.uncurry ψ)
  /-- The toroidal field function is differentiable. -/
  differentiable_toroidal : Differentiable ℝ (Function.uncurry F)
  /-- The pressure `q(R, Z)` is differentiable. -/
  differentiable_pressure : Differentiable ℝ (Function.uncurry q)
  /-- The magnetic field is differentiable at the points of `U` in the plane `φ = 0`. -/
  differentiableAt_field : ∀ x ∈ U, DifferentiableAt ℝ B (cylindricalPoint x.1 0 x.2)
  /-- The pressure is differentiable at the points of `U` in the plane `φ = 0`. -/
  differentiableAt_pressure : ∀ x ∈ U, DifferentiableAt ℝ p (cylindricalPoint x.1 0 x.2)
  /-- The force balance `(∇ ⨯ B) ⨯ B = μ₀ ∇p` at the points of `U` in the plane `φ = 0`. -/
  balance : ∀ x ∈ U, (∇ ⨯ B) (cylindricalPoint x.1 0 x.2) ⨯ₑ₃ B (cylindricalPoint x.1 0 x.2) =
    μ₀ • (∇ p) (cylindricalPoint x.1 0 x.2)

variable {U : Set (ℝ × ℝ)}

/-- The derivatives of the pressure and of the toroidal field function are multiples of that of the
flux function near a point of an equilibrium with `∇ψ ≠ 0`. -/
private lemma eventually_exists_eq_smul (h : IsEquilibriumOn μ₀ B p ψ F q U) (hμ : μ₀ ≠ 0)
    {x : ℝ × ℝ} (hx : x ∈ U) (hreg : fderiv ℝ (Function.uncurry ψ) x ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      (∃ c : ℝ, fderiv ℝ (Function.uncurry q) y = c • fderiv ℝ (Function.uncurry ψ) y) ∧
        ∃ c : ℝ, fderiv ℝ (Function.uncurry F) y = c • fderiv ℝ (Function.uncurry ψ) y := by
  have hc : Continuous (fderiv ℝ (Function.uncurry ψ)) :=
    h.contDiff_flux.continuous_fderiv two_ne_zero
  have hψ := h.contDiff_flux.differentiable two_ne_zero
  filter_upwards [h.isOpen.mem_nhds hx, hc.continuousAt.eventually_ne hreg] with ⟨R, Z⟩ hy hne
  have h1 := h.field.brackets_eq_zero hμ (h.radius_pos _ hy) (h.differentiableAt_field _ hy)
    (hasDerivAt_fst_of_uncurry h.differentiable_toroidal R Z).differentiableAt
    (h.differentiableAt_pressure _ hy) h.pressure (h.balance _ hy)
  rw [(hasDerivAt_fst_of_uncurry hψ R Z).deriv, (hasDerivAt_snd_of_uncurry hψ R Z).deriv,
    (hasDerivAt_fst_of_uncurry h.differentiable_toroidal R Z).deriv,
    (hasDerivAt_snd_of_uncurry h.differentiable_toroidal R Z).deriv,
    (hasDerivAt_fst_of_uncurry h.differentiable_pressure R Z).deriv,
    (hasDerivAt_snd_of_uncurry h.differentiable_pressure R Z).deriv] at h1
  exact ⟨exists_eq_smul hne h1.1, exists_eq_smul hne h1.2⟩

/-- Near a point of an equilibrium with `∇ψ ≠ 0` the pressure and the toroidal field function are
functions `P` and `G` of the flux function. These functions are differentiable at the value of the
flux function at this point. -/
lemma exists_profiles (h : IsEquilibriumOn μ₀ B p ψ F q U) (hμ : μ₀ ≠ 0) {x : ℝ × ℝ} (hx : x ∈ U)
    (hreg : fderiv ℝ (Function.uncurry ψ) x ≠ 0) :
    ∃ P G : ℝ → ℝ, (∀ᶠ y in 𝓝 x, q y.1 y.2 = P (ψ y.1 y.2)) ∧
      (∀ᶠ y in 𝓝 x, F y.1 y.2 = G (ψ y.1 y.2)) ∧ DifferentiableAt ℝ P (ψ x.1 x.2) ∧
        DifferentiableAt ℝ G (ψ x.1 x.2) := by
  have hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) x :=
    (h.contDiff_flux.of_le one_le_two).contDiffAt
  have hev := eventually_exists_eq_smul h hμ hx hreg
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hev.self_of_nhds
  obtain ⟨P, hP, hP'⟩ := exists_eventually_eq_comp_of_fderiv_eq_smul hψ hreg
    (.of_forall h.differentiable_pressure) (hev.mono fun _ h => h.1) hc
  obtain ⟨G, hG, hG'⟩ := exists_eventually_eq_comp_of_fderiv_eq_smul hψ hreg
    (.of_forall h.differentiable_toroidal) (hev.mono fun _ h => h.2) hd
  exact ⟨P, G, hP, hG, hP'.differentiableAt, hG'.differentiableAt⟩

/-- The pressure and the toroidal field function of an equilibrium are constant on every
preconnected set `S` on which the flux function has a constant value and its gradient does not
vanish. -/
lemma eq_on_levelSet (h : IsEquilibriumOn μ₀ B p ψ F q U) (hμ : μ₀ ≠ 0) {S : Set (ℝ × ℝ)}
    (hSU : S ⊆ U) (hS : IsPreconnected S) {a : ℝ} (ha : ∀ x ∈ S, ψ x.1 x.2 = a)
    (hreg : ∀ x ∈ S, fderiv ℝ (Function.uncurry ψ) x ≠ 0) {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    q x.1 x.2 = q y.1 y.2 ∧ F x.1 x.2 = F y.1 y.2 := by
  have hψ : ∀ x ∈ S, ContDiffAt ℝ 1 (Function.uncurry ψ) x := fun x _ =>
    (h.contDiff_flux.of_le one_le_two).contDiffAt
  have hev := fun x hx => eventually_exists_eq_smul h hμ (hSU hx) (hreg x hx)
  exact ⟨hS.eq_of_fderiv_eq_smul (g := Function.uncurry q) ha hψ hreg
      (fun _ _ => .of_forall h.differentiable_pressure)
      (fun x hx => (hev x hx).mono fun _ h => h.1) hx hy,
    hS.eq_of_fderiv_eq_smul (g := Function.uncurry F) ha hψ hreg
      (fun _ _ => .of_forall h.differentiable_toroidal)
      (fun x hx => (hev x hx).mono fun _ h => h.2) hx hy⟩

end IsAxisymmetricField

end Plasma
