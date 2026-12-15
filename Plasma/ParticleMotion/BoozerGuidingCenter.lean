/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Plasma.MagneticSurface.Quasisymmetry
public import Plasma.MagneticSurface.StraightFieldLine
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
/-!

# Guiding centers in Boozer coordinates

## i. Overview

In Boozer coordinates the vector potential is `Φ ∇θ + ψ(Φ) ∇ζ` and the magnetic field is
`B = β ∇Φ + I(Φ) ∇θ + G(Φ) ∇ζ`. For a constant magnetic moment `μ` and an electrostatic potential
`φ(Φ)` the Lagrangian of a guiding center with the parallel velocity `u` is

`L = q (Φ θ' + ψ ζ') + (m u / B) (β Φ' + I θ' + G ζ') - m u² / 2 - μ B - q φ`.

The angles occur in `L` only through the field strength `B` and the component `β`. In an equilibrium
with scalar pressure `β` follows from `B`, so that the field strength alone determines the orbits.
The shape of the surfaces in space does not matter.

The canonical momenta of the angles are `p_θ = q Φ + m u I / B` and `p_ζ = q ψ + m u G / B`. If `B`
and `β` are functions of `Φ` and `M θ - N ζ`, then `L` does not change when the angles change in the
proportion `N : M`, and the Euler–Lagrange equations for the angles show that `N p_θ + M p_ζ` is
constant. For `N = 0` this is the canonical toroidal momentum of an axisymmetric field. A
quasisymmetric field has the corresponding confinement of the orbits without being symmetric in
space.

## ii. Key results

- `Plasma.boozerLagrangian` : The Lagrangian.
- `Plasma.inner_guidingCenterMomentum_boozer` : Its relation to the vector form.
- `Plasma.boozerLagrangian_congr` : The dependence on the angles.
- `Plasma.IsBoozerGuidingCenter` : The Euler–Lagrange equations for the angles.
- `Plasma.IsBoozerGuidingCenter.quasisymmetric_momentum_eq` : The conserved momentum.

## iii. Table of contents

- A. The Lagrangian
- B. The conserved momentum

## iv. References

* A. H. Boozer, Transport and isomorphic equilibria. [ref: boozer_1983]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open InnerProductSpace

/-!

## A. The Lagrangian

-/

/-- A magnetic field in Boozer coordinates `(Φ, θ, ζ)`: the flux functions `ψ`, `I`, `G` and the
electrostatic potential `φ`, the component `β` and the field strength `B`. -/
structure BoozerField where
  /-- The toroidal component of the vector potential. -/
  ψ : ℝ → ℝ
  /-- The poloidal covariant component of the field. -/
  I : ℝ → ℝ
  /-- The toroidal covariant component of the field. -/
  G : ℝ → ℝ
  /-- The electrostatic potential. -/
  φ : ℝ → ℝ
  /-- The radial covariant component of the field. -/
  β : ℝ → ℝ → ℝ → ℝ
  /-- The field strength. -/
  B : ℝ → ℝ → ℝ → ℝ

variable (F : BoozerField) (q m μ : ℝ)

/-- The Lagrangian of a guiding center with charge `q`, mass `m` and magnetic moment `μ` at the
point `(Φ, θ, ζ)`, with the parallel velocity `u` and the rates of change `Φ'`, `θ'` and `ζ'` of the
coordinates. -/
noncomputable def boozerLagrangian (Φ θ ζ u Φ' θ' ζ' : ℝ) : ℝ :=
  q * (Φ * θ' + F.ψ Φ * ζ') +
    m * u / F.B Φ θ ζ * (F.β Φ θ ζ * Φ' + F.I Φ * θ' + F.G Φ * ζ') -
      (m * u ^ 2 / 2 + μ * F.B Φ θ ζ + q * F.φ Φ)

/-- The product of the momentum `q A + m u B / |B|` and a velocity `w` in terms of the rates of
change of the coordinates, for the vector potential `Φ ∇θ + ψ ∇ζ` and the field `β ∇Φ + I ∇θ + G ∇ζ`
with the strength `B`. -/
theorem inner_guidingCenterMomentum_boozer (gΦ gθ gζ w : EuclideanSpace ℝ (Fin 3))
    (q m u Φ ψ β I G B : ℝ) :
    ⟪q • (Φ • gθ + ψ • gζ) + (m * u) • (B⁻¹ • (β • gΦ + I • gθ + G • gζ)), w⟫_ℝ =
      q * (Φ * ⟪gθ, w⟫_ℝ + ψ * ⟪gζ, w⟫_ℝ) +
        m * u / B * (β * ⟪gΦ, w⟫_ℝ + I * ⟪gθ, w⟫_ℝ + G * ⟪gζ, w⟫_ℝ) := by
  simp only [inner_add_left, real_inner_smul_left]
  ring

variable {F q m μ}

/-- The Lagrangian depends on the angles only through the field strength and the component `β`. -/
theorem boozerLagrangian_congr {Φ θ ζ θ₁ ζ₁ : ℝ} (hB : F.B Φ θ₁ ζ₁ = F.B Φ θ ζ)
    (hβ : F.β Φ θ₁ ζ₁ = F.β Φ θ ζ) (u Φ' θ' ζ' : ℝ) :
    boozerLagrangian F q m μ Φ θ₁ ζ₁ u Φ' θ' ζ' = boozerLagrangian F q m μ Φ θ ζ u Φ' θ' ζ' := by
  rw [boozerLagrangian, boozerLagrangian, hB, hβ]

variable (F q m)

/-- The canonical momentum of the poloidal angle. -/
noncomputable def boozerPoloidalMomentum (Φ θ ζ u : ℝ) : ℝ :=
  q * Φ + m * u * F.I Φ / F.B Φ θ ζ

/-- The canonical momentum of the toroidal angle. -/
noncomputable def boozerToroidalMomentum (Φ θ ζ u : ℝ) : ℝ :=
  q * F.ψ Φ + m * u * F.G Φ / F.B Φ θ ζ

variable {F q m}

/-- The canonical momenta are the derivatives of the Lagrangian with respect to the rates of change
of the angles. -/
theorem hasDerivAt_boozerLagrangian_rates (Φ θ ζ u Φ' θ' ζ' : ℝ) :
    HasDerivAt (fun θ' => boozerLagrangian F q m μ Φ θ ζ u Φ' θ' ζ')
        (boozerPoloidalMomentum F q m Φ θ ζ u) θ' ∧
      HasDerivAt (fun ζ' => boozerLagrangian F q m μ Φ θ ζ u Φ' θ' ζ')
        (boozerToroidalMomentum F q m Φ θ ζ u) ζ' := by
  constructor
  · have h1 (y : ℝ) : boozerLagrangian F q m μ Φ θ ζ u Φ' y ζ' =
        boozerPoloidalMomentum F q m Φ θ ζ u * y + boozerLagrangian F q m μ Φ θ ζ u Φ' 0 ζ' := by
      simp only [boozerLagrangian, boozerPoloidalMomentum]
      ring
    rw [funext h1]
    simpa using ((hasDerivAt_id θ').const_mul (boozerPoloidalMomentum F q m Φ θ ζ u)).add_const
      (boozerLagrangian F q m μ Φ θ ζ u Φ' 0 ζ')
  · have h1 (y : ℝ) : boozerLagrangian F q m μ Φ θ ζ u Φ' θ' y =
        boozerToroidalMomentum F q m Φ θ ζ u * y + boozerLagrangian F q m μ Φ θ ζ u Φ' θ' 0 := by
      simp only [boozerLagrangian, boozerToroidalMomentum]
      ring
    rw [funext h1]
    simpa using ((hasDerivAt_id ζ').const_mul (boozerToroidalMomentum F q m Φ θ ζ u)).add_const
      (boozerLagrangian F q m μ Φ θ ζ u Φ' θ' 0)

/-!

## B. The conserved momentum

-/

variable (F q m μ)

/-- The Euler–Lagrange equations of the guiding center for the two angles. The motion is
`(Φ(t), θ(t), ζ(t), u(t))` and the rates of change of the coordinates are `Φ'`, `θ'` and `ζ'`. The
equations for `Φ` and `u` are not needed here. -/
structure IsBoozerGuidingCenter (Φ θ ζ u Φ' θ' ζ' : ℝ → ℝ) : Prop where
  /-- The equation for the poloidal angle. -/
  poloidal : ∀ t, HasDerivAt (fun t => boozerPoloidalMomentum F q m (Φ t) (θ t) (ζ t) (u t))
    (deriv (fun y => boozerLagrangian F q m μ (Φ t) y (ζ t) (u t) (Φ' t) (θ' t) (ζ' t)) (θ t)) t
  /-- The equation for the toroidal angle. -/
  toroidal : ∀ t, HasDerivAt (fun t => boozerToroidalMomentum F q m (Φ t) (θ t) (ζ t) (u t))
    (deriv (fun y => boozerLagrangian F q m μ (Φ t) (θ t) y (u t) (Φ' t) (θ' t) (ζ' t)) (ζ t)) t

variable {F q m μ}

/-- If the field strength and the component `β` are quasisymmetric on each surface, then the
momentum `N p_θ + M p_ζ` of each guiding center is constant. -/
theorem IsBoozerGuidingCenter.quasisymmetric_momentum_eq {M N : ℤ}
    {Φ θ ζ u Φ' θ' ζ' : ℝ → ℝ} (h : IsBoozerGuidingCenter F q m μ Φ θ ζ u Φ' θ' ζ')
    (hB : ∀ Φ, IsQuasisymmetric M N (F.B Φ)) (hβ : ∀ Φ, IsQuasisymmetric M N (F.β Φ))
    (hBd : ∀ Φ, Differentiable ℝ fun p : ℝ × ℝ => F.B Φ p.1 p.2)
    (hβd : ∀ Φ, Differentiable ℝ fun p : ℝ × ℝ => F.β Φ p.1 p.2)
    (hB0 : ∀ Φ θ ζ, F.B Φ θ ζ ≠ 0) (t t' : ℝ) :
    N * boozerPoloidalMomentum F q m (Φ t) (θ t) (ζ t) (u t) +
        M * boozerToroidalMomentum F q m (Φ t) (θ t) (ζ t) (u t) =
      N * boozerPoloidalMomentum F q m (Φ t') (θ t') (ζ t') (u t') +
        M * boozerToroidalMomentum F q m (Φ t') (θ t') (ζ t') (u t') := by
  have hzero (t : ℝ) : HasDerivAt
      (fun t => N * boozerPoloidalMomentum F q m (Φ t) (θ t) (ζ t) (u t) +
        M * boozerToroidalMomentum F q m (Φ t) (θ t) (ζ t) (u t)) 0 t := by
    refine (((h.poloidal t).const_mul (N : ℝ)).fun_add
      ((h.toroidal t).const_mul (M : ℝ))).congr_deriv ?_
    set L : ℝ × ℝ → ℝ := fun p =>
      boozerLagrangian F q m μ (Φ t) p.1 p.2 (u t) (Φ' t) (θ' t) (ζ' t) with hL
    have hLd : DifferentiableAt ℝ L (θ t, ζ t) := by
      have h1 := hBd (Φ t) (θ t, ζ t)
      have h2 := hβd (Φ t) (θ t, ζ t)
      have h3 := hB0 (Φ t) (θ t) (ζ t)
      simp only [hL, boozerLagrangian]
      fun_prop (disch := exact h3)
    set A := fderiv ℝ L (θ t, ζ t)
    have h1 : deriv (fun y => L (y, ζ t)) (θ t) = A (1, 0) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun y => (y, ζ t)) (θ t) hLd.hasFDerivAt
        ((hasDerivAt_id (θ t)).prodMk (hasDerivAt_const (θ t) (ζ t)))).deriv
    have h2 : deriv (fun y => L (θ t, y)) (ζ t) = A (0, 1) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun y => (θ t, y)) (ζ t) hLd.hasFDerivAt
        ((hasDerivAt_const (ζ t) (θ t)).prodMk (hasDerivAt_id (ζ t)))).deriv
    -- The Lagrangian is constant along the direction of symmetry.
    have h3 : A (N, M) = 0 := by
      have h4 : HasDerivAt (fun s : ℝ => (θ t + N * s, ζ t + M * s)) ((N : ℝ), (M : ℝ)) 0 := by
        refine HasDerivAt.prodMk ?_ ?_
        · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ)).const_add (θ t)
        · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (M : ℝ)).const_add (ζ t)
      have h5 : HasFDerivAt L A ((fun s : ℝ => (θ t + N * s, ζ t + M * s)) 0) := by
        simpa using hLd.hasFDerivAt
      have h6 := h5.comp_hasDerivAt (0 : ℝ) h4
      have h7 : (L ∘ fun s : ℝ => (θ t + N * s, ζ t + M * s)) = fun _ => L (θ t, ζ t) := by
        funext s
        exact boozerLagrangian_congr ((hB (Φ t)).add_eq _ _ _) ((hβ (Φ t)).add_eq _ _ _) _ _ _ _
      rw [h7] at h6
      exact h6.unique (hasDerivAt_const _ _)
    have h4 : ((N : ℝ), (M : ℝ)) = (N : ℝ) • ((1 : ℝ), (0 : ℝ)) + (M : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1, ← h2] at h3
    exact h3
  exact is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) t t'

end Plasma
