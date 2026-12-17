/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.AxisymmetricMomentum
/-!

# Confinement of orbits in an axisymmetric field

Conservation of angular momentum confines a particle near a flux surface.

## i. Overview

In static axisymmetric fields the canonical angular momentum of a particle is conserved. The
poloidal flux function `ψ = R A_φ` on the orbit then stays within `m R_max v_max / |q|` of a
constant, where `v_max` bounds the speed of the particle. If `ψ` differs on the wall of the chamber
by more than twice this amount from its value at the start of the orbit, then the particle never
reaches the wall. If `ψ` satisfies a Lipschitz condition then the distance to the wall also has a
positive lower bound.

The result holds without collisions. It needs a poloidal field, that is, a toroidal plasma current
in a tokamak.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.abs_poloidalFlux_sub_initial_le` : The change of `ψ` on an
  orbit.
- `ClassicalMechanics.ChargedParticle.mem_chamber_of_flux_gap` : The orbit stays in the chamber.
- `ClassicalMechanics.ChargedParticle.dist_wall_of_flux_gap` : The distance to the wall.

## iii. Table of contents

- A. Confinement of orbits

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace ClassicalMechanics

open Plasma

namespace ChargedParticle

open Time Space InnerProductSpace Electromagnetism

variable (s : ChargedParticle) {φ : Time → Space → ℝ} {A : Space → EuclideanSpace ℝ (Fin 3)}
  {x : Time → Space} {Rmax vmax : ℝ}

/-!

## A. Confinement of orbits

-/

/-- The change of the poloidal flux function between two points of an orbit at which the major
radius is at most `R_max` and the speed is at most `v_max`. -/
lemma abs_poloidalFlux_sub_initial_le (hq : s.charge ≠ 0) (hA : Differentiable ℝ A)
    (h : s.IsTrajectory (s.lorentzForce (electricFieldOfPotentials φ fun _ => A)
      (magneticFieldOfPotential fun _ => A)) x)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hAs : IsAxisymmetricVector A)
    (hv : ∀ t, ‖∂ₜᵥ x t‖ ≤ vmax) {t₀ t : Time} (hR₀ : √(x t₀ 0 ^ 2 + x t₀ 1 ^ 2) ≤ Rmax)
    (hR : √(x t 0 ^ 2 + x t 1 ^ 2) ≤ Rmax) :
    |axialMoment (x t) (A (x t)) - axialMoment (x t₀) (A (x t₀))| ≤
      2 * (s.mass * Rmax * vmax / |s.charge|) := by
  have hA' : Differentiable ℝ ↿fun _ : Time => A := hA.comp differentiable_snd
  have h1 := IsTrajectory.abs_poloidalFlux_sub_le (s := s) (A := fun _ => A) hq hR (hv t)
  have h2 := IsTrajectory.abs_poloidalFlux_sub_le (s := s) (A := fun _ => A) hq hR₀ (hv t₀)
  rw [IsTrajectory.canonicalAngularMomentum_eq hA' h hφs (fun _ => hAs) t t₀] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- An orbit that starts in a chamber `U` stays in it if the poloidal flux function on the wall
differs from its initial value by more than `2 m R_max v_max / |q|`. -/
lemma mem_chamber_of_flux_gap (hq : s.charge ≠ 0) (hA : Differentiable ℝ A)
    (h : s.IsTrajectory (s.lorentzForce (electricFieldOfPotentials φ fun _ => A)
      (magneticFieldOfPotential fun _ => A)) x)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hAs : IsAxisymmetricVector A)
    (hx : Continuous x) (hv : ∀ t, ‖∂ₜᵥ x t‖ ≤ vmax) {U : Set Space} (hU : IsOpen U)
    (hUR : ∀ y ∈ U, √(y 0 ^ 2 + y 1 ^ 2) ≤ Rmax) {t₀ : Time} (h₀ : x t₀ ∈ U)
    (hgap : ∀ y ∈ frontier U, 2 * (s.mass * Rmax * vmax / |s.charge|) <
      |axialMoment y (A y) - axialMoment (x t₀) (A (x t₀))|) (t : Time) : x t ∈ U := by
  have hcl : ∀ y ∈ closure U, √(y 0 ^ 2 + y 1 ^ 2) ≤ Rmax :=
    closure_minimal (t := {y : Space | √(y 0 ^ 2 + y 1 ^ 2) ≤ Rmax}) hUR
      (isClosed_le (by fun_prop) continuous_const)
  have hclopen : IsClopen (x ⁻¹' U) := by
    refine ⟨isClosed_of_closure_subset fun t ht => ?_, hU.preimage hx⟩
    have h1 : x t ∈ closure U := hx.closure_preimage_subset U ht
    by_contra h2
    have h3 : x t ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨h1, h2⟩
    exact (hgap _ h3).not_ge (s.abs_poloidalFlux_sub_initial_le hq hA h hφs hAs hv
      (hUR _ h₀) (hcl _ h1))
  have h4 : x ⁻¹' U = Set.univ := hclopen.eq_univ ⟨t₀, h₀⟩
  exact (Set.eq_univ_iff_forall.mp h4) t

/-- The distance of the orbit from the wall is bounded below if the poloidal flux function
satisfies a Lipschitz condition with the constant `L` and differs on the wall by at least `D` from
its initial value. -/
lemma dist_wall_of_flux_gap (hq : s.charge ≠ 0) (hA : Differentiable ℝ A)
    (h : s.IsTrajectory (s.lorentzForce (electricFieldOfPotentials φ fun _ => A)
      (magneticFieldOfPotential fun _ => A)) x)
    (hφs : ∀ t, IsAxisymmetricScalar (φ t)) (hAs : IsAxisymmetricVector A)
    (hx : Continuous x) (hv : ∀ t, ‖∂ₜᵥ x t‖ ≤ vmax) {U : Set Space} (hU : IsOpen U)
    (hUR : ∀ y ∈ U, √(y 0 ^ 2 + y 1 ^ 2) ≤ Rmax) {t₀ : Time} (h₀ : x t₀ ∈ U) {D L : ℝ}
    (hD : 2 * (s.mass * Rmax * vmax / |s.charge|) < D)
    (hgap : ∀ y ∈ frontier U, D ≤ |axialMoment y (A y) - axialMoment (x t₀) (A (x t₀))|)
    (hL : 0 < L) (hlip : ∀ y ∈ closure U, ∀ z ∈ closure U,
      |axialMoment y (A y) - axialMoment z (A z)| ≤ L * dist y z)
    (t : Time) {y : Space} (hy : y ∈ frontier U) :
    (D - 2 * (s.mass * Rmax * vmax / |s.charge|)) / L ≤ dist y (x t) := by
  have h1 := s.mem_chamber_of_flux_gap hq hA h hφs hAs hx hv hU hUR h₀
    (fun y hy => hD.trans_le (hgap y hy)) t
  have h2 := s.abs_poloidalFlux_sub_initial_le hq hA h hφs hAs hv (hUR _ h₀) (hUR _ h1)
  have h3 := hgap y hy
  have h4 := hlip y (frontier_subset_closure hy) (x t) (subset_closure h1)
  have h5 := abs_sub_le (axialMoment y (A y)) (axialMoment (x t) (A (x t)))
    (axialMoment (x t₀) (A (x t₀)))
  rw [div_le_iff₀ hL]
  linarith

end ChargedParticle

end ClassicalMechanics
