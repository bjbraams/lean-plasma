/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Energy
public import Alpha.KineticTheory.Maxwellian.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Alpha.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# Stationary distributions that decrease with energy

Distributions that decrease with the energy do not sustain a periodic potential.

## i. Overview

In a stationary electrostatic plasma the distribution function of a species may be a function `G` of
the particle energy `m |v|² / 2 + q φ`. If every `G` is decreasing, the charge density is a
decreasing function of the potential `φ`. On a periodic domain with a uniform background charge
Poisson's equation then has no solution that varies in space, because `φ` would have to be at most
its minimum at a point where it is largest. The result applies to species in thermal equilibrium,
where `G` is the exponential function `C exp (-ε / (k_B T))`. The species may have different
temperatures.

Equilibria of this kind that vary in space need an external potential, a background that is not
uniform or distribution functions that do not decrease with energy in some range.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.energyDistribution` : The velocity distribution at a position
  if the distribution function depends on the energy only.
- `Plasma.numberDensityOfEnergy_strictAnti` : The density is a decreasing function of the potential
  energy.
- `Plasma.eq_const_of_poisson_of_strictAnti` : A periodic solution of Poisson's equation is constant
  if the charge density is a decreasing function of the potential.
- `Plasma.potential_eq_const_of_energyDistribution` : The result for distribution functions that
  decrease with energy.
- `Plasma.potential_eq_const_of_thermal` : The result for species in thermal equilibrium.

## iii. Table of contents

- A. Distribution functions of the energy
- B. The density as a function of the potential
- C. Periodic solutions of Poisson's equation
- D. Species in thermal equilibrium

## iv. References

* None.
-/

@[expose] public section

open Space MeasureTheory Electromagnetism KineticTheory KineticTheory.VelocityDistribution

/-!

## A. Distribution functions of the energy

-/

/-- The velocity distribution `v ↦ G (m |v|² / 2 + q φ(x))` at the position `x` in the electric
potential `φ`, if the distribution function depends only on the energy of the particle. -/
noncomputable def ClassicalMechanics.ChargedParticle.energyDistribution (s : ChargedParticle)
    (G : ℝ → ℝ) (φ : Space → ℝ) (x : Space) : VelocityDistribution :=
  fun v => G (s.energy φ x v)

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

/-!

## B. The density as a function of the potential

-/

/-- The density of particles with the distribution function `G (m |v|² / 2 + w)` where the potential
energy is `w`. -/
noncomputable def numberDensityOfEnergy (s : ChargedParticle) (G : ℝ → ℝ) (w : ℝ) : ℝ :=
  density fun v => G (s.kineticEnergy v + w)

/-- The density at a position depends on the potential energy at the position only. -/
lemma density_energyDistribution (s : ChargedParticle) (G : ℝ → ℝ) (φ : Space → ℝ) (x : Space) :
    density (s.energyDistribution G φ x) = numberDensityOfEnergy s G (s.charge * φ x) := rfl

/-- If the distribution function decreases with energy, the density is a decreasing function of the
potential energy. -/
lemma numberDensityOfEnergy_strictAnti {s : ChargedParticle} {G : ℝ → ℝ} (hG : StrictAnti G)
    (hint : ∀ w, Integrable fun v : EuclideanSpace ℝ (Fin 3) => G (s.kineticEnergy v + w)) :
    StrictAnti (numberDensityOfEnergy s G) := by
  intro w₁ w₂ hw
  have hlt (v : EuclideanSpace ℝ (Fin 3)) :
      G (s.kineticEnergy v + w₂) < G (s.kineticEnergy v + w₁) := hG (by linarith)
  refine sub_pos.mp ?_
  rw [numberDensityOfEnergy, numberDensityOfEnergy, density, density,
    ← integral_sub (hint w₁) (hint w₂),
    integral_pos_iff_support_of_nonneg (fun v => (sub_pos.mpr (hlt v)).le)
      ((hint w₁).sub (hint w₂))]
  have hsupp : (Function.support fun v : EuclideanSpace ℝ (Fin 3) =>
      G (s.kineticEnergy v + w₁) - G (s.kineticEnergy v + w₂)) = Set.univ :=
    Set.eq_univ_of_forall fun v => (sub_pos.mpr (hlt v)).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

variable {ι : Type} [Fintype ι]

/-- The charge density in the potential `φ` of species with distribution functions `G i` of the
energy. -/
noncomputable def chargeDensityOfPotential (s : ι → ChargedParticle) (G : ι → ℝ → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, (s i).charge * numberDensityOfEnergy (s i) (G i) ((s i).charge * φ)

/-- If the distribution function of every species decreases with energy, the charge density is a
decreasing function of the potential. -/
lemma chargeDensityOfPotential_strictAnti [Nonempty ι] {s : ι → ChargedParticle} {G : ι → ℝ → ℝ}
    (hq : ∀ i, (s i).charge ≠ 0) (hG : ∀ i, StrictAnti (G i))
    (hint : ∀ i w, Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      G i ((s i).kineticEnergy v + w)) : StrictAnti (chargeDensityOfPotential s G) := by
  intro φ₁ φ₂ hφ
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have h := numberDensityOfEnergy_strictAnti (hG i) (hint i)
  rcases lt_or_gt_of_ne (hq i) with hi | hi
  · exact mul_lt_mul_of_neg_left (h (mul_lt_mul_of_neg_left hφ hi)) hi
  · exact mul_lt_mul_of_pos_left (h (mul_lt_mul_of_pos_left hφ hi)) hi

/-!

## C. Periodic solutions of Poisson's equation

-/

/-- A continuous function with the periods of a lattice has a maximum. -/
private lemma exists_max_of_periodic {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ Space)
    {φ : Space → ℝ} (hφ : Continuous φ)
    (hper : ∀ a ∈ Submodule.span ℤ (Set.range b), ∀ x, φ (x + a) = φ x) :
    ∃ x, ∀ y, φ y ≤ φ x := by
  have := Fintype.ofFinite κ
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  have hne : (closure (ZSpan.fundamentalDomain b)).Nonempty :=
    ⟨_, subset_closure (ZSpan.fract_mem_fundamentalDomain b 0)⟩
  obtain ⟨x, -, hx⟩ := hK.exists_isMaxOn hne hφ.continuousOn
  refine ⟨x, fun y => ?_⟩
  have h1 : φ (ZSpan.fract b y) = φ y := by
    rw [← hper _ (ZSpan.floor b y).2 (ZSpan.fract b y), ZSpan.fract_apply, sub_add_cancel]
  rw [← h1]
  exact hx (subset_closure (ZSpan.fract_mem_fundamentalDomain b y))

/-- A solution of Poisson's equation `-ε₀ Δφ = ρ(φ)` with the periods of a lattice is constant if
the charge density `ρ` is a decreasing function of the potential. -/
lemma eq_const_of_poisson_of_strictAnti {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ Space)
    (𝓕 : FreeSpace) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ a ∈ Submodule.span ℤ (Set.range b), ∀ x, φ (x + a) = φ x) {ρ : ℝ → ℝ}
    (hρ : StrictAnti ρ) (hP : ∀ x, -𝓕.ε₀ * Δ φ x = ρ (φ x)) : ∃ c, ∀ x, φ x = c := by
  have hε := 𝓕.ε₀_pos
  obtain ⟨x, hx⟩ := exists_max_of_periodic b hφ.continuous hper
  obtain ⟨y, hy'⟩ := exists_max_of_periodic b hφ.continuous.neg
    fun a ha z => congrArg Neg.neg (hper a ha z)
  have hy (z : Space) : φ y ≤ φ z := neg_le_neg_iff.mp (hy' z)
  have h1 : 0 ≤ ρ (φ x) := by
    rw [← hP]
    nlinarith [laplacian_nonpos_of_forall_le hφ hx]
  have h2 : ρ (φ y) ≤ 0 := by
    rw [← hP]
    nlinarith [laplacian_nonneg_of_forall_le hφ hy]
  have hxy : φ x ≤ φ y := hρ.le_iff_ge.mp (h2.trans h1)
  exact ⟨φ y, fun z => le_antisymm ((hx z).trans hxy) (hy z)⟩

/-- In a stationary periodic plasma with a uniform background charge density `ρ₀` the potential is
constant if the distribution function of every species decreases with energy. -/
lemma potential_eq_const_of_energyDistribution [Nonempty ι] {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ Space) (𝓕 : FreeSpace) {s : ι → ChargedParticle} {G : ι → ℝ → ℝ}
    (hq : ∀ i, (s i).charge ≠ 0) (hG : ∀ i, StrictAnti (G i))
    (hint : ∀ i w, Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      G i ((s i).kineticEnergy v + w)) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ a ∈ Submodule.span ℤ (Set.range b), ∀ x, φ (x + a) = φ x) {ρ₀ : ℝ}
    (hP : ∀ x, -𝓕.ε₀ * Δ φ x =
      ∑ i, (s i).charge * density ((s i).energyDistribution (G i) φ x) + ρ₀) :
    ∃ c, ∀ x, φ x = c :=
  eq_const_of_poisson_of_strictAnti b 𝓕 hφ hper
    ((chargeDensityOfPotential_strictAnti hq hG hint).add_const ρ₀) hP

/-!

## D. Species in thermal equilibrium

-/

/-- The function `C exp (-ε / (k_B T))` of the kinetic energy plus a constant is a Maxwellian. -/
private lemma exp_energy_eq_maxwellian (s : ChargedParticle) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) (C w : ℝ) :
    (fun v => C * Real.exp (-(s.kineticEnergy v + w) / (kB * T))) =
      maxwellian s.mass kB T (C * Real.exp (-w / (kB * T)) *
        (√Real.pi * thermalSpeed s.mass kB T) ^ 3) 0 := by
  funext v
  have hv := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  have hk : (kB : ℝ) * T ≠ 0 := (mul_pos kB.val_pos hT).ne'
  have hm := s.mass_ne_zero
  have he : -(s.kineticEnergy v + w) / (kB * T) =
      -w / (kB * T) + -(‖v - 0‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) := by
    rw [thermalSpeed_sq s.mass_pos, kineticEnergy, sub_zero]
    field_simp
    ring
  rw [maxwellian_apply, he, Real.exp_add, mul_div_cancel_right₀ _ (by positivity)]
  ring

/-- In a stationary periodic plasma with a uniform background charge density `ρ₀` the potential is
constant if the distribution function of every species is `C exp (-ε / (k_B T))` with the particle
energy `ε`. The temperatures `T i` of the species may be different. -/
lemma potential_eq_const_of_thermal [Nonempty ι] {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ Space) (𝓕 : FreeSpace) (kB : BoltzmannConstant)
    {s : ι → ChargedParticle} {T : ι → Temperature} {C : ι → ℝ} (hq : ∀ i, (s i).charge ≠ 0)
    (hT : ∀ i, 0 < (T i : ℝ)) (hC : ∀ i, 0 < C i) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ a ∈ Submodule.span ℤ (Set.range b), ∀ x, φ (x + a) = φ x) {ρ₀ : ℝ}
    (hP : ∀ x, -𝓕.ε₀ * Δ φ x = ∑ i, (s i).charge * density ((s i).energyDistribution
      (fun ε => C i * Real.exp (-ε / (kB * T i))) φ x) + ρ₀) : ∃ c, ∀ x, φ x = c := by
  refine potential_eq_const_of_energyDistribution b 𝓕 hq (fun i ε₁ ε₂ hε => ?_)
    (fun i w => ?_) hφ hper hP
  · have hk : 0 < (kB : ℝ) * T i := mul_pos kB.val_pos (hT i)
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hε) hk)) (hC i)
  · rw [exp_energy_eq_maxwellian (s i) kB (hT i)]
    exact integrable_maxwellian (s i).mass_pos kB (hT i)

end Plasma
