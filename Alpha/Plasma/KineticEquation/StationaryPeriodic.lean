/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Species.PlasmaFrequency
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
/-!

# Stationary distributions that decrease with energy

Distributions that decrease with the energy do not sustain a periodic potential.

## i. Overview

In a stationary electrostatic plasma each distribution function may be a function `G` of the
particle energy `m |v|² / 2 + q φ`. If every `G` is decreasing, the charge density is a decreasing
function of the potential `φ`. On a periodic domain with a uniform background charge Poisson's
equation then has no solution that varies in space, because `φ` would have to be at most its minimum
at a point where it is largest.

Equilibria of this kind that vary in space need an external potential, a background that is not
uniform or distribution functions that increase with energy in some range.

## ii. Key results

- `Plasma.numberDensityOfEnergy_strictAnti` : The density is a decreasing function of the potential
  energy.
- `Plasma.chargeDensityOfPotential_strictAnti` : The charge density is a decreasing function of the
  potential.
- `Plasma.laplacian_nonpos_of_isMaxOn` : The Laplacian is not positive at a maximum.
- `Plasma.eq_const_of_poisson_of_strictAnti` : A periodic solution of Poisson's equation with such a
  charge density is constant.
- `Plasma.potential_eq_const_of_energyDistributions` : The result for distribution functions that
  decrease with energy.

## iii. Table of contents

- A. The charge density as a function of the potential
- B. The Laplacian at a maximum
- C. Periodic solutions

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Space MeasureTheory Electromagnetism

/-!

## A. The charge density as a function of the potential

-/

/-- The density of particles with the distribution function `G (m |v|² / 2 + w)` where the potential
energy is `w`. -/
noncomputable def numberDensityOfEnergy (s : ChargedParticle) (G : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), G (s.mass * ‖v‖ ^ 2 / 2 + w)

/-- If the distribution function decreases with energy, the density is a decreasing function of the
potential energy. -/
lemma numberDensityOfEnergy_strictAnti {s : ChargedParticle} {G : ℝ → ℝ} (hG : StrictAnti G)
    (hint : ∀ w, Integrable fun v : EuclideanSpace ℝ (Fin 3) => G (s.mass * ‖v‖ ^ 2 / 2 + w)) :
    StrictAnti (numberDensityOfEnergy s G) := by
  intro w₁ w₂ hw
  have hlt (v : EuclideanSpace ℝ (Fin 3)) :
      G (s.mass * ‖v‖ ^ 2 / 2 + w₂) < G (s.mass * ‖v‖ ^ 2 / 2 + w₁) := hG (by linarith)
  refine sub_pos.mp ?_
  rw [numberDensityOfEnergy, numberDensityOfEnergy, ← integral_sub (hint w₁) (hint w₂),
    integral_pos_iff_support_of_nonneg (fun v => (sub_pos.mpr (hlt v)).le)
      ((hint w₁).sub (hint w₂))]
  have hsupp : (Function.support fun v : EuclideanSpace ℝ (Fin 3) =>
      G (s.mass * ‖v‖ ^ 2 / 2 + w₁) - G (s.mass * ‖v‖ ^ 2 / 2 + w₂)) = Set.univ :=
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
      G i ((s i).mass * ‖v‖ ^ 2 / 2 + w)) : StrictAnti (chargeDensityOfPotential s G) := by
  intro φ₁ φ₂ hφ
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have h := numberDensityOfEnergy_strictAnti (hG i) (hint i)
  rcases lt_or_gt_of_ne (hq i) with hi | hi
  · exact mul_lt_mul_of_neg_left (h (mul_lt_mul_of_neg_left hφ hi)) hi
  · exact mul_lt_mul_of_pos_left (h (mul_lt_mul_of_pos_left hφ hi)) hi

/-!

## B. The Laplacian at a maximum

-/

/-- The second derivative of a function of one variable is not positive at a maximum. -/
private lemma deriv_deriv_nonpos_of_isMax {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (hmax : ∀ t, g t ≤ g a) : deriv (deriv g) a ≤ 0 := by
  by_contra! h
  have hloc : IsLocalMax g a := Filter.Eventually.of_forall hmax
  have hmin := isLocalMin_of_deriv_deriv_pos h hloc.deriv_eq_zero hg.continuousAt
  have hconst : g =ᶠ[nhds a] fun _ => g a := by
    filter_upwards [hmin] with t ht
    exact le_antisymm (hmax t) ht
  have h2 : deriv (deriv g) a = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact h.ne' h2

/-- A derivative in space as a derivative along a line. -/
private lemma deriv_line {f : Space → ℝ} (hf : Differentiable ℝ f) (x : Space) (i : Fin 3) (t : ℝ) :
    deriv (fun t : ℝ => f (x + t • basis i)) t = ∂[i] f (x + t • basis i) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i : Space) t := by
    simpa using ((hasDerivAt_id t).smul_const (basis i : Space)).const_add x
  rw [Space.deriv_eq]
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- The Laplacian of a function is not positive at a maximum of the function. -/
lemma laplacian_nonpos_of_isMaxOn {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space}
    (hmax : ∀ y, φ y ≤ φ x) : Δ φ x ≤ 0 := by
  simp only [laplacian, Space.div, Space.grad_apply]
  refine Finset.sum_nonpos fun i _ => ?_
  have hd := hφ.differentiable two_ne_zero
  have hdi : Differentiable ℝ (∂[i] φ) := by
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ φ x (basis i) :=
      (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable one_ne_zero
  have h := deriv_deriv_nonpos_of_isMax (g := fun t : ℝ => φ (x + t • basis i))
    (hφ.continuous.comp (by fun_prop)) (a := 0) (fun t => by
      rw [zero_smul, add_zero]
      exact hmax _)
  have h1 : deriv (fun t : ℝ => φ (x + t • basis i)) = fun t : ℝ => ∂[i] φ (x + t • basis i) :=
    funext fun t => deriv_line hd x i t
  rw [h1, deriv_line hdi, zero_smul, add_zero] at h
  exact h

/-- The Laplacian of a function is not negative at a minimum of the function. -/
lemma laplacian_nonneg_of_isMinOn {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space}
    (hmin : ∀ y, φ x ≤ φ y) : 0 ≤ Δ φ x := by
  have h := laplacian_nonpos_of_isMaxOn (φ := fun x => -φ x) hφ.neg (x := x)
    fun y => neg_le_neg (hmin y)
  have hneg : Δ (fun x => -φ x) x = -Δ φ x := by
    have hd (f : Space → ℝ) (i : Fin 3) : ∂[i] (fun x => -f x) = fun x => -∂[i] f x := by
      funext y
      rw [Space.deriv_eq, fderiv_fun_neg, Space.deriv_eq]
      rfl
    simp only [laplacian, Space.div, Space.grad_apply, hd, Finset.sum_neg_distrib]
  rw [hneg] at h
  linarith

/-!

## C. Periodic solutions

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
    nlinarith [laplacian_nonpos_of_isMaxOn hφ hx]
  have h2 : ρ (φ y) ≤ 0 := by
    rw [← hP]
    nlinarith [laplacian_nonneg_of_isMinOn hφ hy]
  have hxy : φ x ≤ φ y := hρ.le_iff_ge.mp (h2.trans h1)
  exact ⟨φ y, fun z => le_antisymm ((hx z).trans hxy) (hy z)⟩

/-- In a stationary periodic plasma with a uniform background charge density `ρ₀` the potential is
constant if the distribution function of every species decreases with energy. -/
lemma potential_eq_const_of_energyDistributions [Nonempty ι] {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ Space) (𝓕 : FreeSpace) {s : ι → ChargedParticle} {G : ι → ℝ → ℝ}
    (hq : ∀ i, (s i).charge ≠ 0) (hG : ∀ i, StrictAnti (G i))
    (hint : ∀ i w, Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      G i ((s i).mass * ‖v‖ ^ 2 / 2 + w)) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ a ∈ Submodule.span ℤ (Set.range b), ∀ x, φ (x + a) = φ x) {ρ₀ : ℝ}
    (hP : ∀ x, -𝓕.ε₀ * Δ φ x = chargeDensityOfPotential s G (φ x) + ρ₀) : ∃ c, ∀ x, φ x = c :=
  eq_const_of_poisson_of_strictAnti b 𝓕 hφ hper
    ((chargeDensityOfPotential_strictAnti hq hG hint).add_const ρ₀) hP

end Plasma
