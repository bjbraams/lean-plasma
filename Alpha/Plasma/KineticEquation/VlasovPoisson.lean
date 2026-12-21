/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.KineticEquation.VlasovMaxwell
public import Alpha.SpaceAndTime.Space.Integrals.Box
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Alpha.SpaceAndTime.Space.CrossProduct
/-!

# The Vlasov–Poisson system and kinetic models with collisions

The electrostatic kinetic model, with and without collisions.

## i. Overview

In the electrostatic approximation the electric field of a plasma is `-∇ φ`, and the potential `φ`
satisfies Poisson's equation with the charge density of the particles. The Vlasov equations of the
species with this field and Poisson's equation form the Vlasov–Poisson system.

In a spatially periodic plasma with a uniform background charge the potential is fixed by its mean
value. Poisson's equation has a periodic solution only if the total charge in a cell is zero.

A model with collisions has kinetic equations with given collision terms in place of the Vlasov
equations. It is a separate system, which reduces to the Vlasov–Maxwell system if the collision
terms are zero.

## ii. Key results

- `Plasma.IsPeriodicVlasovPoissonSolution` : The periodic Vlasov–Poisson system.
- `Plasma.IsPeriodicVlasovPoissonSolution.neutral` : The total charge in a cell is zero.
- `Plasma.IsPeriodicVlasovPoissonSolution.potential_unique` : The potential is unique.
- `Plasma.IsKineticMaxwellSolution` : The kinetic equations with collisions and Maxwell's
  equations.

## iii. Table of contents

- A. The Vlasov–Poisson system
- B. Periodic harmonic functions
- C. Properties of the periodic system
- D. Models with collisions

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open Electromagnetism.ThreeDimension

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

variable {ι : Type} [Fintype ι]

/-!

## A. The Vlasov–Poisson system

-/

/-- The electric field `-∇ φ` of a potential. -/
noncomputable def electrostaticField (φ : Time → Space → ℝ) : ElectricField :=
  fun t x => -(∇ (φ t)) x

/-- The distribution functions `f i` of the species and the potential `φ` satisfy the Vlasov
equations with the electric field `-∇ φ` and Poisson's equation with the charge of the particles. -/
structure IsVlasovPoissonSolution (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Time → Space → ℝ) : Prop where
  /-- Each distribution function satisfies the Vlasov equation with the electric field `-∇ φ`. -/
  vlasov : ∀ i, IsVlasovSolution (s i).mass ((s i).lorentzForce (electrostaticField φ) 0) (f i)
  /-- Poisson's equation `-ε₀ Δφ = ρ` with the charge density of the particles. -/
  poisson : ∀ t x, -𝓕.ε₀ * Δ (φ t) x = kineticChargeDensity s f t x

/-- The Vlasov–Poisson system with periods `L j` along the axes and a uniform background of charge
density `ρ₀`. The mean value of the potential over a cell is zero. -/
structure IsPeriodicVlasovPoissonSolution (𝓕 : FreeSpace) (s : ι → ChargedParticle) (ρ₀ : ℝ)
    (L : Fin 3 → ℝ) (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Time → Space → ℝ) :
    Prop where
  /-- Each distribution function satisfies the Vlasov equation with the electric field `-∇ φ`. -/
  vlasov : ∀ i, IsVlasovSolution (s i).mass ((s i).lorentzForce (electrostaticField φ) 0) (f i)
  /-- Poisson's equation `-ε₀ Δφ = ρ + ρ₀` with the charge density of the particles and the
  background. -/
  poisson : ∀ t x, -𝓕.ε₀ * Δ (φ t) x = kineticChargeDensity s f t x + ρ₀
  /-- The distribution functions have the period `L j` along the axis `j`. -/
  periodic_distribution : ∀ i t x v j, f i t (x + L j • basis j) v = f i t x v
  /-- The potential has the period `L j` along the axis `j`. -/
  periodic_potential : ∀ t x j, φ t (x + L j • basis j) = φ t x
  /-- The mean value of the potential over a cell is zero. -/
  mean_potential : ∀ t, ∫ y in Set.Icc 0 L, φ t (pointOfCoord y) = 0

/-!

## B. Periodic harmonic functions

-/

/-- The partial derivatives of a twice continuously differentiable function are continuously
differentiable. -/
private lemma contDiff_deriv {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (i : Fin 3) :
    ContDiff ℝ 1 (∂[i] φ) := by
  have h : ContDiff ℝ 1 fun x => fderiv ℝ φ x (basis i) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact h

/-- The partial derivatives of a periodic function are periodic. -/
private lemma deriv_periodic {φ : Space → ℝ} {a : Space} (h : ∀ x, φ (x + a) = φ x) (i : Fin 3)
    (x : Space) : ∂[i] φ (x + a) = ∂[i] φ x := by
  rw [Space.deriv_eq, Space.deriv_eq, ← fderiv_comp_add_right]
  simp only [h]

/-- The integral of the Laplacian of a periodic function over a cell is zero. -/
lemma integral_laplacian_eq_zero_of_periodic {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {L : Fin 3 → ℝ}
    (hL : 0 ≤ L) (hper : ∀ x j, φ (x + L j • basis j) = φ x) (a : Fin 3 → ℝ) :
    ∫ y in Set.Icc a (a + L), Δ φ (pointOfCoord y) = 0 := by
  refine integral_box_div_eq_zero (v := ∇ φ) (fun i => ?_) (le_add_of_nonneg_right hL)
    fun i y _ => ?_
  · simpa only [Space.grad_apply] using contDiff_deriv hφ i
  · rw [pointOfCoord_update y i (a i) ((a + L) i), Space.grad_apply, Space.grad_apply,
      Pi.add_apply, add_sub_cancel_left, deriv_periodic fun x => hper x i]

/-- The divergence of `φ ∇φ` is `|∇φ|²` at a point where the Laplacian of `φ` vanishes. -/
private lemma div_smul_grad_of_laplacian_eq_zero {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space}
    (hΔ : Δ φ x = 0) : (∇ ⬝ fun x => φ x • (∇ φ) x) x = ∑ i, ∂[i] φ x ^ 2 := by
  rw [div_fun_smul φ (∇ φ) (hφ.differentiable two_ne_zero)
    ((Space.contDiff_grad (n := 1) hφ).differentiable one_ne_zero) x,
    show (∇ ⬝ ∇ φ) x = Δ φ x from rfl, hΔ, mul_zero, add_zero, PiLp.inner_apply]
  simp [Space.grad_apply, sq]

/-- The derivative of a function in space is zero if all partial derivatives are zero. -/
private lemma fderiv_eq_zero_of_deriv_eq_zero {φ : Space → ℝ} {x : Space}
    (h : ∀ i, ∂[i] φ x = 0) : fderiv ℝ φ x = 0 := by
  ext w
  have hw : w = ∑ i, w i • (basis i : Space) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, basis_apply]
  rw [hw, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← Space.deriv_eq, h, smul_zero]

/-- A periodic function with vanishing Laplacian is constant. -/
lemma eq_const_of_laplacian_eq_zero_of_periodic {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) (hper : ∀ x j, φ (x + L j • basis j) = φ x)
    (hΔ : ∀ x, Δ φ x = 0) (x x' : Space) : φ x = φ x' := by
  have hdiv (x : Space) := div_smul_grad_of_laplacian_eq_zero hφ (hΔ x)
  have hcont : Continuous fun y => ∑ i, ∂[i] φ (pointOfCoord y) ^ 2 :=
    continuous_finsetSum _ fun i _ =>
      ((contDiff_deriv hφ i).continuous.comp (contDiff_pointOfCoord (k := 0)).continuous).pow 2
  have hgrad (z : Fin 3 → ℝ) (i : Fin 3) : ∂[i] φ (pointOfCoord z) = 0 := by
    set a : Fin 3 → ℝ := fun j => z j - L j / 2 with ha
    set b : Fin 3 → ℝ := fun j => z j + L j / 2 with hb
    have hab (j : Fin 3) : a j < b j := by
      simp only [ha, hb]
      linarith [hL j]
    have hI : ∫ y in Set.Icc a b, ∑ i, ∂[i] φ (pointOfCoord y) ^ 2 = 0 := by
      simp only [← hdiv]
      refine integral_box_div_eq_zero (fun i => ?_) (fun j => (hab j).le) fun i y _ => ?_
      · simpa only [PiLp.smul_apply, Space.grad_apply, smul_eq_mul] using
          (hφ.of_le one_le_two).mul (contDiff_deriv hφ i)
      · have hLi : b i - a i = L i := by
          simp only [ha, hb]
          ring
        rw [pointOfCoord_update y i (a i) (b i), hLi, hper, PiLp.smul_apply, PiLp.smul_apply,
          Space.grad_apply, Space.grad_apply, deriv_periodic fun x => hper x i]
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)).mp hI
    have hsub : Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) ⊆ Set.Icc a b := fun y hy =>
      ⟨fun j => (hy j trivial).1.le, fun j => (hy j trivial).2.le⟩
    have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo) hcont.continuousOn continuousOn_const
    have hz := heq (x := z) fun j _ => by
      simp only [ha, hb, Set.mem_Ioo]
      constructor <;> linarith [hL j]
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hz i (Finset.mem_univ i))
  refine is_const_of_fderiv_eq_zero (hφ.differentiable two_ne_zero) (fun x =>
    fderiv_eq_zero_of_deriv_eq_zero fun i => ?_) x x'
  have hx : x = pointOfCoord fun i => x i := by
    ext i
    simp
  rw [hx, hgrad]

/-!

## C. Properties of the periodic system

-/

namespace IsPeriodicVlasovPoissonSolution

variable {𝓕 : FreeSpace} {s : ι → ChargedParticle} {ρ₀ : ℝ} {L : Fin 3 → ℝ}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {φ ψ : Time → Space → ℝ}

/-- The total charge of the particles and the background in a cell is zero. This is necessary for
Poisson's equation to have a periodic solution. -/
lemma neutral (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ) (hL : 0 ≤ L) {t : Time}
    (hφ : ContDiff ℝ 2 (φ t)) (a : Fin 3 → ℝ) :
    ∫ y in Set.Icc a (a + L), (kineticChargeDensity s f t (pointOfCoord y) + ρ₀) = 0 := by
  simp only [← h.poisson]
  rw [integral_const_mul, integral_laplacian_eq_zero_of_periodic hφ hL (h.periodic_potential t),
    mul_zero]

/-- The distribution functions determine the potential. -/
lemma potential_unique (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (h' : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f ψ) (hL : ∀ j, 0 < L j) {t : Time}
    (hφ : ContDiff ℝ 2 (φ t)) (hψ : ContDiff ℝ 2 (ψ t)) : φ t = ψ t := by
  have hΔ (x : Space) : Δ (fun x => φ t x - ψ t x) x = 0 := by
    have hi (i : Fin 3) : ∂[i] (fun x => φ t x - ψ t x) = fun x => ∂[i] (φ t) x - ∂[i] (ψ t) x := by
      funext y
      rw [Space.deriv_eq, fderiv_fun_sub (hφ.differentiable two_ne_zero y)
        (hψ.differentiable two_ne_zero y)]
      rfl
    have hii (i : Fin 3) : ∂[i] (fun x => ∂[i] (φ t) x - ∂[i] (ψ t) x) x =
        ∂[i] (∂[i] (φ t)) x - ∂[i] (∂[i] (ψ t)) x := by
      rw [Space.deriv_eq, fderiv_fun_sub ((contDiff_deriv hφ i).differentiable one_ne_zero x)
        ((contDiff_deriv hψ i).differentiable one_ne_zero x)]
      rfl
    have hP : -𝓕.ε₀ * Δ (φ t) x = -𝓕.ε₀ * Δ (ψ t) x := by rw [h.poisson, h'.poisson]
    have hP' := mul_left_cancel₀ (neg_ne_zero.mpr 𝓕.ε₀_ne_zero) hP
    simp only [laplacian, Space.div, Space.grad_apply] at hP' ⊢
    simp only [hi, hii, Finset.sum_sub_distrib, hP', sub_self]
  have hc := eq_const_of_laplacian_eq_zero_of_periodic (hφ.sub hψ) hL (fun x j => by
    rw [h.periodic_potential, h'.periodic_potential]) hΔ
  have hp := (contDiff_pointOfCoord (k := 0)).continuous
  have hint {χ : Space → ℝ} (hχ : ContDiff ℝ 2 χ) :
      IntegrableOn (fun y => χ (pointOfCoord y)) (Set.Icc 0 L) :=
    (hχ.continuous.comp hp).continuousOn.integrableOn_compact isCompact_Icc
  funext x
  have hI : ∫ y in Set.Icc 0 L, (φ t (pointOfCoord y) - ψ t (pointOfCoord y)) = 0 := by
    rw [integral_sub (hint hφ) (hint hψ), h.mean_potential, h'.mean_potential, sub_zero]
  simp only [fun y => hc (pointOfCoord y) x, setIntegral_const, smul_eq_mul, mul_eq_zero] at hI
  rcases hI with hV | hV
  · have hpos : 0 < volume.real (Set.Icc (0 : Fin 3 → ℝ) L) := by
      rw [Measure.real, Real.volume_Icc_pi_toReal (a := 0) fun j => (hL j).le]
      exact Finset.prod_pos fun j _ => by simpa using hL j
    exact absurd hV hpos.ne'
  · exact sub_eq_zero.mp hV

end IsPeriodicVlasovPoissonSolution

/-!

## D. Models with collisions

-/

/-- The distribution functions `f i` of the species and the electromagnetic fields satisfy the
kinetic equations with the collision terms `C i` and Maxwell's equations with the charge and current
of the particles. -/
structure IsKineticMaxwellSolution (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (C f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (E : ElectricField)
    (B : MagneticField) : Prop where
  /-- Each distribution function satisfies the kinetic equation with the Lorentz force and its
  collision term. -/
  kinetic : ∀ i, IsKineticSolution (s i).mass ((s i).lorentzForce E B) (C i) (f i)
  /-- The fields evolve by Maxwell's equations with the current density of the particles. -/
  evolution : IsMaxwellEvolution 𝓕 E B (kineticCurrentDensity s f)
  /-- Gauss's law `∇ ⬝ E = ρ / ε₀` with the charge density of the particles. -/
  gauss : ∀ t x, (∇ ⬝ E t) x = kineticChargeDensity s f t x / 𝓕.ε₀
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0

/-- The model with collision terms equal to zero is the Vlasov–Maxwell system. -/
lemma isKineticMaxwellSolution_zero_iff {𝓕 : FreeSpace} {s : ι → ChargedParticle}
    {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField} :
    IsKineticMaxwellSolution 𝓕 s (fun _ _ _ _ => 0) f E B ↔ IsVlasovMaxwellSolution 𝓕 s f E B :=
  ⟨fun h => ⟨fun i => ⟨(h.kinetic i).equation, (h.kinetic i).differentiable⟩, h.evolution,
      h.gauss, h.div_magneticField⟩,
    fun h => ⟨fun i => (h.vlasov i).isKineticSolution, h.evolution, h.gauss, h.div_magneticField⟩⟩

end Plasma
