/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Electromagnetism.ThreeDimension.Momentum
public import Alpha.KineticTheory.KineticEquation.MomentEquations
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The Vlasov–Maxwell system

The kinetic equations of collisionless species together with Maxwell's equations.

## i. Overview

In a hot plasma the particles move in the electric and magnetic fields that they produce together.
The distribution function of each species satisfies the Vlasov equation, and the fields satisfy
Maxwell's equations with the charge density `∑ q n` and the current density `∑ q ∫ v f dv`.

Charge is conserved as a consequence of the kinetic equations. The sum of the kinetic energy of all
species and the energy of the fields is conserved, because the work done by the electric field on
the particles is the energy lost by the fields. In the same way the sum of the momentum of the
particles and the momentum `ε₀ E ⨯ B` of the fields is conserved.

The distribution functions are assumed to decay at large velocities, as in the derivation of the
fluid equations. The rates 5, 6 and 7 are sufficient for the conservation of charge, momentum and
energy. Maxwellians and distribution functions that vanish above some speed decay at every rate.

## ii. Key results

- `Plasma.IsVlasovMaxwellSolution` : The self-consistent equations.
- `Plasma.charge_conservation` : The conservation of charge.
- `Plasma.IsVlasovMaxwellSolution.energy_conservation` : The conservation of energy.
- `Plasma.IsVlasovMaxwellSolution.momentum_conservation` : The conservation of momentum.

## iii. Table of contents

- A. The charge density and the current density
- B. The self-consistent equations
- C. Conservation of charge
- D. Conservation of energy
- E. Conservation of momentum

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the Vlasov
  equation. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 19, for Maxwell's
  equations and the Lorentz force in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open Electromagnetism.ThreeDimension

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → ChargedParticle}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}
  {N : ℕ}

/-!

## A. The charge density and the current density

-/

/-- The charge density `∑ q n` of the species with distribution functions `f i`. -/
noncomputable def kineticChargeDensity (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (t : Time) (x : Space) : ℝ :=
  ∑ i, (s i).charge * density (f i t x)

/-- The current density `∑ q ∫ v f dv` of the species with distribution functions `f i`. -/
noncomputable def kineticCurrentDensity (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) : CurrentDensity :=
  fun t x => ∑ i, (s i).charge • particleFlux (f i t x)

/-!

## B. The self-consistent equations

-/

/-- The distribution functions `f i` of the species and the electromagnetic fields satisfy the
Vlasov equations and Maxwell's equations with the charge and current of the particles. -/
structure IsVlasovMaxwellSolution (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (E : ElectricField) (B : MagneticField) :
    Prop where
  /-- Each distribution function satisfies the Vlasov equation with the Lorentz force. -/
  vlasov : ∀ i, (s i).IsVlasovSolution E B (f i)
  /-- The fields evolve by Maxwell's equations with the current density of the particles. -/
  evolution : IsMaxwellEvolution 𝓕 E B (kineticCurrentDensity s f)
  /-- Gauss's law `∇ ⬝ E = ρ / ε₀` with the charge density of the particles. -/
  gauss : ∀ t x, (∇ ⬝ E t) x = kineticChargeDensity s f t x / 𝓕.ε₀
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0

/-!

## C. Conservation of charge

-/

/-- The divergence of a linear combination of differentiable vector fields. -/
private lemma div_sum_smul (c : ι → ℝ) {g : ι → Space → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, Differentiable ℝ (g i)) (x : Space) :
    (∇ ⬝ fun x => ∑ i, c i • g i x) x = ∑ i, c i * (∇ ⬝ g i) x := by
  have hgj (i : ι) (j : Fin 3) : DifferentiableAt ℝ (fun x => g i x j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp (hg i)) x
  have h (j : Fin 3) : ∂[j] (fun x => (∑ i, c i • g i x) j) x =
      ∑ i, c i * ∂[j] (fun x => g i x j) x := by
    have hs : (fun x => (∑ i, c i • g i x) j) = fun x => ∑ i, c i * g i x j := by
      funext y
      simp [Finset.sum_apply]
    rw [hs, Space.deriv_eq, fderiv_fun_sum fun i _ => (hgj i j).const_mul (c i)]
    simp only [_root_.sum_apply, Space.deriv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (hgj i j)]
    rfl
  simp only [Space.div, h, Finset.mul_sum]
  exact Finset.sum_comm

/-- The time derivative of a finite sum is the sum of the time derivatives. -/
private lemma deriv_time_sum {g : ι → Time → ℝ} {t : Time}
    (hg : ∀ i, DifferentiableAt ℝ (g i) t) :
    ∂ₜ (fun t => ∑ i, g i t) t = ∑ i, ∂ₜ (g i) t := by
  rw [Time.deriv_eq, fderiv_fun_sum fun i _ => hg i]
  simp [Time.deriv_eq]

/-- The particle flux is a differentiable function of position. -/
lemma _root_.KineticTheory.HasDecayingVelocities.differentiable_particleFlux
    {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : HasDecayingVelocities f N) (hN : 5 ≤ N)
    (t : Time) :
    Differentiable ℝ fun x => particleFlux (f t x) :=
  differentiable_euclidean.mpr fun i =>
    hf.differentiable_moment_space (HasGrowthDegree.apply i) (by omega) t

/-- The density is a differentiable function of time. -/
lemma _root_.KineticTheory.HasDecayingVelocities.differentiable_density
    {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : HasDecayingVelocities f N) (hN : 5 ≤ N)
    (x : Space) :
    Differentiable ℝ fun t => density (f t x) := by
  simpa [density] using hf.differentiable_moment_time (HasGrowthDegree.const 1) (by omega) x

/-- The kinetic equations imply the conservation of charge, if collisions do not change the number
of particles of any species. -/
lemma charge_conservation {C : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ∀ i, (s i).IsKineticSolution E B (C i) (f i))
    (hC : ∀ i t x, ∫ v, C i t x v = 0) (hf : ∀ i, HasDecayingVelocities (f i) N)
    (hN : 5 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => kineticChargeDensity s f t x) t +
      (∇ ⬝ kineticCurrentDensity s f t) x = 0 := by
  have h1 : ∂ₜ (fun t => kineticChargeDensity s f t x) t =
      ∑ i, (s i).charge * ∂ₜ (fun t => density (f i t x)) t := by
    simp only [kineticChargeDensity]
    rw [deriv_time_sum fun i => ((hf i).differentiable_density hN x t).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Time.deriv_eq, fderiv_const_mul ((hf i).differentiable_density hN x t)]
    rfl
  have h2 := div_sum_smul (fun i => (s i).charge)
    (fun i => (hf i).differentiable_particleFlux hN t) x
  rw [h1]
  refine (congrArg (_ + ·) h2).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_add, (h i).continuity (hf i) hN, hC, mul_zero]

/-!

## D. Conservation of energy

-/

/-- The conservation of energy in the Vlasov–Maxwell system. The sum of the kinetic energy density
of all species and the energy density of the fields changes only by the divergence of the total
energy flux. -/
lemma IsVlasovMaxwellSolution.energy_conservation
    (h : IsVlasovMaxwellSolution 𝓕 s f E B) (hf : ∀ i, HasDecayingVelocities (f i) N) (hN : 7 ≤ N)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => ∑ i, kineticEnergyDensity (f i t x) (s i).mass + fieldEnergyDensity 𝓕 E B t x) t +
      (∇ ⬝ fun x => ∑ i, energyFlux (f i t x) (s i).mass + poyntingVector 𝓕 E B t x) x = 0 := by
  have hE := h.evolution.differentiable_electricField
  have hB := h.evolution.differentiable_magneticField
  have hEt : DifferentiableAt ℝ (fun t => E t x) t :=
    (differentiable_fixedPosition hE x) t
  have hBt : DifferentiableAt ℝ (fun t => B t x) t :=
    (differentiable_fixedPosition hB x) t
  have hEx : Differentiable ℝ (E t) := differentiable_fixedTime hE t
  have hBx : Differentiable ℝ (B t) := differentiable_fixedTime hB t
  have hK (i : ι) : DifferentiableAt ℝ (fun t => kineticEnergyDensity (f i t x) (s i).mass) t :=
    (hf i).differentiable_moment_time (HasGrowthDegree.kineticEnergy (s i)) (by omega) x t
  have hW : DifferentiableAt ℝ (fun t => fieldEnergyDensity 𝓕 E B t x) t :=
    ((hEt.inner ℝ hEt).const_mul _).add ((hBt.inner ℝ hBt).const_mul _)
  have hQ (i : ι) : Differentiable ℝ fun x => energyFlux (f i t x) (s i).mass :=
    differentiable_euclidean.mpr fun j =>
      (hf i).differentiable_moment_space
        ((HasGrowthDegree.kineticEnergy (s i)).mul_apply j) (by omega) t
  have hS : Differentiable ℝ (poyntingVector 𝓕 E B t) := by
    refine differentiable_euclidean.mpr fun j => ?_
    fin_cases j <;>
    simp only [poyntingVector, PiLp.smul_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cross_apply_zero, cross_apply_one, cross_apply_two] <;>
    fun_prop
  have hQs : Differentiable ℝ fun x => ∑ i, energyFlux (f i t x) (s i).mass :=
    Differentiable.fun_sum fun i _ => hQ i
  have h1 : ∂ₜ (fun t => ∑ i, kineticEnergyDensity (f i t x) (s i).mass +
      fieldEnergyDensity 𝓕 E B t x) t =
        ∑ i, ∂ₜ (fun t => kineticEnergyDensity (f i t x) (s i).mass) t +
          ∂ₜ (fun t => fieldEnergyDensity 𝓕 E B t x) t := by
    rw [← deriv_time_sum hK, Time.deriv_eq,
      fderiv_fun_add (DifferentiableAt.fun_sum fun i _ => hK i) hW]
    rfl
  have h2 : (∇ ⬝ fun x => ∑ i, energyFlux (f i t x) (s i).mass + poyntingVector 𝓕 E B t x) x = ∑ i,
      (∇ ⬝ fun x => energyFlux (f i t x) (s i).mass) x + (∇ ⬝ poyntingVector 𝓕 E B t) x := by
    have hsum := div_sum_smul (fun _ : ι => (1 : ℝ)) hQ x
    simp only [one_smul, one_mul] at hsum
    rw [← hsum]
    exact congrFun (Space.div_add _ _ hQs hS) x
  have hP := h.evolution.poynting t x
  have hi (i : ι) := (h.vlasov i).energy_balance (hf i) hN t x
  simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero] at hi
  have hJ : ⟪kineticCurrentDensity s f t x, E t x⟫_ℝ =
      ∑ i, (s i).charge * ⟪E t x, particleFlux (f i t x)⟫_ℝ := by
    rw [real_inner_comm]
    simp only [kineticCurrentDensity, inner_sum, real_inner_smul_right]
  rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib, hP, hJ]
  simp only [hi, add_neg_cancel]

/-!

## E. Conservation of momentum

-/

/-- The mean Lorentz force on all species per unit volume is `ρ E + J ⨯ B`. -/
private lemma sum_lorentzForce (t : Time) (x : Space) (i : Fin 3) :
    ∑ a, (s a).charge * (density (f a t x) * E t x i + (particleFlux (f a t x) ⨯ₑ₃ B t x) i) =
      kineticChargeDensity s f t x * E t x i + (kineticCurrentDensity s f t x ⨯ₑ₃ B t x) i := by
  have hJ (j : Fin 3) : kineticCurrentDensity s f t x j =
      ∑ a, (s a).charge * particleFlux (f a t x) j := by
    simp [kineticCurrentDensity, Finset.sum_apply]
  have h (j k : Fin 3) : ∑ a, (s a).charge * (density (f a t x) * E t x i +
      (particleFlux (f a t x) j * B t x k - particleFlux (f a t x) k * B t x j)) =
        kineticChargeDensity s f t x * E t x i + (kineticCurrentDensity s f t x j * B t x k -
          kineticCurrentDensity s f t x k * B t x j) := by
    rw [hJ, hJ, kineticChargeDensity, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two]
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

/-- The conservation of momentum in the Vlasov–Maxwell system. The sum of the momentum densities of
all species and of the fields changes only by the divergence of the difference of the Maxwell stress
and the momentum flux of the particles. -/
lemma IsVlasovMaxwellSolution.momentum_conservation
    (h : IsVlasovMaxwellSolution 𝓕 s f E B) (hf : ∀ i, HasDecayingVelocities (f i) N) (hN : 6 ≤ N)
    (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => ∑ a, (s a).mass * particleFlux (f a t x) i) t +
        ∂ₜ (fun t => 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i) t =
      ∑ j, ∂[j] (fun x => maxwellStress 𝓕 E B t x i j) x -
        ∑ a, ∑ j, ∂[j] (fun x => momentumFlux (f a t x) (s a).mass i j) x := by
  have hK (a : ι) : DifferentiableAt ℝ (fun t => (s a).mass * particleFlux (f a t x) i) t :=
    ((hf a).differentiable_moment_time (HasGrowthDegree.apply i) (by omega) x t).const_mul _
  have hb (a : ι) := (h.vlasov a).momentum_balance (hf a) hN t x i
  simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero] at hb
  have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hb a
  rw [sum_lorentzForce, Finset.sum_add_distrib, ← deriv_time_sum hK] at hsum
  rw [h.evolution.momentum_balance (h.gauss t x) (h.div_magneticField t x) i]
  linarith

end Plasma
