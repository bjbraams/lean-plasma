/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Moments
public import Alpha.KineticTheory.KineticEquation.DecayingVelocities
public import Alpha.KineticTheory.KineticEquation.StationarySolutions
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
/-!

# Fluid equations from the kinetic equation

The balance equations for the density, the momentum and the energy of a species.

## i. Overview

The kinetic equation multiplied by a function `g` of the velocity and integrated over velocity gives
a balance equation for the moment `∫ g f dv`. The force term is integrated by parts. Because the
Lorentz force has no divergence in velocity space, the derivative falls on `g` alone:

`∂/∂t ∫ g f dv + ∇ ⬝ ∫ v g f dv = (1 / m) ∫ (F ⬝ ∂g/∂v) f dv + ∫ g C dv`.

With `g = 1`, `g = m v` and `g = m |v|² / 2` this gives the exact balances of particles, momentum
and energy. Each balance contains the next higher moment in its flux. No closure is assumed.

The derivatives in time and position are taken out of the integral. These steps are justified for
distribution functions that decay at large velocities as a power of `1 + |v|`, which includes
Maxwellians and distribution functions that vanish above some speed. The flux of the moment and the
force contain one more factor of the velocity than the weight `g`. If `g` grows as `(1 + |v|)ᵏ`,
then the rate `(1 + |v|)⁻ᴺ` with `k + 5 ≤ N` is sufficient. The balances of particles, momentum and
energy require the rates 5, 6 and 7.

The collision term `C` is only assumed to be the right-hand side of the kinetic equation. Its
moments then exist as a consequence of the decay of `f`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsKineticSolution.moment_equation` : The balance equation for
  any moment.
- `ClassicalMechanics.ChargedParticle.IsKineticSolution.continuity` : The balance of particles.
- `ClassicalMechanics.ChargedParticle.IsKineticSolution.momentum_balance` : The balance of momentum.
- `ClassicalMechanics.ChargedParticle.IsKineticSolution.energy_balance` : The balance of kinetic
  energy.

## iii. Table of contents

- A. The force term
- B. The balance equation for a moment
- C. The balances of particles, momentum and energy

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the moment
  equations. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory Topology
    KineticTheory.VelocityDistribution

namespace ClassicalMechanics.ChargedParticle

open KineticTheory

variable {s : ChargedParticle} {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {N k : ℕ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}

/-!

## A. The force term

-/

/-- The components of the Lorentz force grow linearly with the velocity. -/
lemma hasGrowthDegree_lorentzForce_apply (t : Time) (x : Space) (i : Fin 3) :
    HasGrowthDegree (fun v => s.lorentzForce E B t x v i) 1 := by
  have key (a b c : ℝ) (j l : Fin 3) : HasGrowthDegree
      (fun v : EuclideanSpace ℝ (Fin 3) => s.charge * (a + (v j * b - v l * c))) 1 := by
    have h := ((HasGrowthDegree.const a).mono zero_le_one).add
      (((HasGrowthDegree.apply j).const_mul b).add
        ((HasGrowthDegree.apply l).const_mul (-c)))
    convert h.const_mul s.charge using 2
    ring
  fin_cases i <;>
  simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
  exact key _ _ _ _ _

/-- The derivative in the direction `w` is the sum of the partial derivatives times the components
of `w`. -/
private lemma fderiv_apply_eq_sum {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ h v w = ∑ i, w i * fderiv ℝ h v (EuclideanSpace.single i 1) := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The derivative in the direction `w`, multiplied by a weight, as a sum over the components. -/
private lemma mul_fderiv_eq_sum (v w : EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3) → ℝ) : g v * fderiv ℝ h v w =
      ∑ i, g v * w i * fderiv ℝ h v (EuclideanSpace.single i 1) := by
  rw [fderiv_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- The moments of `F ⬝ ∂f/∂v` with the Lorentz force `F` exist. -/
lemma integrable_mul_fderiv_lorentzForce (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    Integrable fun v => g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) := by
  simp only [mul_fderiv_eq_sum]
  exact integrable_finsetSum _ fun i _ => hf.integrable_mul_fderiv
    (hg.mul (hasGrowthDegree_lorentzForce_apply t x i)) (by omega) t x _

/-- The moment of `F ⬝ ∂f/∂v` with the Lorentz force `F` is found by integration by parts. -/
lemma integral_mul_fderiv_lorentzForce (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    ∫ v, g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) =
      -∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v := by
  have hfc := hf.contDiff_velocity t x
  have hF (i : Fin 3) := hasGrowthDegree_lorentzForce_apply (s := s) (E := E) (B := B) t x i
  set F := s.lorentzForce E B t x with hFdef
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hgF (i : Fin 3) : HasGrowthDegree (fun v => g v * F v i) (k + 1) := hg.mul (hF i)
  have hk : k + 1 + 4 ≤ N := by omega
  have h1 (i : Fin 3) := hf.integrable_fderiv_mul (hgF i) hk t x (e i)
  have h2 (i : Fin 3) := hf.integrable_mul_fderiv (hgF i) hk t x (e i)
  have hparts (i : Fin 3) : ∫ v, g v * F v i * fderiv ℝ (f t x) v (e i) =
      -∫ v, fderiv ℝ (fun v => g v * F v i) v (e i) * f t x v :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h1 i) (h2 i)
      (hf.integrable_mul (hgF i) hk t x)
      (fun v _ => (hgF i).contDiff.differentiable one_ne_zero v)
      (fun v _ => hfc.differentiable one_ne_zero v)
  have hdiv (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ g v (F v) * f t x v =
      ∑ i, fderiv ℝ (fun v => g v * F v i) v (e i) * f t x v := by
    have h0 : ∑ i, fderiv ℝ (fun v => F v i) v (e i) = 0 := sum_deriv_lorentzForce E B t x v
    have hi (i : Fin 3) : fderiv ℝ (fun v => g v * F v i) v (e i) =
        g v * fderiv ℝ (fun v => F v i) v (e i) + F v i * fderiv ℝ g v (e i) := by
      rw [fderiv_fun_mul (hg.contDiff.differentiable one_ne_zero v)
        ((hF i).contDiff.differentiable one_ne_zero v)]
      rfl
    rw [← Finset.sum_mul]
    simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, zero_add]
    rw [fderiv_apply_eq_sum]
  simp only [mul_fderiv_eq_sum, hdiv]
  rw [integral_finsetSum _ fun i _ => h2 i, integral_finsetSum _ fun i _ => h1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hparts i

/-!

## B. The balance equation for a moment

-/

/-- The kinetic equation multiplied by a weight `g` of the velocity, solved for the collision term.
-/
private lemma IsKineticSolution.mul_collision_eq
    (h : s.IsKineticSolution E B C f) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : g v * C t x v =
      g v * ∂ₜ (fun t => f t x v) t + ∑ j, g v * v j * ∂[j] (fun x => f t x v) x +
        s.mass⁻¹ * (g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v)) := by
  rw [← h.equation t x v, vlasovOperator]
  simp only [Fin.sum_univ_three]
  ring

/-- The moments of the collision term of a solution of the kinetic equation exist. -/
lemma IsKineticSolution.integrable_mul_collision
    (h : s.IsKineticSolution E B C f) (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    Integrable fun v => g v * C t x v := by
  simp only [h.mul_collision_eq]
  exact ((hf.integrable_mul_deriv_time hg (by omega) t x).add
    (integrable_finsetSum Finset.univ fun j _ =>
      hf.integrable_mul_deriv_space (hg.mul_apply j) (by omega) t x j)).add
      ((integrable_mul_fderiv_lorentzForce hf hg hkN t x).const_mul _)

/-- The balance equation for the moment `∫ g f dv` of a solution of the kinetic equation with
collision term `C`. -/
lemma IsKineticSolution.moment_equation
    (h : s.IsKineticSolution E B C f) (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∫ v, g v * f t x v) t + ∑ j, ∂[j] (fun x => ∫ v, g v * v j * f t x v) x =
      s.mass⁻¹ * (∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v) +
        ∫ v, g v * C t x v := by
  have hk : k + 1 + 4 ≤ N := by omega
  have hI1 := hf.integrable_mul_deriv_time hg (by omega) t x
  have hI2 (j : Fin 3) := hf.integrable_mul_deriv_space (hg.mul_apply j) hk t x j
  have hI2s := integrable_finsetSum Finset.univ fun j _ => hI2 j
  have hI3 := integrable_mul_fderiv_lorentzForce (s := s) (E := E) (B := B) hf hg hkN
    t x
  simp only [h.mul_collision_eq]
  rw [integral_add (by exact hI1.add hI2s) (hI3.const_mul _), integral_add hI1 hI2s,
    integral_finsetSum _ fun j _ => hI2 j, integral_const_mul,
    integral_mul_fderiv_lorentzForce hf hg hkN,
    hf.deriv_time_moment hg (by omega)]
  simp only [fun j => hf.deriv_space_moment (hg.mul_apply j) hk t x j]
  ring

/-!

## C. The balances of particles, momentum and energy

-/

/-- The balance of particles. The density changes by the divergence of the particle flux and by the
number of particles created in collisions. -/
lemma IsKineticSolution.continuity
    (h : s.IsKineticSolution E B C f) (hf : HasDecayingVelocities f N)
    (hN : 5 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => density (f t x)) t + (∇ ⬝ fun x => particleFlux (f t x)) x = ∫ v, C t x v := by
  have hm := h.moment_equation hf (HasGrowthDegree.const 1) (by omega) t x
  simp only [one_mul, fderiv_fun_const, _root_.zero_apply, zero_mul,
    integral_zero, mul_zero, zero_add] at hm
  exact hm

/-- The mean Lorentz force on the particles per unit volume. -/
lemma integral_lorentzForce_mul (hf : HasDecayingVelocities f N) (hN : 5 ≤ N)
    (t : Time) (x : Space) (i : Fin 3) : ∫ v, s.lorentzForce E B t x v i * f t x v =
      s.charge * (density (f t x) * E t x i + (particleFlux (f t x) ⨯ₑ₃ B t x) i) := by
  have h0 : Integrable (f t x) := by
    simpa using hf.integrable_mul (HasGrowthDegree.const 1) (by omega) t x
  have hv (j : Fin 3) : Integrable fun v => v j * f t x v :=
    hf.integrable_mul (HasGrowthDegree.apply j) (by omega) t x
  have hd : ∫ v, f t x v = density (f t x) := rfl
  have hp (j : Fin 3) : particleFlux (f t x) j = ∫ v, v j * f t x v := rfl
  have key (a b c : ℝ) (j k : Fin 3) : ∫ v, s.charge * (a + (v j * b - v k * c)) * f t x v =
      s.charge * (density (f t x) * a +
        (particleFlux (f t x) j * b - particleFlux (f t x) k * c)) := by
    have hi (v : EuclideanSpace ℝ (Fin 3)) : s.charge * (a + (v j * b - v k * c)) * f t x v =
        s.charge * a * f t x v +
          (s.charge * b * (v j * f t x v) - s.charge * c * (v k * f t x v)) := by
      ring
    simp only [hi]
    rw [integral_add (h0.const_mul _) (by exact ((hv j).const_mul _).sub ((hv k).const_mul _)),
      integral_sub ((hv j).const_mul _) ((hv k).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hd, hp, hp]
    ring
  fin_cases i <;>
  simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two, key]

/-- The balance of momentum. The momentum density changes by the divergence of the momentum flux, by
the electric and magnetic force and by collisions. -/
lemma IsKineticSolution.momentum_balance
    (h : s.IsKineticSolution E B C f) (hf : HasDecayingVelocities f N)
    (hN : 6 ≤ N) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => s.mass * particleFlux (f t x) i) t +
        ∑ j, ∂[j] (fun x => momentumFlux (f t x) s.mass i j) x =
      s.charge * (density (f t x) * E t x i + (particleFlux (f t x) ⨯ₑ₃ B t x) i) +
        ∫ v, s.mass * v i * C t x v := by
  have hfd (v w : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * v i) v w = s.mass * w i := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * v i)
        (s.mass • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
    rw [h1.fderiv]
    rfl
  have hm := h.moment_equation hf ((HasGrowthDegree.apply i).const_mul s.mass)
    (by omega) t x
  simp only [hfd, mul_assoc, integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero,
    integral_lorentzForce_mul hf (show 5 ≤ N by omega)] at hm
  simp only [mul_assoc, integral_const_mul]
  simp only [momentumFlux, Matrix.of_apply, mul_assoc]
  exact hm

/-- The balance of energy. The kinetic energy density changes by the divergence of the energy flux,
by the work of the electric field on the particles and by collisions. -/
lemma IsKineticSolution.energy_balance
    (h : s.IsKineticSolution E B C f) (hf : HasDecayingVelocities f N)
    (hN : 7 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => kineticEnergyDensity (f t x) s.mass) t +
        (∇ ⬝ fun x => energyFlux (f t x) s.mass) x =
      s.charge * ⟪E t x, particleFlux (f t x)⟫_ℝ + ∫ v, s.kineticEnergy v * C t x v := by
  have hfd (v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ s.kineticEnergy v (s.lorentzForce E B t x v) * f t x v =
        s.mass * (s.charge * (E t x 0 * (v 0 * f t x v) + E t x 1 * (v 1 * f t x v) +
          E t x 2 * (v 2 * f t x v))) := by
    rw [(hasFDerivAt_kineticEnergy v).fderiv, _root_.smul_apply, innerSL_apply_apply,
      real_inner_comm, inner_lorentzForce_velocity, inner_eq_three, smul_eq_mul]
    ring
  have hv (j : Fin 3) : Integrable fun v => E t x j * (v j * f t x v) :=
    (hf.integrable_mul (HasGrowthDegree.apply j) (by omega) t x).const_mul _
  have hm := h.moment_equation hf (HasGrowthDegree.kineticEnergy s) (by omega) t x
  simp only [hfd] at hm
  rw [integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero, integral_const_mul,
    integral_add (by exact (hv 0).add (hv 1)) (hv 2), integral_add (hv 0) (hv 1),
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  rw [inner_eq_three]
  exact hm

end ClassicalMechanics.ChargedParticle
