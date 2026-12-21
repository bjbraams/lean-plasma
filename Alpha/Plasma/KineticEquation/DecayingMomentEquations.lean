/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.KineticEquation.DecayingVelocities
public import Alpha.Plasma.KineticEquation.VlasovMaxwell
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import Alpha.SpaceAndTime.Space.CrossProduct
/-!

# Moment equations and conservation laws for decaying distribution functions

Balance equations for velocity moments when the distribution decays fast enough.

## i. Overview

The balance equation of the moment `∫ g f dv` follows from the kinetic equation by integration over
velocity. The derivatives in time and position are taken out of the integral, and the term with the
Lorentz force is integrated by parts. This file justifies these steps for distribution functions
that decay at large velocities as a power of `1 + |v|`. The flux of the moment and the force
contain one more factor of the velocity than the weight `g`. If `g` grows as `(1 + |v|)ᵏ`, then the
rate `(1 + |v|)⁻ᴺ` with `k + 5 ≤ N` is sufficient.

The balances of particles, momentum and energy require the rates 5, 6 and 7. The same rates are
sufficient for the conservation of charge, momentum and energy in the Vlasov–Maxwell system.

The collision term `C` is only assumed to be the right-hand side of the kinetic equation. Its
moments then exist as a consequence of the decay of `f`.

## ii. Key results

- `KineticTheory.IsKineticSolution.moment_equation_of_decaying` : The balance equation for a
  general moment.
- `KineticTheory.IsKineticSolution.continuity_of_decaying`,
  `KineticTheory.IsKineticSolution.momentum_balance_of_decaying`,
  `KineticTheory.IsKineticSolution.energy_balance_of_decaying` : The balances of particles, momentum
  and energy.
- `Plasma.charge_conservation_of_decaying` : The conservation of charge.
- `Plasma.IsVlasovMaxwellSolution.energy_conservation_of_decaying`,
  `Plasma.IsVlasovMaxwellSolution.momentum_conservation_of_decaying` : The conservation of energy
  and momentum in the Vlasov–Maxwell system.

## iii. Table of contents

- A. The force term
- B. The balance equation for a moment
- C. The balances of particles, momentum and energy
- D. Conservation laws of the Vlasov–Maxwell system

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the moment
  equations. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open KineticTheory
open Electromagnetism.ThreeDimension
open TimeAndSpace
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

namespace Plasma

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable {s : ChargedParticle} {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {N k : ℕ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}

/-!

## A. The force term

-/

/-- The components of the Lorentz force grow linearly with the velocity. -/
lemma hasPolynomialGrowth_lorentzForce_apply (t : Time) (x : Space) (i : Fin 3) :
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
private lemma fderiv_apply_eq_sum' {h : EuclideanSpace ℝ (Fin 3) → ℝ}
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
  rw [fderiv_apply_eq_sum', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- The moments of `F ⬝ ∂f/∂v` with the Lorentz force `F` exist. -/
lemma integrable_mul_fderiv_lorentzForce_of_decaying (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    Integrable fun v => g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) := by
  simp only [mul_fderiv_eq_sum]
  exact integrable_finsetSum _ fun i _ => hf.integrable_mul_fderiv
    (hg.mul (hasPolynomialGrowth_lorentzForce_apply t x i)) (by omega) t x _

/-- The moment of `F ⬝ ∂f/∂v` with the Lorentz force `F` is found by integration by parts. -/
lemma integral_mul_fderiv_lorentzForce_of_decaying (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    ∫ v, g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) =
      -∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v := by
  have hfc := hf.contDiff_velocity t x
  have hF (i : Fin 3) := hasPolynomialGrowth_lorentzForce_apply (s := s) (E := E) (B := B) t x i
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
    rw [fderiv_apply_eq_sum']
  simp only [mul_fderiv_eq_sum, hdiv]
  rw [integral_finsetSum _ fun i _ => h2 i, integral_finsetSum _ fun i _ => h1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hparts i

/-!

## B. The balance equation for a moment

-/

/-- The kinetic equation multiplied by a weight `g` of the velocity, solved for the collision term.
-/
private lemma _root_.KineticTheory.IsKineticSolution.mul_collision_eq
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : g v * C t x v =
      g v * ∂ₜ (fun t => f t x v) t + ∑ j, g v * v j * ∂[j] (fun x => f t x v) x +
        s.mass⁻¹ * (g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v)) := by
  rw [← h.equation t x v, kineticDeriv]
  simp only [smul_eq_mul, Fin.sum_univ_three]
  ring

/-- The moments of the collision term of a solution of the kinetic equation exist. -/
lemma _root_.KineticTheory.IsKineticSolution.integrable_mul_collision_of_decaying
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    Integrable fun v => g v * C t x v := by
  simp only [h.mul_collision_eq]
  exact ((hf.integrable_mul_deriv_time hg (by omega) t x).add
    (integrable_finsetSum Finset.univ fun j _ =>
      hf.integrable_mul_deriv_space (hg.mul_apply j) (by omega) t x j)).add
      ((integrable_mul_fderiv_lorentzForce_of_decaying hf hg hkN t x).const_mul _)

/-- The balance equation for the moment `∫ g f dv` of a solution of the kinetic equation with
collision term `C`, for a decaying distribution function. -/
lemma _root_.KineticTheory.IsKineticSolution.moment_equation_of_decaying
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasDecayingVelocities f N)
    (hg : HasGrowthDegree g k) (hkN : k + 5 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∫ v, g v * f t x v) t + ∑ j, ∂[j] (fun x => ∫ v, g v * v j * f t x v) x =
      s.mass⁻¹ * (∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v) +
        ∫ v, g v * C t x v := by
  have hk : k + 1 + 4 ≤ N := by omega
  have hI1 := hf.integrable_mul_deriv_time hg (by omega) t x
  have hI2 (j : Fin 3) := hf.integrable_mul_deriv_space (hg.mul_apply j) hk t x j
  have hI2s := integrable_finsetSum Finset.univ fun j _ => hI2 j
  have hI3 := integrable_mul_fderiv_lorentzForce_of_decaying (s := s) (E := E) (B := B) hf hg hkN
    t x
  simp only [h.mul_collision_eq]
  rw [integral_add (by exact hI1.add hI2s) (hI3.const_mul _), integral_add hI1 hI2s,
    integral_finsetSum _ fun j _ => hI2 j, integral_const_mul,
    integral_mul_fderiv_lorentzForce_of_decaying hf hg hkN,
    hf.deriv_time_moment hg (by omega)]
  simp only [fun j => hf.deriv_space_moment (hg.mul_apply j) hk t x j]
  ring

/-!

## C. The balances of particles, momentum and energy

-/

/-- The balance of particles for a decaying distribution function. -/
lemma _root_.KineticTheory.IsKineticSolution.continuity_of_decaying
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasDecayingVelocities f N)
    (hN : 5 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => density (f t x)) t + (∇ ⬝ fun x => particleFlux (f t x)) x = ∫ v, C t x v := by
  have hm := h.moment_equation_of_decaying hf (HasGrowthDegree.const 1) (by omega) t x
  simp only [one_mul, fderiv_fun_const, _root_.zero_apply, zero_mul,
    integral_zero, mul_zero, zero_add] at hm
  exact hm

/-- The mean Lorentz force on the particles per unit volume, for a decaying distribution
function. -/
lemma integral_lorentzForce_mul_of_decaying (hf : HasDecayingVelocities f N) (hN : 5 ≤ N)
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

/-- The balance of momentum for a decaying distribution function. -/
lemma _root_.KineticTheory.IsKineticSolution.momentum_balance_of_decaying
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasDecayingVelocities f N)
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
  have hm := h.moment_equation_of_decaying hf ((HasGrowthDegree.apply i).const_mul s.mass)
    (by omega) t x
  simp only [hfd, mul_assoc, integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero,
    integral_lorentzForce_mul_of_decaying hf (show 5 ≤ N by omega)] at hm
  simp only [mul_assoc, integral_const_mul]
  simp only [momentumFlux, Matrix.of_apply, mul_assoc]
  exact hm

/-- The balance of energy for a decaying distribution function. -/
lemma _root_.KineticTheory.IsKineticSolution.energy_balance_of_decaying
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasDecayingVelocities f N)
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
  have hm := h.moment_equation_of_decaying hf (HasGrowthDegree.kineticEnergy s) (by omega) t x
  simp only [hfd] at hm
  rw [integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero, integral_const_mul,
    integral_add (by exact (hv 0).add (hv 1)) (hv 2), integral_add (hv 0) (hv 1),
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  rw [inner_eq_three]
  exact hm

end ClassicalMechanics.ChargedParticle

namespace Plasma

/-!

## D. Conservation laws of the Vlasov–Maxwell system

-/

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → ChargedParticle}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}
  {N : ℕ}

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
lemma charge_conservation_of_decaying {C : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ∀ i, IsKineticSolution (s i).mass ((s i).lorentzForce E B) (C i) (f i))
    (hC : ∀ i t x, ∫ v, C i t x v = 0) (hf : ∀ i, HasDecayingVelocities (f i) N)
    (hN : 5 ≤ N) (t : Time)
    (x : Space) : ∂ₜ (fun t => kineticChargeDensity s f t x) t +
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
  rw [← mul_add, (h i).continuity_of_decaying (hf i) hN, hC, mul_zero]

/-- The conservation of energy in the Vlasov–Maxwell system. The sum of the kinetic energy density
of all species and the energy density of the fields changes only by the divergence of the total
energy flux. -/
lemma IsVlasovMaxwellSolution.energy_conservation_of_decaying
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
  have hi (i : ι) := (h.vlasov i).isKineticSolution.energy_balance_of_decaying (hf i) hN t x
  simp only [mul_zero, integral_zero, add_zero] at hi
  have hJ : ⟪kineticCurrentDensity s f t x, E t x⟫_ℝ =
      ∑ i, (s i).charge * ⟪E t x, particleFlux (f i t x)⟫_ℝ := by
    rw [real_inner_comm]
    simp only [kineticCurrentDensity, inner_sum, real_inner_smul_right]
  rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib, hP, hJ]
  simp only [hi, add_neg_cancel]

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
lemma IsVlasovMaxwellSolution.momentum_conservation_of_decaying
    (h : IsVlasovMaxwellSolution 𝓕 s f E B) (hf : ∀ i, HasDecayingVelocities (f i) N) (hN : 6 ≤ N)
    (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => ∑ a, (s a).mass * particleFlux (f a t x) i) t +
        ∂ₜ (fun t => 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i) t =
      ∑ j, ∂[j] (fun x => maxwellStress 𝓕 E B t x i j) x -
        ∑ a, ∑ j, ∂[j] (fun x => momentumFlux (f a t x) (s a).mass i j) x := by
  have hK (a : ι) : DifferentiableAt ℝ (fun t => (s a).mass * particleFlux (f a t x) i) t :=
    ((hf a).differentiable_moment_time (HasGrowthDegree.apply i) (by omega) x t).const_mul _
  have hb (a : ι) := (h.vlasov a).isKineticSolution.momentum_balance_of_decaying (hf a) hN t x i
  simp only [mul_zero, integral_zero, add_zero] at hb
  have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hb a
  rw [sum_lorentzForce, Finset.sum_add_distrib, ← deriv_time_sum hK] at hsum
  rw [h.evolution.momentum_balance (h.gauss t x) (h.div_magneticField t x) i]
  linarith

end Plasma
