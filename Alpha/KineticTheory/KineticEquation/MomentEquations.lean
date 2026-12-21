/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.VelocityDistribution.Moments
public import Alpha.KineticTheory.KineticEquation.LorentzForce
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Alpha.SpaceAndTime.Space.CrossProduct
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

The distribution function is taken to be continuously differentiable, and to vanish for all speeds
above a fixed bound. This makes every integral finite and justifies the differentiation under the
integral and the integration by parts. A Maxwellian does not satisfy this hypothesis.

## ii. Key results

- `KineticTheory.HasBoundedVelocities` : The regularity assumed of the distribution function.
- `KineticTheory.IsKineticSolution.moment_equation` : The balance equation for any moment.
- `KineticTheory.IsKineticSolution.continuity` : The balance of particles.
- `KineticTheory.IsKineticSolution.momentum_balance` : The balance of momentum.
- `KineticTheory.IsKineticSolution.energy_balance` : The balance of kinetic energy.

## iii. Table of contents

- A. Regularity of the distribution function
- B. Derivatives of moments
- C. The force term
- D. The balance equation for a moment
- E. The balances of particles, momentum and energy

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the moment
  equations. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

namespace KineticTheory

/-!

## A. Regularity of the distribution function

-/

/-- The distribution function `f(t, x, v)` is continuously differentiable and vanishes at all speeds
above `R`. -/
structure HasBoundedVelocities (f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) :
    Prop where
  /-- The distribution function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 ↿f
  /-- The distribution function vanishes at speeds above `R`. -/
  eq_zero : ∀ t x v, R < ‖v‖ → f t x v = 0

namespace HasBoundedVelocities

variable {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The distribution function is zero at velocities outside the ball that contains its support. -/
private lemma eq_zero_of_notMem (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ Metric.closedBall 0 R) : f t x v = 0 :=
  h.eq_zero t x v (by simpa using hv)

/-- The distribution function at fixed time and position is continuously differentiable. -/
lemma contDiff_velocity (h : HasBoundedVelocities f R) (t : Time) (x : Space) :
    ContDiff ℝ 1 (f t x) :=
  h.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The distribution function at fixed time and position has compact support. -/
lemma hasCompactSupport (h : HasBoundedVelocities f R) (t : Time) (x : Space) :
    HasCompactSupport (f t x) :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun _ hv => h.eq_zero_of_notMem t x hv

/-- All moments with continuous weights exist. -/
lemma integrable_mul (h : HasBoundedVelocities f R) (hg : Continuous g) (t : Time) (x : Space) :
    Integrable fun v => g v * f t x v :=
  (hg.mul (h.contDiff_velocity t x).continuous).integrable_of_hasCompactSupport
    (h.hasCompactSupport t x).mul_left

/-!

## B. Derivatives of moments

-/

/-- The product of a weight and the distribution function at a fixed position is continuously
differentiable in time and velocity. -/
private lemma contDiff_mul_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (x : Space) :
    ContDiff ℝ 1 fun p : Time × EuclideanSpace ℝ (Fin 3) => g p.2 * f p.1 x p.2 :=
  (hg.comp contDiff_snd).mul
    (h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

/-- The product of a weight and the distribution function at a fixed time is continuously
differentiable in position and velocity. -/
private lemma contDiff_mul_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time) :
    ContDiff ℝ 1 fun p : Space × EuclideanSpace ℝ (Fin 3) => g p.2 * f t p.1 p.2 :=
  (hg.comp contDiff_snd).mul
    (h.contDiff.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))

/-- The weighted time derivative of the distribution function is the derivative of the product with
the weight. -/
private lemma mul_deriv_time (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) :
    g v * ∂ₜ (fun t => f t x v) t = fderiv ℝ (fun t => g v * f t x v) t 1 := by
  have hd : DifferentiableAt ℝ (fun t => f t x v) t :=
    ((h.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := (x, v))))).differentiable
      one_ne_zero) t
  rw [fderiv_const_mul hd, Time.deriv_eq]
  rfl

/-- The weighted derivative of the distribution function in the position is the derivative of the
product with the weight. -/
private lemma mul_deriv_space (h : HasBoundedVelocities f R) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    g v * ∂[j] (fun x => f t x v) x = fderiv ℝ (fun x => g v * f t x v) x (basis j) := by
  have hd : DifferentiableAt ℝ (fun x => f t x v) x :=
    ((h.contDiff.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero) x
  rw [fderiv_const_mul hd, Space.deriv_eq]
  rfl

/-- The moments of the time derivative of the distribution function exist. -/
lemma integrable_mul_deriv_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) : Integrable fun v => g v * ∂ₜ (fun t => f t x v) t := by
  simp only [h.mul_deriv_time]
  exact integrable_fderiv_parameter_apply (h.contDiff_mul_time hg x) (isCompact_closedBall 0 R)
    (fun t v hv => by simp [h.eq_zero_of_notMem t x hv]) t 1

/-- The moments of the space derivatives of the distribution function exist. -/
lemma integrable_mul_deriv_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) (j : Fin 3) : Integrable fun v => g v * ∂[j] (fun x => f t x v) x := by
  simp only [h.mul_deriv_space]
  exact integrable_fderiv_parameter_apply (h.contDiff_mul_space hg t) (isCompact_closedBall 0 R)
    (fun x v hv => by simp [h.eq_zero_of_notMem t x hv]) x (basis j)

/-- The time derivative of a moment is the moment of the time derivative. -/
lemma deriv_time_moment (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) : ∂ₜ (fun t => ∫ v, g v * f t x v) t = ∫ v, g v * ∂ₜ (fun t => f t x v) t := by
  simp only [h.mul_deriv_time]
  rw [Time.deriv_eq]
  exact fderiv_integral_apply_of_contDiff_of_isCompact (h.contDiff_mul_time hg x)
    (isCompact_closedBall 0 R) (fun t v hv => by simp [h.eq_zero_of_notMem t x hv]) t 1

/-- The space derivative of a moment is the moment of the space derivative. -/
lemma deriv_space_moment (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time)
    (x : Space) (j : Fin 3) :
    ∂[j] (fun x => ∫ v, g v * f t x v) x = ∫ v, g v * ∂[j] (fun x => f t x v) x := by
  simp only [h.mul_deriv_space]
  rw [Space.deriv_eq]
  exact fderiv_integral_apply_of_contDiff_of_isCompact (h.contDiff_mul_space hg t)
    (isCompact_closedBall 0 R) (fun x v hv => by simp [h.eq_zero_of_notMem t x hv]) x (basis j)

/-- A moment is a differentiable function of time. -/
lemma differentiable_moment_time (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (x : Space) : Differentiable ℝ fun t => ∫ v, g v * f t x v := fun t =>
  (hasFDerivAt_integral_of_contDiff_of_isCompact (h.contDiff_mul_time hg x)
    (isCompact_closedBall 0 R) (fun t v hv => by simp [h.eq_zero_of_notMem t x hv])
      t).differentiableAt

/-- A moment is a differentiable function of position. -/
lemma differentiable_moment_space (h : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (t : Time) : Differentiable ℝ fun x => ∫ v, g v * f t x v := fun x =>
  (hasFDerivAt_integral_of_contDiff_of_isCompact (h.contDiff_mul_space hg t)
    (isCompact_closedBall 0 R) (fun x v hv => by simp [h.eq_zero_of_notMem t x hv])
      x).differentiableAt

end HasBoundedVelocities

end KineticTheory

namespace ClassicalMechanics.ChargedParticle

open KineticTheory

variable {s : ChargedParticle} {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}

/-!

## C. The force term

-/

/-- A component of the Lorentz force is a smooth function of the velocity. -/
lemma contDiff_lorentzForce_apply (t : Time) (x : Space) (i : Fin 3) :
    ContDiff ℝ 1 fun v => s.lorentzForce E B t x v i := by
  fin_cases i <;>
  simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
  fun_prop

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

/-- The partial derivatives of a continuously differentiable function of the velocity are
continuous. -/
private lemma continuous_fderiv_single {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ 1 h)
    (i : Fin 3) : Continuous fun v => fderiv ℝ h v (EuclideanSpace.single i 1) :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The moment of `F ⬝ ∂f/∂v` with the Lorentz force `F` is found by integration by parts. -/
lemma integral_mul_fderiv_lorentzForce (hf : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (t : Time) (x : Space) :
    ∫ v, g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) =
      -∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v := by
  have hfc := hf.contDiff_velocity t x
  have hcs := hf.hasCompactSupport t x
  have hF (i : Fin 3) := contDiff_lorentzForce_apply (s := s) (E := E) (B := B) t x i
  set F := s.lorentzForce E B t x with hFdef
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hgF (i : Fin 3) : ContDiff ℝ 1 fun v => g v * F v i := hg.mul (hF i)
  have hint {a b : EuclideanSpace ℝ (Fin 3) → ℝ} (ha : Continuous a) (hb : Continuous b)
      (hbs : HasCompactSupport b) : Integrable fun v => a v * b v :=
    (ha.mul hb).integrable_of_hasCompactSupport hbs.mul_left
  have hparts (i : Fin 3) : ∫ v, g v * F v i * fderiv ℝ (f t x) v (e i) =
      -∫ v, fderiv ℝ (fun v => g v * F v i) v (e i) * f t x v :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint (continuous_fderiv_single (hgF i) i) hfc.continuous hcs)
      (hint (hgF i).continuous (continuous_fderiv_single hfc i) (hcs.fderiv_apply ℝ (e i)))
      (hint (hgF i).continuous hfc.continuous hcs)
      (fun v _ => (hgF i).differentiable one_ne_zero v)
      (fun v _ => hfc.differentiable one_ne_zero v)
  have hl (v : EuclideanSpace ℝ (Fin 3)) : g v * fderiv ℝ (f t x) v (F v) =
      ∑ i, g v * F v i * fderiv ℝ (f t x) v (e i) := by
    rw [fderiv_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hdiv (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ g v (F v) * f t x v =
      ∑ i, fderiv ℝ (fun v => g v * F v i) v (e i) * f t x v := by
    have h0 : ∑ i, fderiv ℝ (fun v => F v i) v (e i) = 0 := sum_deriv_lorentzForce E B t x v
    have hi (i : Fin 3) : fderiv ℝ (fun v => g v * F v i) v (e i) =
        g v * fderiv ℝ (fun v => F v i) v (e i) + F v i * fderiv ℝ g v (e i) := by
      rw [fderiv_fun_mul (hg.differentiable one_ne_zero v) ((hF i).differentiable one_ne_zero v)]
      rfl
    rw [← Finset.sum_mul]
    simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, zero_add]
    rw [fderiv_apply_eq_sum]
  simp only [hl, hdiv]
  rw [integral_finsetSum _ fun i _ =>
      hint (hgF i).continuous (continuous_fderiv_single hfc i) (hcs.fderiv_apply ℝ (e i)),
    integral_finsetSum _ fun i _ =>
      hint (continuous_fderiv_single (hgF i) i) hfc.continuous hcs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hparts i

/-!

## D. The balance equation for a moment

-/

/-- The moments of `F ⬝ ∂f/∂v` with the Lorentz force `F` exist. -/
lemma integrable_mul_fderiv_lorentzForce (hf : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g)
    (t : Time) (x : Space) :
    Integrable fun v => g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v) := by
  have hfc := hf.contDiff_velocity t x
  have hL : Continuous fun v => s.lorentzForce E B t x v :=
    (contDiff_euclidean.mpr (contDiff_lorentzForce_apply t x)).continuous
  refine (hg.continuous.mul ((hfc.continuous_fderiv one_ne_zero).clm_apply
    hL)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
  refine ((hf.hasCompactSupport t x).fderiv (𝕜 := ℝ)).mono' fun v hv => subset_tsupport _ ?_
  intro h0
  exact hv (by simp [h0])

/-- The moments of the collision term of a solution of the kinetic equation exist. -/
lemma _root_.KineticTheory.IsKineticSolution.integrable_mul_collision
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f) (hf : HasBoundedVelocities f R)
    (hg : ContDiff ℝ 1 g) (t : Time) (x : Space) : Integrable fun v => g v * C t x v := by
  have hgv (j : Fin 3) : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) => g v * v j :=
    hg.mul (by fun_prop)
  have hC (v : EuclideanSpace ℝ (Fin 3)) : g v * C t x v =
      g v * ∂ₜ (fun t => f t x v) t + ∑ j, g v * v j * ∂[j] (fun x => f t x v) x +
        s.mass⁻¹ * (g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v)) := by
    rw [← h.equation t x v, kineticDeriv]
    simp only [smul_eq_mul, Fin.sum_univ_three]
    ring
  simp only [hC]
  exact ((hf.integrable_mul_deriv_time hg t x).add
    (integrable_finsetSum Finset.univ fun j _ => hf.integrable_mul_deriv_space (hgv j) t x j)).add
      ((integrable_mul_fderiv_lorentzForce hf hg t x).const_mul _)

/-- The balance equation for the moment `∫ g f dv` of a solution of the kinetic equation with
collision term `C`. -/
lemma _root_.KineticTheory.IsKineticSolution.moment_equation
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f)
    (hf : HasBoundedVelocities f R) (hg : ContDiff ℝ 1 g) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∫ v, g v * f t x v) t + ∑ j, ∂[j] (fun x => ∫ v, g v * v j * f t x v) x =
      s.mass⁻¹ * (∫ v, fderiv ℝ g v (s.lorentzForce E B t x v) * f t x v) +
        ∫ v, g v * C t x v := by
  have hgv (j : Fin 3) : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) => g v * v j :=
    hg.mul (by fun_prop)
  have hC (v : EuclideanSpace ℝ (Fin 3)) : g v * C t x v =
      g v * ∂ₜ (fun t => f t x v) t + ∑ j, g v * v j * ∂[j] (fun x => f t x v) x +
        s.mass⁻¹ * (g v * fderiv ℝ (f t x) v (s.lorentzForce E B t x v)) := by
    rw [← h.equation t x v, kineticDeriv]
    simp only [smul_eq_mul, Fin.sum_univ_three]
    ring
  have hI1 := hf.integrable_mul_deriv_time hg t x
  have hI2 (j : Fin 3) := hf.integrable_mul_deriv_space (hgv j) t x j
  have hI2s := integrable_finsetSum Finset.univ fun j _ => hI2 j
  have hI3 := integrable_mul_fderiv_lorentzForce (s := s) (E := E) (B := B) hf hg t x
  simp only [hC]
  rw [integral_add (by exact hI1.add hI2s) (hI3.const_mul _), integral_add hI1 hI2s,
    integral_finsetSum _ fun j _ => hI2 j, integral_const_mul,
    integral_mul_fderiv_lorentzForce hf hg, hf.deriv_time_moment hg]
  simp only [fun j => hf.deriv_space_moment (hgv j) t x j]
  ring

end ClassicalMechanics.ChargedParticle

namespace KineticTheory

/-!

## E. The balances of particles, momentum and energy

-/

/-- The particle flux `∫ v f dv`, defined by components. -/
noncomputable def _root_.KineticTheory.VelocityDistribution.particleFlux
    (f : VelocityDistribution) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ v, v i * f v

/-- The particle flux is the product of the density and the mean velocity. -/
lemma _root_.KineticTheory.VelocityDistribution.particleFlux_eq {f : VelocityDistribution}
    (hn : density f ≠ 0) :
    particleFlux f = density f • meanVelocity f := by
  ext i
  exact integral_apply_mul hn i

end KineticTheory

namespace ClassicalMechanics.ChargedParticle

open KineticTheory

variable {s : ChargedParticle} {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
  {E : ElectricField} {B : MagneticField}

/-- The balance of particles. The density changes by the divergence of the particle flux and by
the number of particles created in collisions. -/
lemma _root_.KineticTheory.IsKineticSolution.continuity
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f)
    (hf : HasBoundedVelocities f R) (t : Time) (x : Space) :
    ∂ₜ (fun t => density (f t x)) t + (∇ ⬝ fun x => particleFlux (f t x)) x = ∫ v, C t x v := by
  have hm := h.moment_equation hf (g := fun _ => 1) contDiff_const t x
  simp only [one_mul, fderiv_fun_const, _root_.zero_apply, zero_mul,
    integral_zero, mul_zero, zero_add] at hm
  exact hm

/-- The mean Lorentz force on the particles per unit volume. -/
lemma integral_lorentzForce_mul (hf : HasBoundedVelocities f R) (t : Time) (x : Space)
    (i : Fin 3) : ∫ v, s.lorentzForce E B t x v i * f t x v =
      s.charge * (density (f t x) * E t x i + (particleFlux (f t x) ⨯ₑ₃ B t x) i) := by
  have h0 : Integrable (f t x) := by
    simpa using hf.integrable_mul continuous_const (g := fun _ => 1) t x
  have hv (j : Fin 3) : Integrable fun v => v j * f t x v :=
    hf.integrable_mul (by fun_prop) t x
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
lemma _root_.KineticTheory.IsKineticSolution.momentum_balance
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f)
    (hf : HasBoundedVelocities f R) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => s.mass * particleFlux (f t x) i) t +
        ∑ j, ∂[j] (fun x => momentumFlux (f t x) s.mass i j) x =
      s.charge * (density (f t x) * E t x i + (particleFlux (f t x) ⨯ₑ₃ B t x) i) +
        ∫ v, s.mass * v i * C t x v := by
  have hg : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) => s.mass * v i := by fun_prop
  have hfd (v w : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * v i) v w = s.mass * w i := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * v i)
        (s.mass • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
    rw [h1.fderiv]
    rfl
  have hm := h.moment_equation hf hg t x
  simp only [hfd, mul_assoc, integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero,
    integral_lorentzForce_mul hf] at hm
  simp only [mul_assoc, integral_const_mul]
  simp only [momentumFlux, Matrix.of_apply, mul_assoc]
  exact hm

/-- The balance of energy. The kinetic energy density changes by the divergence of the energy flux,
by the work of the electric field on the particles and by collisions. -/
lemma _root_.KineticTheory.IsKineticSolution.energy_balance
    (h : IsKineticSolution s.mass (s.lorentzForce E B) C f)
    (hf : HasBoundedVelocities f R) (t : Time) (x : Space) :
    ∂ₜ (fun t => kineticEnergyDensity (f t x) s.mass) t +
        (∇ ⬝ fun x => energyFlux (f t x) s.mass) x =
      s.charge * ⟪E t x, particleFlux (f t x)⟫_ℝ + ∫ v, s.kineticEnergy v * C t x v := by
  have hg : ContDiff ℝ 1 s.kineticEnergy := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hfd (v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ s.kineticEnergy v (s.lorentzForce E B t x v) * f t x v =
        s.mass * (s.charge * (E t x 0 * (v 0 * f t x v) + E t x 1 * (v 1 * f t x v) +
          E t x 2 * (v 2 * f t x v))) := by
    rw [(hasFDerivAt_kineticEnergy v).fderiv, _root_.smul_apply, innerSL_apply_apply,
      real_inner_comm, inner_lorentzForce_velocity, inner_eq_three, smul_eq_mul]
    ring
  have hv (j : Fin 3) : Integrable fun v => E t x j * (v j * f t x v) :=
    (hf.integrable_mul (by fun_prop) t x).const_mul _
  have hm := h.moment_equation hf hg t x
  simp only [hfd] at hm
  rw [integral_const_mul, inv_mul_cancel_left₀ s.mass_ne_zero, integral_const_mul,
    integral_add (by exact (hv 0).add (hv 1)) (hv 2), integral_add (hv 0) (hv 1),
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  rw [inner_eq_three]
  exact hm

end ClassicalMechanics.ChargedParticle
