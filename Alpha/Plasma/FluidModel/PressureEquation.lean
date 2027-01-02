/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.FluidModel.MomentumEquation
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The equations for the pressure tensor and the internal energy

The change of the pressure tensor and the internal energy by flow, heat and collisions.

## i. Overview

The second moments of the kinetic equation about the mean velocity give an equation for the pressure
tensor `P` of a species. The pressure changes by compression and shear of the flow, by the
divergence of a tensor of third order, by rotation in the magnetic field and by collisions. The
electric field does not occur.

Half of the trace is the equation for the internal energy,
`(3/2) (∂/∂t + u ⬝ ∇) p + (3/2) p ∇ ⬝ u + P : ∇ u + ∇ ⬝ h = Q`. Here `P : ∇ u` is the work of the
pressure, `h` is the heat flux and `Q` is the heat gained in collisions. The magnetic field does not
occur either.

Both equations are exact. They are not closed, because the third moments are not determined by the
lower ones. The proofs use the moment equation in the frame that moves with the mean velocity at the
given point.

## ii. Key results

- `KineticTheory.VelocityDistribution.heatFluxTensor` : The third moments about the mean velocity.
- `ClassicalMechanics.ChargedParticle.IsKineticSolution.pressureTensor_equation` : The equation
  for the pressure tensor.
- `ClassicalMechanics.ChargedParticle.IsKineticSolution.internalEnergy_equation` : The equation
  for the internal energy.

## iii. Table of contents

- A. Moments about a fixed velocity
- B. Differentiability of the moments
- C. The moment of the force
- D. The equation for the pressure tensor
- E. The equation for the internal energy

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on moment
  equations. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 36, for the equation for
  the internal energy of a species. [ref: beresnyak_2023]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

namespace KineticTheory

variable {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ} {s : ChargedParticle}

/-!

## A. Moments about a fixed velocity

-/

/-- The heat flux tensor `m ∫ (v - u) (v - u) (v - u) f dv`, where `u` is the mean velocity. -/
noncomputable def VelocityDistribution.heatFluxTensor
    (f : VelocityDistribution) (s : ChargedParticle) (i j k : Fin 3) : ℝ :=
  s.mass * ∫ v, (v i - meanVelocity f i) * (v j - meanVelocity f j) * (v k - meanVelocity f k) * f v

namespace HasBoundedVelocities

/-- The moment of a sum of two weights is the sum of the moments. -/
private lemma integral_add_mul (hf : HasBoundedVelocities f R) (t : Time) (x : Space)
    {g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ v, (g v + h v) * f t x v = (∫ v, g v * f t x v) + ∫ v, h v * f t x v := by
  simp only [add_mul]
  exact integral_add (hf.integrable_mul hg t x) (hf.integrable_mul hh t x)

/-- A constant factor in the weight is a factor of the moment. -/
private lemma integral_const_mul_mul (c : ℝ) (g φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ v, c * g v * φ v = c * ∫ v, g v * φ v := by
  simp only [mul_assoc, integral_const_mul]

/-- The first moment about the mean velocity is zero. -/
private lemma integral_central_first (hf : HasBoundedVelocities f R) {t : Time} {x : Space}
    (hn : density (f t x) ≠ 0) (i : Fin 3) :
    ∫ v, (v i - meanVelocity (f t x) i) * f t x v = 0 := by
  have h0 : Integrable (f t x) := by
    simpa using hf.integrable_mul (g := fun _ => 1) continuous_const t x
  simp only [sub_mul]
  rw [integral_sub (hf.integrable_mul (by fun_prop) t x) (h0.const_mul _), integral_const_mul,
    integral_apply_mul hn, mul_comm]
  exact sub_self _

/-- The second moment about a velocity `a` in terms of the pressure tensor. -/
lemma integral_second_moment (hf : HasBoundedVelocities f R) {t : Time} {x : Space}
    (hn : density (f t x) ≠ 0) (s : ChargedParticle) (a : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ∫ v, s.mass * ((v i - a i) * (v j - a j)) * f t x v = pressureTensor (f t x) s.mass i j +
      s.mass * density (f t x) * ((meanVelocity (f t x) i - a i) *
        (meanVelocity (f t x) j - a j)) := by
  set u := meanVelocity (f t x) with hu
  have h1 (i : Fin 3) : ∫ v, (v i - u i) * f t x v = 0 := hf.integral_central_first hn i
  have h0 : ∫ v, (1 : ℝ) * f t x v = density (f t x) := by simp only [one_mul]; rfl
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * ((v i - a i) * (v j - a j)) * f t x v) =
      fun v => (s.mass * ((v i - u i) * (v j - u j)) + (s.mass * (u j - a j) * (v i - u i) +
        (s.mass * (u i - a i) * (v j - u j) +
          s.mass * ((u i - a i) * (u j - a j)) * 1))) * f t x v := by
    funext v
    ring
  rw [hpt]
  rw [hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop), integral_const_mul_mul,
    integral_const_mul_mul, integral_const_mul_mul, integral_const_mul_mul, h1, h1, h0,
    pressureTensor_apply]
  ring

/-- The third moment about a velocity `a` in two of the factors, in terms of the heat flux
tensor. -/
lemma integral_third_moment (hf : HasBoundedVelocities f R) {t : Time} {x : Space}
    (hn : density (f t x) ≠ 0) (s : ChargedParticle) (a : EuclideanSpace ℝ (Fin 3))
      (i j k : Fin 3) :
    ∫ v, s.mass * ((v i - a i) * (v j - a j)) * v k * f t x v =
      heatFluxTensor (f t x) s i j k +
        (meanVelocity (f t x) i - a i) * pressureTensor (f t x) s.mass j k +
        (meanVelocity (f t x) j - a j) * pressureTensor (f t x) s.mass i k +
        meanVelocity (f t x) k * pressureTensor (f t x) s.mass i j +
        s.mass * density (f t x) * ((meanVelocity (f t x) i - a i) *
          (meanVelocity (f t x) j - a j)) * meanVelocity (f t x) k := by
  set u := meanVelocity (f t x) with hu
  have h1 (i : Fin 3) : ∫ v, (v i - u i) * f t x v = 0 := hf.integral_central_first hn i
  have h0 : ∫ v, (1 : ℝ) * f t x v = density (f t x) := by simp only [one_mul]; rfl
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) =>
      s.mass * ((v i - a i) * (v j - a j)) * v k * f t x v) =
      fun v => (s.mass * ((v i - u i) * (v j - u j) * (v k - u k)) +
        (s.mass * (u i - a i) * ((v j - u j) * (v k - u k)) +
        (s.mass * (u j - a j) * ((v i - u i) * (v k - u k)) +
        (s.mass * u k * ((v i - u i) * (v j - u j)) +
        (s.mass * (u j - a j) * u k * (v i - u i) + (s.mass * (u i - a i) * u k * (v j - u j) +
        (s.mass * (u i - a i) * (u j - a j) * (v k - u k) +
          s.mass * ((u i - a i) * (u j - a j)) * u k * 1))))))) * f t x v := by
    funext v
    ring
  rw [hpt]
  rw [hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul_mul, h1, h0, pressureTensor_apply, heatFluxTensor, ← hu]
  ring

/-!

## B. Differentiability of the moments

-/

/-- The pressure tensor is a differentiable function of time. -/
lemma differentiable_pressureTensor_time (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (s : ChargedParticle) (x : Space) (i j : Fin 3) :
    Differentiable ℝ fun t => pressureTensor (f t x) s.mass i j := by
  have h (t : Time) := hf.integral_second_moment (hn t x) s 0 i j
  have hd := hf.differentiable_moment_time (g := fun v => s.mass *
    ((v i - (0 : EuclideanSpace ℝ (Fin 3)) i) * (v j - (0 : EuclideanSpace ℝ (Fin 3)) j)))
      (by fun_prop) x
  have hnt := (hf.differentiable_density_and_meanVelocity_time hn x i).1
  have hi := (hf.differentiable_density_and_meanVelocity_time hn x i).2
  have hj := (hf.differentiable_density_and_meanVelocity_time hn x j).2
  simp only [fun t => eq_sub_of_add_eq (h t).symm]
  exact hd.fun_sub ((hnt.const_mul _).fun_mul ((hi.sub_const _).fun_mul (hj.sub_const _)))

/-- The density is a differentiable function of position. -/
lemma differentiable_density_space (hf : HasBoundedVelocities f R) (t : Time) :
    Differentiable ℝ fun x => density (f t x) := by
  simpa [density] using hf.differentiable_moment_space (g := fun _ => 1) contDiff_const t

/-- The pressure tensor is a differentiable function of position. -/
lemma differentiable_pressureTensor_space (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (s : ChargedParticle) (t : Time) (i j : Fin 3) :
    Differentiable ℝ fun x => pressureTensor (f t x) s.mass i j := by
  have h (x : Space) := hf.integral_second_moment (hn t x) s 0 i j
  have hd := hf.differentiable_moment_space (g := fun v => s.mass *
    ((v i - (0 : EuclideanSpace ℝ (Fin 3)) i) * (v j - (0 : EuclideanSpace ℝ (Fin 3)) j)))
      (by fun_prop) t
  have hi := (hf.differentiable_flux_and_meanVelocity_space hn t i).2
  have hj := (hf.differentiable_flux_and_meanVelocity_space hn t j).2
  simp only [fun x => eq_sub_of_add_eq (h x).symm]
  exact hd.fun_sub (((hf.differentiable_density_space t).const_mul _).fun_mul
    ((hi.sub_const _).fun_mul (hj.sub_const _)))

/-- The heat flux tensor is a differentiable function of position. -/
lemma differentiable_heatFluxTensor_space (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (s : ChargedParticle) (t : Time) (i j k : Fin 3) :
    Differentiable ℝ fun x => heatFluxTensor (f t x) s i j k := by
  have h (x : Space) := hf.integral_third_moment (hn t x) s 0 i j k
  have hd := hf.differentiable_moment_space (g := fun v => s.mass *
    ((v i - (0 : EuclideanSpace ℝ (Fin 3)) i) * (v j - (0 : EuclideanSpace ℝ (Fin 3)) j)) * v k)
      (by fun_prop) t
  have hu (i : Fin 3) := (hf.differentiable_flux_and_meanVelocity_space hn t i).2
  have hP := hf.differentiable_pressureTensor_space hn s t
  have hden := hf.differentiable_density_space t
  have hsolve (x : Space) : heatFluxTensor (f t x) s i j k = _ - _ - _ - _ - _ :=
    eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq (h x).symm)))
  simp only [hsolve]
  exact (((hd.fun_sub (((hden.const_mul _).fun_mul (((hu i).sub_const _).fun_mul
    ((hu j).sub_const _))).fun_mul (hu k))).fun_sub ((hu k).fun_mul (hP i j))).fun_sub
      (((hu j).sub_const _).fun_mul (hP i k))).fun_sub (((hu i).sub_const _).fun_mul (hP j k))

end HasBoundedVelocities

end KineticTheory

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable {s : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {f C : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ}

/-!

## C. The moment of the force

-/

/-- A column of the pressure tensor, the flux of the momentum component `j`. -/
noncomputable def _root_.KineticTheory.VelocityDistribution.pressureColumn
    (f : VelocityDistribution) (s : ChargedParticle) (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun l => pressureTensor f s.mass l j

/-- The moment of a component of the Lorentz force and a component of the velocity relative to the
mean velocity. The electric field and the mean velocity do not contribute. -/
lemma integral_lorentzForce_mul_central (hf : HasBoundedVelocities f R) {t : Time} {x : Space}
    (hn : density (f t x) ≠ 0) (i j : Fin 3) :
    ∫ v, s.mass * (s.lorentzForce E B t x v i * (v j - meanVelocity (f t x) j)) * f t x v =
      s.charge * (pressureColumn (f t x) s j ⨯ₑ₃ B t x) i := by
  set u := meanVelocity (f t x) with hu
  have key (e b c : ℝ) (l k : Fin 3) :
      ∫ v, s.mass * (s.charge * (e + (v l * b - v k * c)) * (v j - u j)) * f t x v =
        s.charge * (pressureColumn (f t x) s j l * b - pressureColumn (f t x) s j k * c) := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) =>
        s.mass * (s.charge * (e + (v l * b - v k * c)) * (v j - u j)) * f t x v) =
        fun v => (s.mass * s.charge * (e + (u l * b - u k * c)) * (v j - u j) +
          (s.mass * s.charge * b * ((v l - u l) * (v j - u j)) +
            -(s.mass * s.charge * c) * ((v k - u k) * (v j - u j)))) * f t x v := by
      funext v
      ring
    rw [hpt, hf.integral_add_mul t x (by fun_prop) (by fun_prop),
      hf.integral_add_mul t x (by fun_prop) (by fun_prop),
      HasBoundedVelocities.integral_const_mul_mul, HasBoundedVelocities.integral_const_mul_mul,
      HasBoundedVelocities.integral_const_mul_mul, hf.integral_central_first hn]
    simp only [pressureColumn, pressureTensor_apply, ← hu]
    ring
  fin_cases i <;>
  simp only [lorentzForce, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cross_apply_zero, cross_apply_one, cross_apply_two, key]

/-- The derivative of the weight `m (v_i - a_i) (v_j - a_j)` in the direction `w`. -/
private lemma fderiv_central_weight (a v w : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => s.mass * ((v i - a i) * (v j - a j))) v w =
      s.mass * (w i * (v j - a j)) + s.mass * (w j * (v i - a i)) := by
  have h (i : Fin 3) : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i - a i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const _
  rw [(((h i).fun_mul (h j)).const_mul s.mass).fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, PiLp.proj_apply]
  ring

/-!

## D. The equation for the pressure tensor

-/

/-- The derivative of a product with two factors that vanish at the point. -/
private lemma fderiv_mul_of_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A p q : V → ℝ} {z : V} (hA : DifferentiableAt ℝ A z) (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) (hp0 : p z = 0) (hq0 : q z = 0) :
    HasFDerivAt (fun z => A z * (p z * q z)) (0 : V →L[ℝ] ℝ) z := by
  refine (hA.hasFDerivAt.fun_mul (hp.hasFDerivAt.fun_mul hq.hasFDerivAt)).congr_fderiv ?_
  simp [hp0, hq0]

/-- The derivative of the expression for the third moments at a point where `a` and `b` vanish. -/
private lemma fderiv_third {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H a b c P₁ P₂ P₃ A : V → ℝ} {z : V} (hH : DifferentiableAt ℝ H z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (hc : DifferentiableAt ℝ c z)
    (h₁ : DifferentiableAt ℝ P₁ z) (h₂ : DifferentiableAt ℝ P₂ z) (h₃ : DifferentiableAt ℝ P₃ z)
    (hA : DifferentiableAt ℝ A z) (ha0 : a z = 0) (hb0 : b z = 0) (w : V) :
    fderiv ℝ (fun z => H z + a z * P₁ z + b z * P₂ z + c z * P₃ z + A z * (a z * b z) * c z) z w =
      fderiv ℝ H z w + P₁ z * fderiv ℝ a z w + P₂ z * fderiv ℝ b z w +
        (c z * fderiv ℝ P₃ z w + P₃ z * fderiv ℝ c z w) := by
  have h := (((hH.hasFDerivAt.fun_add (ha.hasFDerivAt.fun_mul h₁.hasFDerivAt)).fun_add
    (hb.hasFDerivAt.fun_mul h₂.hasFDerivAt)).fun_add
      (hc.hasFDerivAt.fun_mul h₃.hasFDerivAt)).fun_add
        ((fderiv_mul_of_zero hA ha hb ha0 hb0).fun_mul hc.hasFDerivAt)
  rw [h.fderiv]
  simp [ha0, hb0]

/-- The time derivative of the second moment about the mean velocity at the given point. -/
private lemma deriv_time_second (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0)
    (t : Time) (x : Space) (i j : Fin 3) :
    ∂ₜ (fun t' => ∫ v, s.mass * ((v i - meanVelocity (f t x) i) *
      (v j - meanVelocity (f t x) j)) * f t' x v) t =
        ∂ₜ (fun t => pressureTensor (f t x) s.mass i j) t := by
  simp only [fun t' => hf.integral_second_moment (hn t' x) s (meanVelocity (f t x)) i j,
    Time.deriv_eq]
  have hnt := (hf.differentiable_density_and_meanVelocity_time hn x i).1
  have hi := (hf.differentiable_density_and_meanVelocity_time hn x i).2
  have hj := (hf.differentiable_density_and_meanVelocity_time hn x j).2
  have h0 := fderiv_mul_of_zero (z := t) ((hnt t).const_mul s.mass)
    ((hi t).sub_const (meanVelocity (f t x) i)) ((hj t).sub_const (meanVelocity (f t x) j))
      (sub_self _) (sub_self _)
  rw [((hf.differentiable_pressureTensor_time hn s x i j t).hasFDerivAt.fun_add h0).fderiv,
    add_zero]

/-- The space derivative of the third moment about the mean velocity at the given point. -/
private lemma deriv_space_third (hf : HasBoundedVelocities f R) (hn : ∀ t x, density (f t x) ≠ 0)
    (t : Time) (x : Space) (i j k : Fin 3) :
    ∂[k] (fun x' => ∫ v, s.mass * ((v i - meanVelocity (f t x) i) *
      (v j - meanVelocity (f t x) j)) * v k * f t x' v) x =
        ∂[k] (fun x => heatFluxTensor (f t x) s i j k) x +
          pressureTensor (f t x) s.mass j k * ∂[k] (fun x => meanVelocity (f t x) i) x +
          pressureTensor (f t x) s.mass i k * ∂[k] (fun x => meanVelocity (f t x) j) x +
          (meanVelocity (f t x) k * ∂[k] (fun x => pressureTensor (f t x) s.mass i j) x +
            pressureTensor (f t x) s.mass i j * ∂[k] (fun x => meanVelocity (f t x) k) x) := by
  have hfun := funext fun x' => hf.integral_third_moment (hn t x') s (meanVelocity (f t x)) i j k
  rw [hfun]
  simp only [Space.deriv_eq]
  have hu (i : Fin 3) := (hf.differentiable_flux_and_meanVelocity_space hn t i).2 x
  have hP (i j : Fin 3) := hf.differentiable_pressureTensor_space hn s t i j x
  have h := fderiv_third (hf.differentiable_heatFluxTensor_space hn s t i j k x)
    ((hu i).sub_const (meanVelocity (f t x) i)) ((hu j).sub_const (meanVelocity (f t x) j)) (hu k)
    (hP j k) (hP i k) (hP i j) ((hf.differentiable_density_space t x).const_mul s.mass)
    (sub_self _) (sub_self _) (basis k)
  rw [fderiv_sub_const, fderiv_sub_const] at h
  exact h

/-- The equation for the pressure tensor. The pressure changes by compression and shear of the flow,
by the divergence of the heat flux tensor, by rotation in the magnetic field and by collisions. -/
lemma IsKineticSolution.pressureTensor_equation
    (h : s.IsKineticSolution E B C f) (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (t : Time) (x : Space) (i j : Fin 3) :
    convectiveDeriv (fun t x => meanVelocity (f t x))
        (fun t x => pressureTensor (f t x) s.mass i j) t x +
      pressureTensor (f t x) s.mass i j * (∇ ⬝ fun x => meanVelocity (f t x)) x +
      ∑ k, (pressureTensor (f t x) s.mass j k * ∂[k] (fun x => meanVelocity (f t x) i) x +
        pressureTensor (f t x) s.mass i k * ∂[k] (fun x => meanVelocity (f t x) j) x) +
      ∑ k, ∂[k] (fun x => heatFluxTensor (f t x) s i j k) x =
    s.charge / s.mass * ((pressureColumn (f t x) s j ⨯ₑ₃ B t x) i +
        (pressureColumn (f t x) s i ⨯ₑ₃ B t x) j) +
      ∫ v, s.mass * ((v i - meanVelocity (f t x) i) * (v j - meanVelocity (f t x) j)) *
        C t x v := by
  set a := meanVelocity (f t x) with ha
  have hm := h.moment_equation (hf.hasDecayingVelocities 7)
    (((HasGrowthDegree.apply_sub i (a i)).mul (HasGrowthDegree.apply_sub j (a j))).const_mul s.mass)
    le_rfl t x
  have hc (i : Fin 3) : Continuous fun v => s.lorentzForce E B t x v i :=
    (hasGrowthDegree_lorentzForce_apply t x i).contDiff.continuous
  have hforce : ∫ v, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      s.mass * ((v i - a i) * (v j - a j))) v (s.lorentzForce E B t x v) * f t x v =
        s.charge * (pressureColumn (f t x) s j ⨯ₑ₃ B t x) i +
          s.charge * (pressureColumn (f t x) s i ⨯ₑ₃ B t x) j := by
    simp only [fderiv_central_weight]
    have hw (i j : Fin 3) : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
        s.mass * (s.lorentzForce E B t x v i * (v j - a j)) :=
      continuous_const.mul ((hc i).mul (by fun_prop))
    exact (hf.integral_add_mul t x (hw i j) (hw j i)).trans
      (congrArg₂ (· + ·) (integral_lorentzForce_mul_central hf (hn t x) i j)
        (integral_lorentzForce_mul_central hf (hn t x) j i))
  rw [hforce, deriv_time_second hf hn] at hm
  simp only [ha, deriv_space_third hf hn] at hm
  simp only [convectiveDeriv, Space.div, Fin.sum_univ_three, ← ha] at hm ⊢
  rw [div_eq_inv_mul]
  linear_combination hm

/-!

## E. The equation for the internal energy

-/

/-- The heat flux is half of the contraction of the heat flux tensor. -/
lemma heatFlux_eq_sum (hf : HasBoundedVelocities f R) (t : Time) (x : Space) (k : Fin 3) :
    heatFlux (f t x) s.mass k = (∑ i, heatFluxTensor (f t x) s i i k) / 2 := by
  set u := meanVelocity (f t x) with hu
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) => ‖v - u‖ ^ 2 * (v k - u k) * f t x v) =
      fun v => ((v 0 - u 0) * (v 0 - u 0) * (v k - u k) +
        ((v 1 - u 1) * (v 1 - u 1) * (v k - u k) +
          (v 2 - u 2) * (v 2 - u 2) * (v k - u k))) * f t x v := by
    funext v
    rw [← real_inner_self_eq_norm_sq, inner_eq_three]
    simp only [PiLp.sub_apply]
    ring
  simp only [heatFlux, heatFluxTensor, Fin.sum_univ_three, ← hu]
  rw [hpt, hf.integral_add_mul t x (by fun_prop) (by fun_prop),
    hf.integral_add_mul t x (by fun_prop) (by fun_prop)]
  ring

/-- The derivative of the sum of three functions divided by a constant. -/
private lemma fderiv_add_add_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g₀ g₁ g₂ : V → ℝ} {y : V} (h₀ : DifferentiableAt ℝ g₀ y) (h₁ : DifferentiableAt ℝ g₁ y)
    (h₂ : DifferentiableAt ℝ g₂ y) (c : ℝ) (w : V) :
    fderiv ℝ (fun y => (g₀ y + g₁ y + g₂ y) / c) y w =
      (fderiv ℝ g₀ y w + fderiv ℝ g₁ y w + fderiv ℝ g₂ y w) / c := by
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (h₀.fun_add h₁ |>.fun_add h₂), fderiv_fun_add (h₀.fun_add h₁) h₂,
    fderiv_fun_add h₀ h₁]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The equation for the internal energy `3 p / 2`. It changes by compression, by the work of the
pressure in the moving fluid, by the divergence of the heat flux and by collisions. -/
lemma IsKineticSolution.internalEnergy_equation
    (h : s.IsKineticSolution E B C f) (hf : HasBoundedVelocities f R)
    (hn : ∀ t x, density (f t x) ≠ 0) (t : Time) (x : Space) :
    3 / 2 * convectiveDeriv (fun t x => meanVelocity (f t x))
        (fun t x => pressure (f t x) s.mass) t x +
      3 / 2 * pressure (f t x) s.mass * (∇ ⬝ fun x => meanVelocity (f t x)) x +
      ∑ i, ∑ k, pressureTensor (f t x) s.mass i k * ∂[k] (fun x => meanVelocity (f t x) i) x +
      (∇ ⬝ fun x => heatFlux (f t x) s.mass) x =
    ∫ v, s.mass / 2 * ‖v - meanVelocity (f t x)‖ ^ 2 * C t x v := by
  set u := meanVelocity (f t x) with hu
  have he (i : Fin 3) := h.pressureTensor_equation hf hn t x i i
  have hPt (i : Fin 3) := hf.differentiable_pressureTensor_time hn s x i i t
  have hPx (i : Fin 3) := hf.differentiable_pressureTensor_space hn s t i i x
  have hH (i k : Fin 3) := hf.differentiable_heatFluxTensor_space hn s t i i k x
  have hpt : ∂ₜ (fun t => pressure (f t x) s.mass) t =
      (∂ₜ (fun t => pressureTensor (f t x) s.mass 0 0) t +
        ∂ₜ (fun t => pressureTensor (f t x) s.mass 1 1) t +
        ∂ₜ (fun t => pressureTensor (f t x) s.mass 2 2) t) / 3 := by
    simp only [pressure, Matrix.trace_fin_three, Time.deriv_eq]
    exact fderiv_add_add_div (hPt 0) (hPt 1) (hPt 2) 3 1
  have hpx (k : Fin 3) : ∂[k] (fun x => pressure (f t x) s.mass) x =
      (∂[k] (fun x => pressureTensor (f t x) s.mass 0 0) x +
        ∂[k] (fun x => pressureTensor (f t x) s.mass 1 1) x +
          ∂[k] (fun x => pressureTensor (f t x) s.mass 2 2) x) / 3 := by
    simp only [pressure, Matrix.trace_fin_three, Space.deriv_eq]
    exact fderiv_add_add_div (hPx 0) (hPx 1) (hPx 2) 3 _
  have hhx (k : Fin 3) : ∂[k] (fun x => heatFlux (f t x) s.mass k) x =
      (∂[k] (fun x => heatFluxTensor (f t x) s 0 0 k) x +
        ∂[k] (fun x => heatFluxTensor (f t x) s 1 1 k) x +
          ∂[k] (fun x => heatFluxTensor (f t x) s 2 2 k) x) / 2 := by
    simp only [heatFlux_eq_sum hf, Fin.sum_univ_three, Space.deriv_eq]
    exact fderiv_add_add_div (hH 0 k) (hH 1 k) (hH 2 k) 2 _
  have hsym (i j : Fin 3) : pressureTensor (f t x) s.mass i j = pressureTensor (f t x) s.mass j i :=
    congrFun (congrFun (pressureTensor_transpose (f t x) s.mass) j) i
  have hcol (i : Fin 3) := h.integrable_mul_collision (hf.hasDecayingVelocities 7)
    (((HasGrowthDegree.apply_sub i (u i)).mul (HasGrowthDegree.apply_sub i (u i))).const_mul s.mass)
    le_rfl t x
  have hQ : ∫ v, s.mass / 2 * ‖v - u‖ ^ 2 * C t x v =
      ((∫ v, s.mass * ((v 0 - u 0) * (v 0 - u 0)) * C t x v) +
        (∫ v, s.mass * ((v 1 - u 1) * (v 1 - u 1)) * C t x v) +
          ∫ v, s.mass * ((v 2 - u 2) * (v 2 - u 2)) * C t x v) / 2 := by
    rw [← integral_add (hcol 0) (hcol 1), ← integral_add (by exact (hcol 0).add (hcol 1)) (hcol 2),
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [← real_inner_self_eq_norm_sq, inner_eq_three, PiLp.sub_apply]
    ring
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp only [convectiveDeriv, Space.div, Fin.sum_univ_three, pressureColumn, cross_apply_zero,
    cross_apply_one, cross_apply_two, ← hu] at h0 h1 h2
  simp only [convectiveDeriv, Space.div, Fin.sum_univ_three, hpt, hpx, hhx, hQ, ← hu]
  simp only [pressure, Matrix.trace_fin_three]
  rw [hsym 1 0] at h0
  rw [hsym 2 0] at h0
  rw [hsym 2 1] at h1
  linear_combination (h0 + h1 + h2) / 2

end ClassicalMechanics.ChargedParticle
