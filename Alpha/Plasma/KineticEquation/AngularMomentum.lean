/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.KineticEquation.VlasovMaxwell
public import Physlib.SpaceAndTime.Space.Origin
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The balance of angular momentum

The local balance of angular momentum for a symmetric stress tensor.

## i. Overview

A momentum density `G` that changes by the divergence of a stress tensor `T`, that is
`∂G/∂t = ∇ ⬝ T`, has an angular momentum density `x ⨯ G`. If the stress tensor is symmetric, the
angular momentum changes by the divergence of the torque `x ⨯ T` on surfaces. There are no internal
torques. The total in a volume is constant only without a torque on the boundary.

This applies to the total momentum of particles and fields in the Vlasov–Maxwell system.

## ii. Key results

- `Plasma.angularMomentum_balance` : The balance of angular momentum for a symmetric stress tensor.
- `Plasma.IsVlasovMaxwellSolution.angularMomentum_conservation` : The case of the Vlasov–Maxwell
  system.

## iii. Table of contents

- A. Symmetric stress tensors
- B. The Vlasov–Maxwell system

## iv. References

* J. D. Jackson, Classical Electrodynamics, on the conservation laws of the electromagnetic field.
  [ref: jackson_1998]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open KineticTheory

open Electromagnetism.ThreeDimension

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

/-!

## A. Symmetric stress tensors

-/

/-- The components of the position vector `Space.chartEuclidean 3 x`, which points from the origin
to `x`, are the coordinates of `x`. -/
private lemma chartEuclidean_coord (x : Space) (i : Fin 3) : chartEuclidean 3 x i = x i := by
  simp

/-- The column `T i j`, for fixed `j`, of a tensor as a vector. It is the force per unit area on a
surface with normal in direction `j` if `T` is a stress tensor. -/
noncomputable def stressColumn (T : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => T i j

/-- The balance of angular momentum. If the momentum density `G` changes by the divergence of a
symmetric stress tensor `T`, the angular momentum density `x ⨯ G` changes by the divergence of the
torque `x ⨯ T`. -/
lemma angularMomentum_balance {G : Time → Space → EuclideanSpace ℝ (Fin 3)}
    {T : Time → Space → Matrix (Fin 3) (Fin 3) ℝ} {t : Time} {x : Space}
    (hG : ∀ i, DifferentiableAt ℝ (fun t => G t x i) t)
    (hT : ∀ i j, DifferentiableAt ℝ (fun x => T t x i j) x) (hs : (T t x).transpose = T t x)
    (h : ∀ i, ∂ₜ (fun t => G t x i) t = ∑ j, ∂[j] (fun x => T t x i j) x) (i : Fin 3) :
    ∂ₜ (fun t => (chartEuclidean 3 x ⨯ₑ₃ G t x) i) t =
      ∑ j, ∂[j] (fun x => (chartEuclidean 3 x ⨯ₑ₃ stressColumn (T t x) j) i) x := by
  have hsym (i j : Fin 3) : T t x i j = T t x j i := congrFun (congrFun hs.symm i) j
  have htime (k l : Fin 3) : ∂ₜ (fun t => x k * G t x l - x l * G t x k) t =
      x k * ∂ₜ (fun t => G t x l) t - x l * ∂ₜ (fun t => G t x k) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_sub ((hG l).const_mul _) ((hG k).const_mul _), fderiv_const_mul (hG l),
      fderiv_const_mul (hG k)]
    rfl
  have hx (k : Fin 3) : DifferentiableAt ℝ (fun x : Space => x k) x := by fun_prop
  have hspace (k l j : Fin 3) : ∂[j] (fun x => x k * T t x l j - x l * T t x k j) x =
      x k * ∂[j] (fun x => T t x l j) x + T t x l j * (if j = k then 1 else 0) -
        (x l * ∂[j] (fun x => T t x k j) x + T t x k j * (if j = l then 1 else 0)) := by
    rw [← deriv_component k j x, ← deriv_component l j x]
    simp only [Space.deriv_eq]
    rw [fderiv_fun_sub ((hx k).fun_mul (hT l j)) ((hx l).fun_mul (hT k j)),
      fderiv_fun_mul (hx k) (hT l j), fderiv_fun_mul (hx l) (hT k j)]
    rfl
  have hmain (k l : Fin 3) : ∂ₜ (fun t => x k * G t x l - x l * G t x k) t =
      ∑ j, ∂[j] (fun x => x k * T t x l j - x l * T t x k j) x := by
    rw [htime, h, h]
    simp only [hspace, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsym l k]
    ring
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two, chartEuclidean_coord, stressColumn]
  · exact hmain 1 2
  · exact hmain 2 0
  · exact hmain 0 1

/-!

## B. The Vlasov–Maxwell system

-/

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → ChargedParticle}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}
  {R : Time → ℝ}

/-- The density of the total momentum of the particles and the electromagnetic field. -/
noncomputable def totalMomentumDensity (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (E : ElectricField) (B : MagneticField)
    (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  ∑ a, (s a).mass • particleFlux (f a t x) + 𝓕.ε₀ • (E t x ⨯ₑ₃ B t x)

/-- The total stress tensor of the particles and the electromagnetic field. It is the difference of
the Maxwell stress tensor and the momentum flux of the particles. -/
noncomputable def totalStress (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (E : ElectricField) (B : MagneticField)
    (t : Time) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  maxwellStress 𝓕 E B t x - ∑ a, momentumFlux (f a t x) (s a).mass

/-- The total stress tensor is symmetric. -/
lemma totalStress_transpose (t : Time) (x : Space) :
    (totalStress 𝓕 s f E B t x).transpose = totalStress 𝓕 s f E B t x := by
  have h (a : ι) :
      (momentumFlux (f a t x) (s a).mass).transpose = momentumFlux (f a t x) (s a).mass := by
    ext i j
    simp only [momentumFlux, Matrix.transpose_apply, Matrix.of_apply, mul_comm (_ : ℝ) (_ : ℝ)]
  rw [totalStress, Matrix.transpose_sub, maxwellStress_transpose, Matrix.transpose_sum]
  simp only [h]

/-- The Maxwell stress tensor of differentiable fields is differentiable. -/
private lemma differentiableAt_maxwellStress {t : Time} (hE : Differentiable ℝ (E t))
    (hB : Differentiable ℝ (B t)) (x : Space) (i j : Fin 3) :
    DifferentiableAt ℝ (fun x => maxwellStress 𝓕 E B t x i j) x := by
  simp only [maxwellStress, tensionTensor, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, inner_eq_three]
  split_ifs <;> fun_prop

/-- The conservation of angular momentum in the Vlasov–Maxwell system. The angular momentum of the
particles and the field changes only by the torque of the total stress on surfaces. -/
lemma IsVlasovMaxwellSolution.angularMomentum_conservation
    (h : IsVlasovMaxwellSolution 𝓕 s f E B) (hf : ∀ i, HasBoundedVelocities (f i) R)
    (hE : Differentiable ℝ ↿E) (hB : Differentiable ℝ ↿B) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => (chartEuclidean 3 x ⨯ₑ₃ totalMomentumDensity 𝓕 s f E B t x) i) t =
      ∑ j, ∂[j] (fun x =>
        (chartEuclidean 3 x ⨯ₑ₃ stressColumn (totalStress 𝓕 s f E B t x) j) i) x := by
  have hEt : Differentiable ℝ fun t => E t x :=
    differentiable_fixedPosition hE x
  have hBt : Differentiable ℝ fun t => B t x :=
    differentiable_fixedPosition hB x
  have hEx : Differentiable ℝ (E t) := differentiable_fixedTime hE t
  have hBx : Differentiable ℝ (B t) := differentiable_fixedTime hB t
  have hK (i : Fin 3) : DifferentiableAt ℝ
      (fun t => ∑ a, (s a).mass * particleFlux (f a t x) i) t :=
    DifferentiableAt.fun_sum fun a _ =>
      ((hf a).differentiable_moment_time (g := fun v => v i) (by fun_prop) x t).const_mul _
  have hW (i : Fin 3) : DifferentiableAt ℝ (fun t => 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i) t := by
    fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
      cross_apply_two] <;>
    fun_prop
  have hS (i j : Fin 3) : DifferentiableAt ℝ (fun x => maxwellStress 𝓕 E B t x i j) x :=
    differentiableAt_maxwellStress hEx hBx x i j
  have hM (a : ι) (i j : Fin 3) :
      DifferentiableAt ℝ (fun x => momentumFlux (f a t x) (s a).mass i j) x :=
    ((hf a).differentiable_moment_space (g := fun v => v i * v j) (by fun_prop) t).const_mul _ x
  have hg (t : Time) (i : Fin 3) : totalMomentumDensity 𝓕 s f E B t x i =
      ∑ a, (s a).mass * particleFlux (f a t x) i + 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i := by
    simp [totalMomentumDensity, Finset.sum_apply]
  have hT (x : Space) (i j : Fin 3) : totalStress 𝓕 s f E B t x i j =
      maxwellStress 𝓕 E B t x i j - ∑ a, momentumFlux (f a t x) (s a).mass i j := by
    simp [totalStress, Matrix.sum_apply]
  refine angularMomentum_balance (fun i => ?_) (fun i j => ?_) (totalStress_transpose t x)
    (fun i => ?_) i
  · simp only [hg]
    exact (hK i).fun_add (hW i)
  · simp only [hT]
    exact (hS i j).fun_sub (DifferentiableAt.fun_sum fun a _ => hM a i j)
  · have hm := h.momentum_conservation (fun i => (hf i).hasDecayingVelocities 6) le_rfl t x i
    have h1 : ∂ₜ (fun t => totalMomentumDensity 𝓕 s f E B t x i) t =
        ∂ₜ (fun t => ∑ a, (s a).mass * particleFlux (f a t x) i) t +
          ∂ₜ (fun t => 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i) t := by
      simp only [hg, Time.deriv_eq]
      rw [fderiv_fun_add (hK i) (hW i)]
      rfl
    have h2 (j : Fin 3) : ∂[j] (fun x => totalStress 𝓕 s f E B t x i j) x =
        ∂[j] (fun x => maxwellStress 𝓕 E B t x i j) x -
          ∑ a, ∂[j] (fun x => momentumFlux (f a t x) (s a).mass i j) x := by
      simp only [hT, Space.deriv_eq]
      rw [fderiv_fun_sub (hS i j) (DifferentiableAt.fun_sum fun a _ => hM a i j),
        fderiv_fun_sum fun a _ => hM a i j]
      simp
    rw [h1, hm]
    simp only [h2, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]

end Plasma
