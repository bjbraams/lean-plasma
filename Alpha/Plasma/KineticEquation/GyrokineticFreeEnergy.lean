/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.PeriodicPlane.CircleAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The free energy of electrostatic gyrokinetic turbulence

The balance of the free energy of small fluctuations in a plasma slab.

## i. Overview

The plasma fills a slab with a uniform magnetic field `B` that is nearly perpendicular to the
periodic plane of the coordinates `x` and `y`. The perturbations may vary rapidly in this plane on
the scale of the gyroradius. For each species the nonadiabatic part of the perturbed distribution
function is the Maxwellian distribution times a function `h` of the guiding center, the time and the
velocities `v∥` and `v⊥`. With the potential `φ` and the gyroaverage `⟨φ⟩` over the circle with
radius `v⊥ / Ω` the gyrokinetic equation is

`∂h/∂t + v∥ ∇∥ h + (1 / B) [⟨φ⟩, h] = (q / T) ∂⟨φ⟩/∂t + S`.

The bracket is the advection by the gyroaveraged electric drift. The term `S` contains the gradients
of the background and the collisions. The potential follows from quasineutrality,
`∑ q ∫ ⟨h⟩ = ∑ (n q² / T) φ`, with integrals over the velocities with the weight of the Maxwellian
distribution. The gyroaverage here is at a fixed position of the particle.

The free energy is `W = ∑ (T / 2) ∫∫ h² - ∑ (n q² / (2 T)) ∫ φ²`. The streaming and the advection do
not change it, and

`dW/dt = ∑ T ∫∫ h S`.

The proof uses that the two gyroaverages, of the potential at the guiding center and of `h` at the
position of the particle, are adjoint operators. The work of `∂⟨φ⟩/∂t` on `h` is then the rate of
change of the second term of the free energy.

The direction of the magnetic field in the plane is given by two small constants. The derivative
along the field is the corresponding derivative in the plane.

## ii. Key results

- `Plasma.GyrokineticSpecies` : The parameters of a species.
- `Plasma.IsGyrokineticSlab` : The gyrokinetic equation and quasineutrality.
- `Plasma.gyrokineticFreeEnergy` : The free energy.
- `Plasma.IsGyrokineticSlab.hasDerivAt_freeEnergy` : The balance of the free energy.

## iii. Table of contents

- A. The equations
- B. Integrals over the velocities
- C. The balance of the free energy

## iv. References

* A. J. Brizard and T. S. Hahm, Foundations of nonlinear gyrokinetic theory.
  [ref: brizard_hahm_2007]
-/

@[expose] public section

namespace Plasma

open MeasureTheory PeriodicPlane Function

/-!

## A. The equations

-/

/-- The parameters of a species in the gyrokinetic equation. The velocities `(v∥, v⊥)` have the
distribution `weight`, which is the Maxwellian distribution of the background. Its total mass is the
density. -/
structure GyrokineticSpecies where
  /-- The charge `q`. -/
  charge : ℝ
  /-- The temperature `T` as an energy. -/
  temperature : ℝ
  /-- The gyrofrequency `Ω`. -/
  gyrofrequency : ℝ
  /-- The distribution of the background in the velocities `(v∥, v⊥)`. -/
  weight : Measure (ℝ × ℝ)
  /-- The temperature is positive. -/
  temperature_pos : 0 < temperature
  /-- The distribution of the velocities has a finite total mass. -/
  isFiniteMeasure_weight : IsFiniteMeasure weight

attribute [instance] GyrokineticSpecies.isFiniteMeasure_weight

/-- The density of a species. -/
noncomputable def GyrokineticSpecies.density (σ : GyrokineticSpecies) : ℝ :=
  σ.weight.real Set.univ

/-- The gyroaverage for the velocities `v = (v∥, v⊥)`, the average over the circle with radius
`v⊥ / Ω`. -/
noncomputable def GyrokineticSpecies.gyroaverage (σ : GyrokineticSpecies) (v : ℝ × ℝ) :
    PeriodicPlane →ₗ[ℝ] PeriodicPlane := circleAverage (v.2 / σ.gyrofrequency)

/-- The derivative along a magnetic field with the direction `(a, c, 1)` for small `a` and `c`. -/
noncomputable def parallelDerivative (a c : ℝ) (f : PeriodicPlane) : PeriodicPlane :=
  a • dx f + c • dy f

variable {ι : Type*} [Fintype ι]

/-- The functions `h` of the species and the velocities and the potential `φ` satisfy the
electrostatic gyrokinetic equations in a slab with the magnetic field `B` and the source `S`. -/
structure IsGyrokineticSlab (σ : ι → GyrokineticSpecies) (B a c : ℝ)
    (h S : ι → ℝ × ℝ → PeriodicPlane) (φ : PeriodicPlane) : Prop where
  /-- The gyrokinetic equation. -/
  equation : ∀ i v, dt (h i v) + v.1 • parallelDerivative a c (h i v) +
    B⁻¹ • bracket ((σ i).gyroaverage v φ) (h i v) =
      ((σ i).charge / (σ i).temperature) • dt ((σ i).gyroaverage v φ) + S i v
  /-- Quasineutrality. -/
  quasineutral : ∀ q, ∑ i, (σ i).charge * ∫ v, (σ i).gyroaverage v (h i v) q ∂(σ i).weight =
    (∑ i, (σ i).density * (σ i).charge ^ 2 / (σ i).temperature) * φ q
  /-- The function `h` is continuous in all variables. -/
  continuous : ∀ i, Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => h i p.1 p.2
  /-- The time derivative of `h` is continuous in all variables. -/
  continuous_dt : ∀ i, Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => dt (h i p.1) p.2
  /-- The function `h` and its time derivative are bounded, locally uniformly in time, by a function
  of the velocities that is square integrable for the background. They may grow with the velocity,
  for example like the kinetic energy. -/
  bounded : ∀ i t, ∃ G : ℝ × ℝ → ℝ, MemLp G 2 (σ i).weight ∧ ∀ s ∈ Metric.ball t 1, ∀ v x y,
    |h i v (s, x, y)| ≤ G v ∧ |dt (h i v) (s, x, y)| ≤ G v

/-- The free energy `∑ (T / 2) ∫∫ h² - ∑ (n q² / (2 T)) ∫ φ²`. -/
noncomputable def gyrokineticFreeEnergy (σ : ι → GyrokineticSpecies)
    (h : ι → ℝ × ℝ → PeriodicPlane) (φ : PeriodicPlane) (t : ℝ) : ℝ :=
  ∑ i, (σ i).temperature / 2 * ∫ v, PeriodicPlane.integral t (h i v * h i v) ∂(σ i).weight -
    (∑ i, (σ i).density * (σ i).charge ^ 2 / (σ i).temperature) / 2 *
      PeriodicPlane.integral t (φ * φ)

/-!

## B. Integrals over the velocities

-/

/-- A bound for the integral over the plane. -/
private lemma abs_integral_le {f : PeriodicPlane} {t C : ℝ} (hf : ∀ x y, |f (t, x, y)| ≤ C) :
    |PeriodicPlane.integral t f| ≤ (2 * Real.pi) ^ 2 * C := by
  have h1 (x : ℝ) : ‖∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y)‖ ≤ C * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hf x y
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    fun x _ => h1 x
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at h2
  rw [PeriodicPlane.integral_apply]
  linarith

/-- A function on the periodic plane is bounded at a fixed time. -/
private lemma exists_abs_le (f : PeriodicPlane) (t : ℝ) : ∃ M, ∀ x y, |f (t, x, y)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((0, 0) : ℝ × ℝ))
    (b := (2 * Real.pi, 2 * Real.pi))).exists_bound_of_continuousOn
      (f.contDiff.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (t, p.1, p.2))).continuousOn
  refine ⟨M, fun x y => ?_⟩
  obtain ⟨x', hx', hx⟩ := Periodic.exists_mem_Ico₀ (f := fun x => f (t, x, y))
    (fun x => f.periodic_x t x y) Real.two_pi_pos x
  obtain ⟨y', hy', hy⟩ := Periodic.exists_mem_Ico₀ (f := fun y => f (t, x', y))
    (fun y => f.periodic_y t x' y) Real.two_pi_pos y
  rw [hx, hy]
  exact hM (x', y') ⟨⟨hx'.1, hy'.1⟩, ⟨hx'.2.le, hy'.2.le⟩⟩

/-- The integral over the plane is continuous in a parameter. -/
private lemma continuous_integral {g : ℝ × ℝ → PeriodicPlane}
    (hg : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => g p.1 p.2) (t : ℝ) :
    Continuous fun v => PeriodicPlane.integral t (g v) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (v : ℝ × ℝ) x => ∫ y in (0 : ℝ)..2 * Real.pi, g v (t, x, y)) ?_ _ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : (ℝ × ℝ) × ℝ) y => g p.1 (t, p.2, y)) ?_ _ _
  exact hg.comp (by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1, t, p.1.2, p.2))

/-- The order of an integral over velocities and an integral over an interval. -/
private lemma integral_integral_swap' (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {G : ℝ × ℝ → ℝ → ℝ} (hG : Continuous (uncurry G)) {C : ℝ × ℝ → ℝ} (hCi : Integrable C ν)
    (hC : ∀ v x, |G v x| ≤ C v) :
    ∫ v, (∫ x in (0 : ℝ)..2 * Real.pi, G v x) ∂ν =
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ v, G v x ∂ν := by
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine integral_integral_swap ?_
  exact (hCi.comp_fst (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).mono' hG.aestronglyMeasurable
    (.of_forall fun p => hC p.1 p.2)

/-- The integral over the plane and the integral over velocities in the opposite order. -/
private lemma integral_velocity_integral (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {g : ℝ × ℝ → PeriodicPlane} (hg : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => g p.1 p.2)
    {t : ℝ} {C : ℝ × ℝ → ℝ} (hCi : Integrable C ν) (hC : ∀ v x y, |g v (t, x, y)| ≤ C v) :
    ∫ v, PeriodicPlane.integral t (g v) ∂ν =
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, ∫ v, g v (t, x, y) ∂ν := by
  have hc : Continuous (uncurry fun v x => ∫ y in (0 : ℝ)..2 * Real.pi, g v (t, x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) y => g p.1 (t, p.2, y))
      (hg.comp (by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        (p.1.1, t, p.1.2, p.2))) _ _
  have h1 : ∫ v, PeriodicPlane.integral t (g v) ∂ν = ∫ x in (0 : ℝ)..2 * Real.pi, ∫ v,
      (∫ y in (0 : ℝ)..2 * Real.pi, g v (t, x, y)) ∂ν := by
    refine integral_integral_swap' ν hc (hCi.mul_const |2 * Real.pi - 0|) fun v x => ?_
    exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => g v (t, x, y))
      fun y _ => (Real.norm_eq_abs _).trans_le (hC v x y)
  rw [h1]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact integral_integral_swap' ν (hg.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
    (p.1, t, x, p.2))) hCi fun v y => hC v x y

/-!

## C. The balance of the free energy

-/

namespace IsGyrokineticSlab

variable {σ : ι → GyrokineticSpecies} {B a c : ℝ} {h S : ι → ℝ × ℝ → PeriodicPlane}
  {φ : PeriodicPlane}

/-- The balance at fixed velocities. The streaming along the field and the advection do not
contribute. The gyroaverage acts on `h` in the term with the time derivative of the potential. -/
lemma integral_mul_dt (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) (v : ℝ × ℝ) (t : ℝ) :
    PeriodicPlane.integral t (h i v * dt (h i v)) = (σ i).charge / (σ i).temperature *
      PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) +
        PeriodicPlane.integral t (h i v * S i v) := by
  have h1 : dt (h i v) = ((σ i).charge / (σ i).temperature) • dt ((σ i).gyroaverage v φ) + S i v -
      v.1 • parallelDerivative a c (h i v) -
        B⁻¹ • bracket ((σ i).gyroaverage v φ) (h i v) := by
    rw [← hs.equation i v]
    abel
  have hx : PeriodicPlane.integral t (h i v * dx (h i v)) = 0 := by
    have h2 : (2 : ℝ) • (h i v * dx (h i v)) = dx (h i v * h i v) := by rw [dx_mul, two_smul]
    have h3 := congrArg (PeriodicPlane.integral t) h2
    rw [map_smul, integral_dx, smul_eq_mul] at h3
    linarith
  have hy : PeriodicPlane.integral t (h i v * dy (h i v)) = 0 := by
    have h2 : (2 : ℝ) • (h i v * dy (h i v)) = dy (h i v * h i v) := by rw [dy_mul, two_smul]
    have h3 := congrArg (PeriodicPlane.integral t) h2
    rw [map_smul, integral_dy, smul_eq_mul] at h3
    linarith
  have hadj : PeriodicPlane.integral t (h i v * dt ((σ i).gyroaverage v φ)) =
      PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) := by
    rw [GyrokineticSpecies.gyroaverage, ← circleAverage_dt, integral_mul_circleAverage]
  rw [h1]
  simp only [parallelDerivative, mul_sub, mul_add, mul_smul_comm, smul_add, map_sub, map_add,
    map_smul, hx, hy, hadj, integral_mul_bracket_self_right, smul_eq_mul, mul_zero, add_zero,
    sub_zero]

/-- The gyroaverages of `h` are continuous in all variables. -/
private lemma continuous_gyroaverage (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) :
    Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => (σ i).gyroaverage p.1 (h i p.1) p.2 :=
  continuous_circleAverage (r := fun v => v.2 / (σ i).gyrofrequency) (hs.continuous i)
    (by fun_prop)

/-- A bound for `h`, its time derivative and its gyroaverage at one time. -/
private lemma exists_bound (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) (t : ℝ) :
    ∃ C : ℝ × ℝ → ℝ, MemLp C 2 (σ i).weight ∧ (∀ v, 0 ≤ C v) ∧ ∀ s ∈ Metric.ball t 1, ∀ v x y,
      |h i v (s, x, y)| ≤ C v ∧ |dt (h i v) (s, x, y)| ≤ C v ∧
        |(σ i).gyroaverage v (h i v) (s, x, y)| ≤ C v := by
  obtain ⟨C, hCm, hC⟩ := hs.bounded i t
  have h0 (v : ℝ × ℝ) := (hC t (Metric.mem_ball_self one_pos) v 0 0).1
  exact ⟨C, hCm, fun v => (abs_nonneg _).trans (h0 v), fun s hst v x y => ⟨(hC s hst v x y).1,
    (hC s hst v x y).2,
    abs_circleAverage_le (fun x y => (hC s hst v x y).1) _ _ _⟩⟩

/-- A product of two functions with a square integrable bound has an integrable bound. -/
private lemma integrable_bound {ν : Measure (ℝ × ℝ)} {C : ℝ × ℝ → ℝ} (hC : MemLp C 2 ν) :
    Integrable (fun v => (2 * Real.pi) ^ 2 * (C v * C v)) ν := by
  simpa only [← pow_two] using hC.integrable_sq.const_mul ((2 * Real.pi) ^ 2)

/-- The rate of change of `∫∫ h²`. -/
private lemma hasDerivAt_integral_sq (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) (t : ℝ) :
    HasDerivAt (fun t => ∫ v, PeriodicPlane.integral t (h i v * h i v) ∂(σ i).weight)
      (2 * ∫ v, PeriodicPlane.integral t (h i v * dt (h i v)) ∂(σ i).weight) t := by
  obtain ⟨C, hCm, hC0, hC⟩ := hs.exists_bound i t
  have hd (v : ℝ × ℝ) (s : ℝ) : HasDerivAt (fun s => PeriodicPlane.integral s (h i v * h i v))
      (2 * PeriodicPlane.integral s (h i v * dt (h i v))) s := by
    have h1 := hasDerivAt_integral (h i v * h i v) s
    rwa [dt_mul, map_add, ← two_mul] at h1
  have hsq (s : ℝ) : Continuous fun v => PeriodicPlane.integral s (h i v * h i v) :=
    continuous_integral ((hs.continuous i).mul (hs.continuous i)) s
  have hm (s : ℝ) : Continuous fun v => PeriodicPlane.integral s (h i v * dt (h i v)) :=
    continuous_integral ((hs.continuous i).mul (hs.continuous_dt i)) s
  have hb (s : ℝ) (hst : s ∈ Metric.ball t 1) (v : ℝ × ℝ) :
      |PeriodicPlane.integral s (h i v * dt (h i v))| ≤ (2 * Real.pi) ^ 2 * (C v * C v) :=
    abs_integral_le fun x y => by
      rw [PeriodicPlane.mul_apply, abs_mul]
      exact mul_le_mul (hC s hst v x y).1 (hC s hst v x y).2.1 (abs_nonneg _) (hC0 v)
  have hb' (v : ℝ × ℝ) :
      |PeriodicPlane.integral t (h i v * h i v)| ≤ (2 * Real.pi) ^ 2 * (C v * C v) :=
    abs_integral_le fun x y => by
      have h1 := (hC t (Metric.mem_ball_self one_pos) v x y).1
      rw [PeriodicPlane.mul_apply, abs_mul]
      exact mul_le_mul h1 h1 (abs_nonneg _) (hC0 v)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (σ i).weight)
    (F := fun s v => PeriodicPlane.integral s (h i v * h i v))
    (F' := fun s v => 2 * PeriodicPlane.integral s (h i v * dt (h i v)))
    (bound := fun v => 2 * ((2 * Real.pi) ^ 2 * (C v * C v))) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => (hsq s).aestronglyMeasurable)
    ((integrable_bound hCm).mono' (hsq t).aestronglyMeasurable (.of_forall hb'))
    (continuous_const.mul (hm t)).aestronglyMeasurable
    (.of_forall fun v s hst => by
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hb s hst v) two_pos.le)
    ((integrable_bound hCm).const_mul 2) (.of_forall fun v s _ => hd v s)).2
  rwa [integral_const_mul] at h1

/-- The integral of the balance at fixed velocities. -/
private lemma integral_integral_mul_dt (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) (t : ℝ) :
    (σ i).temperature * ∫ v, PeriodicPlane.integral t (h i v * dt (h i v)) ∂(σ i).weight =
      (σ i).charge *
          ∫ v, PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) ∂(σ i).weight +
        (σ i).temperature * ∫ v, PeriodicPlane.integral t (h i v * S i v) ∂(σ i).weight := by
  obtain ⟨C, hCm, hC0, hC⟩ := hs.exists_bound i t
  have hT := (σ i).temperature_pos.ne'
  have hi1 : Integrable (fun v => PeriodicPlane.integral t (h i v * dt (h i v))) (σ i).weight := by
    refine (integrable_bound hCm).mono' (continuous_integral ((hs.continuous i).mul
      (hs.continuous_dt i)) t).aestronglyMeasurable (.of_forall fun v => ?_)
    refine abs_integral_le fun x y => ?_
    have h1 := hC t (Metric.mem_ball_self one_pos) v x y
    rw [PeriodicPlane.mul_apply, abs_mul]
    exact mul_le_mul h1.1 h1.2.1 (abs_nonneg _) (hC0 v)
  have hi2 : Integrable (fun v => PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)))
      (σ i).weight := by
    obtain ⟨M, hM⟩ := exists_abs_le (dt φ) t
    refine (((hCm.integrable one_le_two).const_mul M).const_mul ((2 * Real.pi) ^ 2)).mono'
      (continuous_integral (((dt φ).contDiff.continuous.comp continuous_snd).mul
        (hs.continuous_gyroaverage i)) t).aestronglyMeasurable (.of_forall fun v => ?_)
    refine abs_integral_le fun x y => ?_
    rw [PeriodicPlane.mul_apply, abs_mul]
    exact mul_le_mul (hM x y) (hC t (Metric.mem_ball_self one_pos) v x y).2.2 (abs_nonneg _)
      ((abs_nonneg _).trans (hM 0 0))
  have h2 (v : ℝ × ℝ) : PeriodicPlane.integral t (h i v * S i v) =
      PeriodicPlane.integral t (h i v * dt (h i v)) -
      (σ i).charge / (σ i).temperature *
        PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) := by
    rw [hs.integral_mul_dt i v t]
    ring
  simp only [h2]
  rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul]
  field_simp
  ring

/-- The sum over the species of the work on the gyroaverages of `h`, by quasineutrality. -/
private lemma sum_charge_mul_integral (hs : IsGyrokineticSlab σ B a c h S φ) (t : ℝ) :
    ∑ i, (σ i).charge *
        ∫ v, PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) ∂(σ i).weight =
      (∑ i, (σ i).density * (σ i).charge ^ 2 / (σ i).temperature) *
        PeriodicPlane.integral t (φ * dt φ) := by
  have hmem := Metric.mem_ball_self (x := t) one_pos
  set K : ι → ℝ × ℝ → ℝ := fun i p => ∫ v, (σ i).gyroaverage v (h i v) (t, p.1, p.2) ∂(σ i).weight
  have hK (i : ι) : Continuous (K i) := by
    obtain ⟨C, hCm, -, hC⟩ := hs.exists_bound i t
    have hc := hs.continuous_gyroaverage i
    refine continuous_of_dominated (bound := C) (fun p => ?_)
      (fun p => .of_forall fun v => (hC t hmem v p.1 p.2).2.2) (hCm.integrable one_le_two)
      (.of_forall fun v => ?_)
    · exact (hc.comp (by fun_prop : Continuous fun v : ℝ × ℝ =>
        (v, t, p.1, p.2))).aestronglyMeasurable
    · exact hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (v, t, p.1, p.2))
  have hφ : Continuous fun p : ℝ × ℝ => dt φ (t, p.1, p.2) :=
    (dt φ).contDiff.continuous.comp (by fun_prop)
  obtain ⟨M, hM⟩ := exists_abs_le (dt φ) t
  have h1 (i : ι) : (σ i).charge *
      ∫ v, PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) ∂(σ i).weight =
        ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
          dt φ (t, x, y) * ((σ i).charge * K i (x, y)) := by
    obtain ⟨C, hCm, -, hC⟩ := hs.exists_bound i t
    rw [integral_velocity_integral (σ i).weight (((dt φ).contDiff.continuous.comp
      continuous_snd).mul (hs.continuous_gyroaverage i))
        ((hCm.integrable one_le_two).const_mul M) fun v x y => by
        rw [PeriodicPlane.mul_apply, abs_mul]
        exact mul_le_mul (hM x y) (hC t hmem v x y).2.2 (abs_nonneg _)
          ((abs_nonneg _).trans (hM 0 0)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [PeriodicPlane.mul_apply, integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact mul_left_comm _ _ _
  have hi (i : ι) : Continuous fun p : ℝ × ℝ => dt φ (t, p.1, p.2) * ((σ i).charge * K i p) :=
    hφ.mul (continuous_const.mul (hK i))
  simp only [h1]
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => dt φ (t, x, y) * ((σ i).charge * K i (x, y))) (hi i) _ _).intervalIntegrable
        _ _, PeriodicPlane.integral_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hy (i : ι) : IntervalIntegrable (fun y => dt φ (t, x, y) * ((σ i).charge * K i (x, y)))
      volume 0 (2 * Real.pi) :=
    ((hi i).comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum fun i _ => hy i,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have h2 := hs.quasineutral (t, x, y)
  rw [← Finset.mul_sum, PeriodicPlane.mul_apply, ← mul_assoc, ← h2]
  exact mul_comm _ _

/-- The balance of the free energy. The free energy changes only due to the gradients of the
background and the collisions, which are contained in `S`. -/
lemma hasDerivAt_freeEnergy (hs : IsGyrokineticSlab σ B a c h S φ) (t : ℝ) :
    HasDerivAt (gyrokineticFreeEnergy σ h φ)
      (∑ i, (σ i).temperature * ∫ v, PeriodicPlane.integral t (h i v * S i v) ∂(σ i).weight) t := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hs.hasDerivAt_integral_sq i t).const_mul ((σ i).temperature / 2)
  have h2 := hasDerivAt_integral (φ * φ) t
  rw [dt_mul, map_add, ← two_mul] at h2
  refine (h1.sub (h2.const_mul ((∑ i, (σ i).density * (σ i).charge ^ 2 / (σ i).temperature) /
    2))).congr_deriv ?_
  have h3 (i : ι) : (σ i).temperature / 2 *
      (2 * ∫ v, PeriodicPlane.integral t (h i v * dt (h i v)) ∂(σ i).weight) =
        (σ i).charge *
          ∫ v, PeriodicPlane.integral t (dt φ * (σ i).gyroaverage v (h i v)) ∂(σ i).weight +
          (σ i).temperature * ∫ v, PeriodicPlane.integral t (h i v * S i v) ∂(σ i).weight := by
    rw [← hs.integral_integral_mul_dt i t]
    ring
  simp only [h3, Finset.sum_add_distrib]
  rw [hs.sum_charge_mul_integral t]
  ring

end IsGyrokineticSlab

end Plasma
