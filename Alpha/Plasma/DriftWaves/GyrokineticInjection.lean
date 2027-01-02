/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module
public import Alpha.Plasma.DriftWaves.FreeEnergyInjection
public import Alpha.Plasma.KineticEquation.GyrokineticFreeEnergy
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
/-!

# The injection of free energy in the gyrokinetic equation

Turbulent fluxes as the source of the free energy in a gyrokinetic plasma slab.

## i. Overview

The background of a gyrokinetic plasma in a slab has densities `n` and temperatures `T` that depend
on the coordinate `x` perpendicular to the magnetic field. The scale of this dependence is long
compared with the periodic domain, and the logarithmic derivatives `κ_n = n' / n` and
`κ_T = T' / T` are constants. The gyroaveraged electric drift has the component
`w = -(1 / B) ∂⟨φ⟩/∂y` along `x`. It carries the background with the gradient
`∂F/∂x = (κ_n + (E / T - 3 / 2) κ_T) F` at the fixed kinetic energy `E`. In the equation for the
nonadiabatic part `h F` of the distribution function this gives the source

`S = -w (κ_n + (E / T - 3 / 2) κ_T) + C`,

where `C` describes the collisions. With the particle flux `Γ = ∫∫ w h F` and the energy flux
`Q = ∫∫ E w h F` the balance of the free energy `W` of the turbulence is

`dW/dt = -∑ (T Γ κ_n + (Q - (3 / 2) T Γ) κ_T) + ∑ T ∫∫ h C F`.

The fluctuations grow at the expense of the gradients. If the collisions do not increase the free
energy, then it can be maintained only if the weighted sum of the fluxes down the gradients is not
negative.

## ii. Key results

- `Plasma.gyrokineticDrive` : The source due to the gradients.
- `Plasma.gyrokineticDrive_mul_localMaxwellian` : The derivation from the gradient of a Maxwellian.
- `Plasma.IsGyrokineticSlab.hasDerivAt_freeEnergy_drive` : The balance of the free energy.
- `Plasma.IsGyrokineticSlab.injection_nonneg_of_stationary` : The sign of the fluxes.
- `Plasma.maxwellianGyrokineticSpecies` : A species with a Maxwellian background.

## iii. Table of contents

- A. The source
- B. The fluxes
- C. The balance of the free energy
- D. Maxwellian backgrounds

## iv. References

* A. J. Brizard and T. S. Hahm, Foundations of nonlinear gyrokinetic theory.
  [ref: brizard_hahm_2007]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open MeasureTheory PeriodicPlane Set

variable {ι : Type*} [Fintype ι]

/-!

## A. The source

-/

/-- The component `-(1 / B) ∂⟨φ⟩/∂y` along the gradients of the gyroaveraged electric drift in the
magnetic field `B`, for particles with the velocities `v = (v∥, v⊥)`. -/
noncomputable def gyroaveragedDrift (σ : GyrokineticSpecies) (B : ℝ) (φ : PeriodicPlane)
    (v : ℝ × ℝ) : PeriodicPlane := -(B⁻¹ • dy (σ.gyroaverage v φ))

/-- The relative gradient `κ_n + (E / T - 3 / 2) κ_T` of a Maxwellian at the kinetic energy `E`. -/
noncomputable def maxwellianGradient (κn κT T E : ℝ) : ℝ := κn + (E / T - 3 / 2) * κT

/-- The source `-w (κ_n + (E / T - 3 / 2) κ_T)` in the gyrokinetic equation for the kinetic energy
`E v`, due to the convection of a background with the logarithmic gradients `κ_n` and `κ_T`. -/
noncomputable def gyrokineticDrive (σ : GyrokineticSpecies) (B κn κT : ℝ) (E : ℝ × ℝ → ℝ)
    (φ : PeriodicPlane) (v : ℝ × ℝ) : PeriodicPlane :=
  -(maxwellianGradient κn κT σ.temperature (E v) • gyroaveragedDrift σ B φ v)

/-- The source multiplied by the Maxwellian `F` is `-w ∂F/∂x`, with the gradient at a fixed kinetic
energy. -/
lemma gyrokineticDrive_mul_localMaxwellian (σ : GyrokineticSpecies) (B : ℝ) (E : ℝ × ℝ → ℝ)
    (φ : PeriodicPlane) (v : ℝ × ℝ) (p : ℝ × ℝ × ℝ) {m n' T' x : ℝ} {n T : ℝ → ℝ} (hm : 0 < m)
    (hn : HasDerivAt n n' x) (hT : HasDerivAt T T' x) (hn0 : n x ≠ 0)
    (hT0 : T x = σ.temperature) :
    gyrokineticDrive σ B (n' / n x) (T' / T x) E φ v p * localMaxwellian m (n x) (T x) (E v) =
      -(gyroaveragedDrift σ B φ v p *
        deriv (fun x => localMaxwellian m (n x) (T x) (E v)) x) := by
  rw [(hasDerivAt_localMaxwellian hm hn hT hn0 (hT0 ▸ σ.temperature_pos)).deriv, gyrokineticDrive,
    maxwellianGradient, ← hT0]
  simp only [PeriodicPlane.neg_apply, PeriodicPlane.smul_apply]
  ring

/-!

## B. The fluxes

-/

/-- The particle flux `∫∫ w h F` through the domain at the time `t`. -/
noncomputable def gyrokineticParticleFlux (σ : GyrokineticSpecies) (B : ℝ) (φ : PeriodicPlane)
    (h : ℝ × ℝ → PeriodicPlane) (t : ℝ) : ℝ :=
  ∫ v, PeriodicPlane.integral t (gyroaveragedDrift σ B φ v * h v) ∂σ.weight

/-- The energy flux `∫∫ E w h F` through the domain at the time `t`. -/
noncomputable def gyrokineticEnergyFlux (σ : GyrokineticSpecies) (B : ℝ) (E : ℝ × ℝ → ℝ)
    (φ : PeriodicPlane) (h : ℝ × ℝ → PeriodicPlane) (t : ℝ) : ℝ :=
  ∫ v, E v * PeriodicPlane.integral t (gyroaveragedDrift σ B φ v * h v) ∂σ.weight

/-- The free energy `-(T Γ κ_n + (Q - (3 / 2) T Γ) κ_T)` per unit time that the gradients supply to
the fluctuations, for the particle flux `Γ` and the energy flux `Q`. -/
noncomputable def gyrokineticInjection (T κn κT Γ Q : ℝ) : ℝ :=
  -(T * Γ * κn + (Q - 3 / 2 * T * Γ) * κT)

/-- The integral over the plane is a continuous function of the velocities. -/
private lemma continuous_planeIntegral {g : ℝ × ℝ → PeriodicPlane}
    (hg : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => g p.1 p.2) (t : ℝ) :
    Continuous fun v => PeriodicPlane.integral t (g v) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (v : ℝ × ℝ) x => ∫ y in (0 : ℝ)..2 * Real.pi, g v (t, x, y)) ?_ _ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : (ℝ × ℝ) × ℝ) y => g p.1 (t, p.2, y)) ?_ _ _
  exact hg.comp (by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1, t, p.1.2, p.2))

/-- A bound for the integral over the plane. -/
private lemma abs_planeIntegral_le {f : PeriodicPlane} {t C : ℝ}
    (hf : ∀ x y, |f (t, x, y)| ≤ C) :
    |PeriodicPlane.integral t f| ≤ (2 * Real.pi) ^ 2 * C := by
  have h1 (x : ℝ) : ‖∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y)‖ ≤ C * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hf x y
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    fun x _ => h1 x
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at h2
  rw [PeriodicPlane.integral_apply]
  linarith

/-- A function on the periodic plane is bounded at a fixed time. -/
private lemma exists_planeBound (f : PeriodicPlane) (t : ℝ) : ∃ M, ∀ x y, |f (t, x, y)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((0, 0) : ℝ × ℝ))
    (b := (2 * Real.pi, 2 * Real.pi))).exists_bound_of_continuousOn
      (f.contDiff.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (t, p.1, p.2))).continuousOn
  refine ⟨M, fun x y => ?_⟩
  obtain ⟨x', hx', hx⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun x => f (t, x, y))
    (fun x => f.periodic_x t x y) Real.two_pi_pos x
  obtain ⟨y', hy', hy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun y => f (t, x', y))
    (fun y => f.periodic_y t x' y) Real.two_pi_pos y
  rw [hx, hy]
  exact hM (x', y') ⟨⟨hx'.1, hy'.1⟩, ⟨hx'.2.le, hy'.2.le⟩⟩

/-- The drift is the gyroaverage of the drift at a fixed position. -/
lemma gyroaveragedDrift_eq (σ : GyrokineticSpecies) (B : ℝ) (φ : PeriodicPlane) (v : ℝ × ℝ) :
    gyroaveragedDrift σ B φ v = σ.gyroaverage v (-(B⁻¹ • dy φ)) := by
  rw [gyroaveragedDrift, map_neg, map_smul, GyrokineticSpecies.gyroaverage, dy,
    circleAverage_directional]

namespace IsGyrokineticSlab

variable {σ : ι → GyrokineticSpecies} {B a c : ℝ} {h S C : ι → ℝ × ℝ → PeriodicPlane}
  {φ : PeriodicPlane}

/-- The flux at fixed velocities is square integrable for the background. -/
private lemma memLp_flux (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) (t : ℝ) :
    MemLp (fun v => PeriodicPlane.integral t (gyroaveragedDrift (σ i) B φ v * h i v)) 2
      (σ i).weight := by
  obtain ⟨K₁, hm, hK₁⟩ := hs.bounded i t
  obtain ⟨K₂, hK₂⟩ := exists_planeBound (-(B⁻¹ • dy φ)) t
  refine ((hm.const_mul K₂).const_mul ((2 * Real.pi) ^ 2)).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun v => abs_planeIntegral_le fun x y => ?_)
  · refine continuous_planeIntegral (g := fun v => gyroaveragedDrift (σ i) B φ v * h i v) ?_ t
    simp only [gyroaveragedDrift_eq]
    exact (continuous_circleAverage (f := fun _ : ℝ × ℝ => -(B⁻¹ • dy φ))
      (r := fun v => v.2 / (σ i).gyrofrequency)
      ((-(B⁻¹ • dy φ)).contDiff.continuous.comp continuous_snd) (by fun_prop)).mul
        (hs.continuous i)
  · rw [PeriodicPlane.mul_apply, abs_mul, gyroaveragedDrift_eq]
    exact mul_le_mul (abs_circleAverage_le hK₂ _ _ _)
      (hK₁ t (Metric.mem_ball_self one_pos) v x y).1 (abs_nonneg _)
      ((abs_nonneg _).trans (hK₂ 0 0))

/-!

## C. The balance of the free energy

-/

/-- The work of the gradients on one species in terms of the fluxes. -/
lemma integral_mul_gyrokineticDrive (hs : IsGyrokineticSlab σ B a c h S φ) (i : ι) {κn κT : ℝ}
    {E : ℝ × ℝ → ℝ} (hE : MemLp E 2 (σ i).weight) (t : ℝ) :
    Integrable (fun v => PeriodicPlane.integral t
        (h i v * gyrokineticDrive (σ i) B κn κT E φ v)) (σ i).weight ∧
      (σ i).temperature * ∫ v, PeriodicPlane.integral t
        (h i v * gyrokineticDrive (σ i) B κn κT E φ v) ∂(σ i).weight =
          gyrokineticInjection (σ i).temperature κn κT
            (gyrokineticParticleFlux (σ i) B φ (h i) t)
              (gyrokineticEnergyFlux (σ i) B E φ (h i) t) := by
  have hF := hs.memLp_flux i t
  have hT := (σ i).temperature_pos.ne'
  have i1 : Integrable (fun v => PeriodicPlane.integral t
      (gyroaveragedDrift (σ i) B φ v * h i v)) (σ i).weight :=
    hF.integrable one_le_two
  have i2 : Integrable (fun v => E v * PeriodicPlane.integral t
      (gyroaveragedDrift (σ i) B φ v * h i v)) (σ i).weight :=
    hE.integrable_mul hF
  have he (v : ℝ × ℝ) : PeriodicPlane.integral t (h i v * gyrokineticDrive (σ i) B κn κT E φ v) =
      (3 / 2 * κT - κn) * PeriodicPlane.integral t (gyroaveragedDrift (σ i) B φ v * h i v) -
        κT / (σ i).temperature *
          (E v * PeriodicPlane.integral t (gyroaveragedDrift (σ i) B φ v * h i v)) := by
    have h1 : h i v * gyrokineticDrive (σ i) B κn κT E φ v =
        (-maxwellianGradient κn κT (σ i).temperature (E v)) •
          (gyroaveragedDrift (σ i) B φ v * h i v) := by
      ext p
      simp only [gyrokineticDrive, PeriodicPlane.mul_apply, PeriodicPlane.neg_apply,
        PeriodicPlane.smul_apply]
      ring
    rw [h1, map_smul, smul_eq_mul, maxwellianGradient]
    ring
  simp only [he]
  refine ⟨(i1.const_mul _).sub (i2.const_mul _), ?_⟩
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    gyrokineticInjection, gyrokineticParticleFlux, gyrokineticEnergyFlux]
  field_simp
  ring

/-- The balance of the free energy of fluctuations in a plasma with gradients. The gradients of the
background supply free energy through the particle and energy fluxes, and the terms `C` describe the
collisions. -/
lemma hasDerivAt_freeEnergy_drive {κn κT : ι → ℝ} {E : ι → ℝ × ℝ → ℝ}
    (hs : IsGyrokineticSlab σ B a c h
      (fun i v => gyrokineticDrive (σ i) B (κn i) (κT i) (E i) φ v + C i v) φ)
    (hE : ∀ i, MemLp (E i) 2 (σ i).weight) (t : ℝ)
    (hC : ∀ i, Integrable (fun v => PeriodicPlane.integral t (h i v * C i v)) (σ i).weight) :
    HasDerivAt (gyrokineticFreeEnergy σ h φ)
      (∑ i, gyrokineticInjection (σ i).temperature (κn i) (κT i)
          (gyrokineticParticleFlux (σ i) B φ (h i) t)
            (gyrokineticEnergyFlux (σ i) B (E i) φ (h i) t) +
        ∑ i, (σ i).temperature *
          ∫ v, PeriodicPlane.integral t (h i v * C i v) ∂(σ i).weight) t := by
  refine (hs.hasDerivAt_freeEnergy t).congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := hs.integral_mul_gyrokineticDrive i (κn := κn i) (κT := κT i) (hE i) t
  simp only [mul_add, map_add]
  rw [integral_add h1 (hC i), mul_add, h2]

/-- If the free energy does not decrease at a time and the collisions do not supply free energy,
then the gradients do not extract free energy. The weighted sum of the fluxes is directed down the
gradients. -/
lemma injection_nonneg_of_stationary {κn κT : ι → ℝ} {E : ι → ℝ × ℝ → ℝ}
    (hs : IsGyrokineticSlab σ B a c h
      (fun i v => gyrokineticDrive (σ i) B (κn i) (κT i) (E i) φ v + C i v) φ)
    (hE : ∀ i, MemLp (E i) 2 (σ i).weight) {t : ℝ}
    (hC : ∀ i, Integrable (fun v => PeriodicPlane.integral t (h i v * C i v)) (σ i).weight)
    (hdiss : ∑ i, (σ i).temperature *
      ∫ v, PeriodicPlane.integral t (h i v * C i v) ∂(σ i).weight ≤ 0)
    (hstat : 0 ≤ deriv (gyrokineticFreeEnergy σ h φ) t) :
    0 ≤ ∑ i, gyrokineticInjection (σ i).temperature (κn i) (κT i)
      (gyrokineticParticleFlux (σ i) B φ (h i) t)
        (gyrokineticEnergyFlux (σ i) B (E i) φ (h i) t) := by
  rw [(hs.hasDerivAt_freeEnergy_drive hE t hC).deriv] at hstat
  linarith

end IsGyrokineticSlab

/-!

## D. Maxwellian backgrounds

-/

/-- The kinetic energy of a particle with the mass `m` and the velocities `(v∥, v⊥)`. -/
noncomputable def gyrokineticEnergy (m : ℝ) (v : ℝ × ℝ) : ℝ := m * (v.1 ^ 2 + v.2 ^ 2) / 2

/-- The density `2 π v⊥ F` of a Maxwellian in the velocities `(v∥, v⊥)`. -/
noncomputable def maxwellianPolarDensity (m n T : ℝ) (v : ℝ × ℝ) : ℝ :=
  2 * Real.pi * v.2 * localMaxwellian m n T (gyrokineticEnergy m v)

open KineticTheory in
/-- The density in the velocities `(v∥, v⊥)` is `2 π v⊥` times the Maxwellian of a plasma at rest at
any velocity `w` with `|w|² = v∥² + v⊥²`. -/
lemma maxwellianPolarDensity_eq_maxwellian {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) (n : ℝ) {v : ℝ × ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2) : maxwellianPolarDensity m n (kB * T) v =
      2 * Real.pi * v.2 * VelocityDistribution.maxwellian m kB T n 0 w := by
  rw [maxwellian_eq_localMaxwellian hm kB hT, hw, maxwellianPolarDensity, gyrokineticEnergy]

/-- The Maxwellian as a product of functions of the two velocities. -/
private lemma maxwellianPolarDensity_eq {m n T : ℝ} (hm : 0 < m) (hT : 0 < T) (v : ℝ × ℝ) :
    maxwellianPolarDensity m n T v = 2 * Real.pi * n * (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) *
      (Real.exp (-(m / (2 * T)) * v.1 ^ 2) * (v.2 * Real.exp (-(m / (2 * T)) * v.2 ^ 2))) := by
  have h1 : Real.exp (-(gyrokineticEnergy m v / T)) =
      Real.exp (-(m / (2 * T)) * v.1 ^ 2) * Real.exp (-(m / (2 * T)) * v.2 ^ 2) := by
    rw [← Real.exp_add, gyrokineticEnergy]
    congr 1
    field_simp
    ring
  rw [maxwellianPolarDensity, localMaxwellian, h1]
  ring

/-- Powers of a velocity times a Gaussian function are integrable. -/
private lemma integrable_pow_mul_gaussian' {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-β * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hβ (s := k) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)
  simpa only [Real.rpow_natCast] using h

/-- The measure for the integration over `v∥` and over `v⊥ > 0`. -/
private lemma volume_restrict_halfPlane :
    (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi 0) =
      (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The Maxwellian is integrable, also with a factor `v∥²` or `v⊥²`. -/
private lemma integrable_pow_mul_maxwellianPolarDensity {m n T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (j k : ℕ) : Integrable (fun v : ℝ × ℝ => v.1 ^ j * v.2 ^ k * maxwellianPolarDensity m n T v)
      ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi 0)) := by
  have hβ : 0 < m / (2 * T) := by positivity
  rw [volume_restrict_halfPlane]
  have h1 := ((integrable_pow_mul_gaussian' hβ j).mul_prod
    (integrable_pow_mul_gaussian' hβ (k + 1)).integrableOn (ν := volume.restrict (Ioi 0))).const_mul
      (2 * Real.pi * n * (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ))
  refine h1.congr (.of_forall fun v => ?_)
  dsimp only
  rw [maxwellianPolarDensity_eq hm hT]
  ring

/-- The integral of the Maxwellian over the velocities is the density. -/
lemma integral_maxwellianPolarDensity {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (n : ℝ) :
    ∫ v in univ ×ˢ Ioi (0 : ℝ), maxwellianPolarDensity m n T v = n := by
  have hβ : 0 < m / (2 * T) := by positivity
  have hπ := Real.pi_pos
  rw [volume_restrict_halfPlane]
  simp only [maxwellianPolarDensity_eq hm hT]
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => Real.exp (-(m / (2 * T)) * x ^ 2))
    (fun y : ℝ => y * Real.exp (-(m / (2 * T)) * y ^ 2)), integral_gaussian]
  have h1 : ∫ y in Ioi (0 : ℝ), y * Real.exp (-(m / (2 * T)) * y ^ 2) = T / m := by
    have h2 := integral_mul_cexp_neg_mul_sq (b := ((m / (2 * T) : ℝ) : ℂ))
      (by rwa [Complex.ofReal_re])
    have h3 : (∫ y in Ioi (0 : ℝ), ((y * Real.exp (-(m / (2 * T)) * y ^ 2) : ℝ) : ℂ)) =
        ((T / m : ℝ) : ℂ) := by
      refine Eq.trans ?_ (h2.trans ?_)
      · refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        push_cast
        rfl
      · have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
        have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        push_cast
        field_simp
    rw [integral_complex_ofReal] at h3
    exact_mod_cast h3
  have h4 : (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) =
      m / (2 * Real.pi * T) * √(m / (2 * Real.pi * T)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h5 : √(m / (2 * Real.pi * T)) * √(Real.pi / (m / (2 * T))) = 1 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
    congr 1
    field_simp
  rw [h1, h4]
  calc _ = 2 * Real.pi * n * (m / (2 * Real.pi * T)) * (T / m) *
        (√(m / (2 * Real.pi * T)) * √(Real.pi / (m / (2 * T)))) := by ring
    _ = n := by
      rw [h5]
      field_simp

/-- A species with the mass `m`, the charge `q` and the gyrofrequency `Ω`, and with a Maxwellian
background with the density `n` and the temperature `T` in units of energy. -/
noncomputable def maxwellianGyrokineticSpecies {m n T : ℝ} (hm : 0 < m) (hT : 0 < T) (q Ω : ℝ) :
    GyrokineticSpecies where
  charge := q
  temperature := T
  gyrofrequency := Ω
  weight := (volume.restrict (univ ×ˢ Ioi 0)).withDensity fun v =>
    ENNReal.ofReal (maxwellianPolarDensity m n T v)
  temperature_pos := hT
  isFiniteMeasure_weight := by
    have h1 := integrable_pow_mul_maxwellianPolarDensity (n := n) hm hT 0 0
    simp only [pow_zero, one_mul] at h1
    exact isFiniteMeasure_withDensity_ofReal h1.2

/-- The density of a species with a Maxwellian background. -/
lemma density_maxwellianGyrokineticSpecies {m n T : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (q Ω : ℝ) : (maxwellianGyrokineticSpecies (n := n) hm hT q Ω).density = n := by
  have h1 := integrable_pow_mul_maxwellianPolarDensity (n := n) hm hT 0 0
  simp only [pow_zero, one_mul] at h1
  have h2 : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi 0)]
      maxwellianPolarDensity m n T := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with v hv
    have h3 : 0 < v.2 := hv.2
    have h4 := localMaxwellian_pos hm hn hT (gyrokineticEnergy m v)
    rw [Pi.zero_apply, maxwellianPolarDensity]
    positivity
  rw [GyrokineticSpecies.density, maxwellianGyrokineticSpecies, Measure.real,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h1 h2, integral_maxwellianPolarDensity hm hT,
    ENNReal.toReal_ofReal hn.le]

/-- The kinetic energy is square integrable for a Maxwellian background, as the balance of the free
energy requires. -/
lemma memLp_gyrokineticEnergy {m n T : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T) (q Ω : ℝ) :
    MemLp (gyrokineticEnergy m) 2 (maxwellianGyrokineticSpecies (n := n) hm hT q Ω).weight := by
  have hmeas : Measurable (maxwellianPolarDensity m n T) := by
    unfold maxwellianPolarDensity localMaxwellian gyrokineticEnergy
    fun_prop
  have hE : Measurable (gyrokineticEnergy m) := by
    unfold gyrokineticEnergy
    fun_prop
  rw [memLp_two_iff_integrable_sq hE.aestronglyMeasurable, maxwellianGyrokineticSpecies,
    integrable_withDensity_iff_integrable_smul' hmeas.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 := (((integrable_pow_mul_maxwellianPolarDensity (n := n) hm hT 4 0).add
    ((integrable_pow_mul_maxwellianPolarDensity (n := n) hm hT 2 2).const_mul 2)).add
      (integrable_pow_mul_maxwellianPolarDensity (n := n) hm hT 0 4)).const_mul (m ^ 2 / 4)
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with v hv
  have h3 : 0 < v.2 := hv.2
  have h4 : 0 ≤ maxwellianPolarDensity m n T v := by
    have := localMaxwellian_pos hm hn hT (gyrokineticEnergy m v)
    rw [maxwellianPolarDensity]
    positivity
  simp only [Pi.add_apply, ENNReal.toReal_ofReal h4, smul_eq_mul, gyrokineticEnergy]
  ring

end Plasma
