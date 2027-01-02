/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# The injection of free energy by the background gradients

The fluxes of particles and heat down the gradients feed the fluctuations.

## i. Overview

The equilibrium distribution of a species is a Maxwellian whose density `n` and temperature `T`
depend on the radius `x`. At fixed kinetic energy `E` its gradient is

`∂F/∂x = (n' / n + (E / T - 3 / 2) T' / T) F`.

A perturbation `f` of the distribution has the free energy `∫ T f² / (2 F)` over phase space. The
velocity `w` across the surfaces, for instance the electric drift averaged over the gyration,
carries the background and gives the term `-w ∂F/∂x` in the equation for `∂f/∂t`. This term alone
would change the free energy at the rate

`-∫ T (f / F) w ∂F/∂x = -(T Γ n' / n + (Q - (3 / 2) T Γ) T' / T)`,

where `Γ = ∫ w f` is the particle flux and `Q = ∫ E w f` the energy flux. The free energy thus grows
if the fluxes are directed down the gradients. The terms of the gyrokinetic equation that conserve
the free energy do not matter for this result, and collisions reduce it. The integral is over the
phase space with a measure that includes the average over a volume.

## ii. Key results

- `Plasma.localMaxwellian` : The equilibrium distribution as a function of the energy.
- `Plasma.maxwellian_eq_localMaxwellian` : It is the Maxwellian velocity distribution at rest.
- `Plasma.hasDerivAt_localMaxwellian` : Its gradient at fixed energy.
- `Plasma.freeEnergyInjection_eq` : The injection in terms of the fluxes.
- `Plasma.freeEnergyInjection_pos_iff` : The sign of the injection for a flat density.
- `Plasma.hasDerivAt_freeEnergyDensity` : The rate of change of the free energy density.

## iii. Table of contents

- A. The gradient of the equilibrium
- B. The injection

## iv. References

* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open MeasureTheory KineticTheory

/-!

## A. The gradient of the equilibrium

-/

/-- The Maxwellian with the density `n` and the temperature `T` in units of energy as a function of
the kinetic energy `E`, for particles of mass `m`. -/
noncomputable def localMaxwellian (m n T E : ℝ) : ℝ :=
  n * (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) * Real.exp (-(E / T))

/-- The Maxwellian velocity distribution at rest is the same function of the kinetic energy. -/
lemma maxwellian_eq_localMaxwellian {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) (n : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    VelocityDistribution.maxwellian m kB T n 0 v =
      localMaxwellian m n (kB * T) (m * ‖v‖ ^ 2 / 2) := by
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hπ := Real.pi_pos
  have hsq := thermalSpeed_sq hm kB T
  have hx : 0 ≤ (√Real.pi * thermalSpeed m kB T)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h1 : m / (2 * Real.pi * (kB * T)) = (√Real.pi * thermalSpeed m kB T)⁻¹ ^ (2 : ℝ) := by
    rw [Real.rpow_two, inv_pow, mul_pow, Real.sq_sqrt hπ.le, hsq]
    field_simp
  rw [VelocityDistribution.maxwellian_apply, localMaxwellian, h1, ← Real.rpow_mul hx, sub_zero,
    hsq, show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast, inv_pow,
    ← div_eq_mul_inv]
  congr 3
  field_simp

/-- The Maxwellian is positive for positive density and temperature. -/
lemma localMaxwellian_pos {m n T : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T) (E : ℝ) :
    0 < localMaxwellian m n T E := by
  have := Real.pi_pos
  rw [localMaxwellian]
  positivity

/-- The gradient of the Maxwellian at fixed kinetic energy. -/
lemma hasDerivAt_localMaxwellian {m E n' T' x : ℝ} {n T : ℝ → ℝ} (hm : 0 < m)
    (hn : HasDerivAt n n' x) (hT : HasDerivAt T T' x) (hn0 : n x ≠ 0) (hT0 : 0 < T x) :
    HasDerivAt (fun x => localMaxwellian m (n x) (T x) E)
      ((n' / n x + (E / T x - 3 / 2) * (T' / T x)) * localMaxwellian m (n x) (T x) E) x := by
  have hπ := Real.pi_pos
  have hb : 0 < m / (2 * Real.pi * T x) := by positivity
  have h1 : HasDerivAt (fun x => m / (2 * Real.pi * T x))
      (-(m / (2 * Real.pi * T x)) * (T' / T x)) x := by
    refine ((hasDerivAt_const x m).fun_div (hT.const_mul (2 * Real.pi))
      (by positivity)).congr_deriv ?_
    field_simp
    ring
  have h2 := h1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hb.ne')
  have h3 : HasDerivAt (fun x => -(E / T x)) (E / T x * (T' / T x)) x := by
    refine (((hasDerivAt_const x E).fun_div hT hT0.ne').fun_neg).congr_deriv ?_
    field_simp
    ring
  refine ((hn.fun_mul h2).fun_mul h3.exp).congr_deriv ?_
  have h4 : (m / (2 * Real.pi * T x)) ^ ((3 / 2 : ℝ) - 1) * (m / (2 * Real.pi * T x)) =
      (m / (2 * Real.pi * T x)) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_sub_one hb.ne', div_mul_cancel₀ _ hb.ne']
  rw [localMaxwellian]
  have h5 : -(m / (2 * Real.pi * T x)) * (T' / T x) * (3 / 2 : ℝ) *
      (m / (2 * Real.pi * T x)) ^ ((3 / 2 : ℝ) - 1) =
        -(3 / 2) * (T' / T x) * (m / (2 * Real.pi * T x)) ^ (3 / 2 : ℝ) := by
    rw [← h4]
    ring
  rw [h5]
  field_simp
  ring

/-!

## B. The injection

-/

/-- The rate of change of the free energy density `T f² / (2 F)` at a point of phase space where the
perturbation changes by the radial convection of the background and by other terms `N`. -/
lemma hasDerivAt_freeEnergyDensity {f : ℝ → ℝ} {t w F F' N T : ℝ}
    (hf : HasDerivAt f (-(w * F') + N) t) :
    HasDerivAt (fun t => T * f t ^ 2 / (2 * F))
      (-(T * (f t / F) * (w * F')) + T * (f t / F) * N) t := by
  refine (((HasDerivAt.fun_pow hf 2).const_mul T).div_const (2 * F)).congr_deriv ?_
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · field_simp
    ring

/-- The injection of free energy by the background gradients in terms of the particle flux `∫ w f`
and the energy flux `∫ E w f`. The integrals are over phase space with the measure `μ`, where `E` is
the kinetic energy, `w` the radial velocity and `f` the perturbation of the distribution. The factor
`G` is the gradient of the Maxwellian. -/
lemma freeEnergyInjection_eq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {E w f G : Z → ℝ}
    {m n T n' T' : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (hG : ∀ z, G z = (n' / n + (E z / T - 3 / 2) * (T' / T)) * localMaxwellian m n T (E z))
    (hΓ : Integrable (fun z => w z * f z) μ) (hQ : Integrable (fun z => E z * (w z * f z)) μ) :
    -∫ z, T * (f z / localMaxwellian m n T (E z)) * (w z * G z) ∂μ =
      -(T * (∫ z, w z * f z ∂μ) * (n' / n) +
        ((∫ z, E z * (w z * f z) ∂μ) - 3 / 2 * T * ∫ z, w z * f z ∂μ) * (T' / T)) := by
  have h1 (z : Z) : T * (f z / localMaxwellian m n T (E z)) * (w z * G z) =
      (T * (n' / n) - 3 / 2 * T * (T' / T)) * (w z * f z) + T' / T * (E z * (w z * f z)) := by
    have h2 := (localMaxwellian_pos hm hn hT (E z)).ne'
    rw [hG]
    field_simp
    ring
  simp only [h1]
  rw [integral_add (hΓ.const_mul _) (hQ.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- For a flat density and a temperature that decreases with the radius the background injects free
energy exactly if the energy flux exceeds `(3 / 2) T` times the particle flux. -/
lemma freeEnergyInjection_pos_iff {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {E w f G : Z → ℝ}
    {m n T T' : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T) (hT' : T' < 0)
    (hG : ∀ z, G z = (E z / T - 3 / 2) * (T' / T) * localMaxwellian m n T (E z))
    (hΓ : Integrable (fun z => w z * f z) μ) (hQ : Integrable (fun z => E z * (w z * f z)) μ) :
    0 < -∫ z, T * (f z / localMaxwellian m n T (E z)) * (w z * G z) ∂μ ↔
      3 / 2 * T * ∫ z, w z * f z ∂μ < ∫ z, E z * (w z * f z) ∂μ := by
  have h1 : T' / T < 0 := div_neg_of_neg_of_pos hT' hT
  rw [freeEnergyInjection_eq (n' := 0) hm hn hT (fun z => by rw [hG, zero_div, zero_add]) hΓ hQ,
    zero_div, mul_zero, zero_add, neg_pos, ← sub_pos (a := ∫ z, E z * (w z * f z) ∂μ)]
  exact ⟨fun h => (pos_iff_neg_of_mul_neg h).mpr h1, fun h => mul_neg_of_pos_of_neg h h1⟩

end Plasma
