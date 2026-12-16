/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!

# The plateau regime of neoclassical transport

Diffusion by resonant particles, independent of the collision frequency.

## i. Overview

In a tokamak with circular surfaces the gradient and curvature drifts have the radial component
`w sin θ`, where `w = (v_⊥² / 2 + u²) / (Ω R)` for the gyrofrequency `Ω`, the major radius `R` and
the parallel velocity `u`. At intermediate collision frequency the collisions interrupt the orbits
of the trapped particles, and the variation of the parallel velocity along the field is neglected.
The perturbation `g` of the distribution function `f₀` by a density gradient `κ = n' / n` then obeys

`(u / (q R)) ∂g/∂θ + ν g = - w sin θ κ f₀`,

where `q` is the safety factor and the collision operator is replaced by a loss at the rate `ν`. The
solution with the period `2 π` is unique. The average of the radial flux `w sin θ g` over the
surface is

`- κ f₀ (w² / 2) ν / (ν² + (u / (q R))²)`.

For small `ν` the last factor is a narrow function of `u` with the integral `π q R`. Only the
particles with a small parallel velocity contribute, and the flux has a limit that does not depend
on the collision frequency. For a Maxwellian distribution with the thermal speed `v = √(2 T / m)`
the diffusion coefficient in this limit is

`D = (√π / 4) q v ρ² / R`, `ρ = v / Ω`.

The collision frequency in the kinetic equation is an effective rate, the rate at which a particle
leaves the resonance, and the result does not depend on it.

## ii. Key results

- `Plasma.IsPlateauPerturbation` : The kinetic equation.
- `Plasma.IsPlateauPerturbation.eq` : Its unique periodic solution.
- `Plasma.IsPlateauPerturbation.integral_flux` : The flux of particles with a given velocity.
- `Plasma.tendsto_integral_resonance` : The limit of small collision frequency.
- `Plasma.plateauDiffusivity`, `Plasma.tendsto_plateauDiffusivity` : The diffusion coefficient.

## iii. Table of contents

- A. The kinetic equation
- B. The resonance
- C. The diffusion coefficient

## iv. References

* A. A. Galeev and R. Z. Sagdeev, Transport phenomena in a collisionless plasma in a toroidal
  magnetic system. [ref: galeev_sagdeev_1968]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set Filter Topology

/-!

## A. The kinetic equation

-/

/-- The perturbation `g` of the distribution function as a function of the poloidal angle, for
particles with the transit frequency `ω = u / (q R)`, the collision rate `ν` and the amplitude
`S = w κ f₀` of the source. -/
structure IsPlateauPerturbation (ω ν S : ℝ) (g : ℝ → ℝ) : Prop where
  /-- The perturbation has the period `2 π`. -/
  periodic : Function.Periodic g (2 * Real.pi)
  /-- The kinetic equation. Its first term is the derivative of `g` along the orbit `θ = ω t`. -/
  kinetic : ∃ g' : ℝ → ℝ, (∀ θ, HasDerivAt g (g' θ) θ) ∧
    ∀ θ, ω * g' θ + ν * g θ = -(S * Real.sin θ)

variable {ω ν S : ℝ}

/-- The function `S (ω cos θ - ν sin θ) / (ν² + ω²)` is a solution. -/
lemma isPlateauPerturbation_solution (hν : ν ≠ 0) (ω S : ℝ) :
    IsPlateauPerturbation ω ν S
      fun θ => S * (ω * Real.cos θ - ν * Real.sin θ) / (ν ^ 2 + ω ^ 2) := by
  have hne : ν ^ 2 + ω ^ 2 ≠ 0 := by positivity
  refine ⟨fun θ => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi],
    fun θ => S * (ω * -Real.sin θ - ν * Real.cos θ) / (ν ^ 2 + ω ^ 2), fun θ => ?_, fun θ => ?_⟩
  · exact ((((Real.hasDerivAt_cos θ).const_mul ω).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul ν)).const_mul S).div_const _
  · field_simp
    ring

/-- The kinetic equation has only one periodic solution. -/
lemma IsPlateauPerturbation.eq (hν : ν ≠ 0) {g : ℝ → ℝ} (h : IsPlateauPerturbation ω ν S g)
    (θ : ℝ) : g θ = S * (ω * Real.cos θ - ν * Real.sin θ) / (ν ^ 2 + ω ^ 2) := by
  have h0 := isPlateauPerturbation_solution hν ω S
  set g₀ : ℝ → ℝ := fun θ => S * (ω * Real.cos θ - ν * Real.sin θ) / (ν ^ 2 + ω ^ 2)
  obtain ⟨g', hg, hgk⟩ := h.kinetic
  obtain ⟨g₀', hg₀, hg₀k⟩ := h0.kinetic
  rcases eq_or_ne ω 0 with hω | hω
  · have h1 := hgk θ
    have h2 := hg₀k θ
    rw [hω, zero_mul, zero_add] at h1 h2
    exact mul_left_cancel₀ hν (h1.trans h2.symm)
  · -- the difference is a multiple of an exponential function
    have hd (x : ℝ) : HasDerivAt (fun x => (g x - g₀ x) * Real.exp (ν / ω * x)) 0 x := by
      have h1 : HasDerivAt (fun x => Real.exp (ν / ω * x)) (Real.exp (ν / ω * x) * (ν / ω)) x := by
        simpa using ((hasDerivAt_id' x).const_mul (ν / ω)).exp
      refine (((hg x).fun_sub (hg₀ x)).fun_mul h1).congr_deriv ?_
      have h2 : ω * (g' x - g₀' x) + ν * (g x - g₀ x) = 0 := by linarith [hgk x, hg₀k x]
      field_simp
      linear_combination Real.exp (ν * x / ω) * h2
    have hconst (x y : ℝ) := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) x y
    have h1 := hconst (θ + 2 * Real.pi) θ
    simp only [h.periodic θ, h0.periodic θ] at h1
    have h2 : Real.exp (ν / ω * (θ + 2 * Real.pi)) ≠ Real.exp (ν / ω * θ) := by
      rw [Ne, Real.exp_eq_exp]
      intro h3
      have h4 : ν / ω * (2 * Real.pi) = 0 := by linarith
      exact mul_ne_zero (div_ne_zero hν hω) Real.two_pi_pos.ne' h4
    have h3 : (g θ - g₀ θ) *
        (Real.exp (ν / ω * (θ + 2 * Real.pi)) - Real.exp (ν / ω * θ)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr h2))

/-- The average over the surface of the radial flux `w sin θ g` for particles with a given
velocity. -/
lemma IsPlateauPerturbation.integral_flux (hν : ν ≠ 0) {g : ℝ → ℝ}
    (h : IsPlateauPerturbation ω ν S g) (w : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, w * Real.sin θ * g θ =
      -(w * S / 2 * (ν / (ν ^ 2 + ω ^ 2))) := by
  have hne : ν ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have h1 (θ : ℝ) : w * Real.sin θ * g θ = w * S * ω / (ν ^ 2 + ω ^ 2) *
      (Real.sin θ * Real.cos θ) - w * S * ν / (ν ^ 2 + ω ^ 2) * Real.sin θ ^ 2 := by
    rw [h.eq hν]
    field_simp
  simp only [h1]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ => w * S * ω / (ν ^ 2 + ω ^ 2) *
      (Real.sin θ * Real.cos θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => w * S * ν / (ν ^ 2 + ω ^ 2) *
      Real.sin θ ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, integral_sin_sq]
  have hπ := Real.pi_ne_zero
  simp only [mul_inv_rev, Real.sin_two_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_zero, sub_self, zero_div, mul_zero, Real.cos_zero, mul_one, Real.cos_two_pi, zero_add,
    sub_zero, mul_div_cancel_left₀, zero_sub, mul_neg, neg_inj]
  field_simp

/-!

## B. The resonance

-/

/-- For a bounded continuous function `H` of the parallel velocity the integral with the weight
`ν / (ν² + (u / L)²)` tends to `π L H(0)` for `ν → 0`. -/
lemma tendsto_integral_resonance {H : ℝ → ℝ} (hH : Continuous H) {C : ℝ} (hC : ∀ u, |H u| ≤ C)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ν : ℝ => ∫ u, H u * (ν / (ν ^ 2 + (u / L) ^ 2))) (𝓝[>] 0)
      (𝓝 (Real.pi * L * H 0)) := by
  have hscale (ν : ℝ) (hν : 0 < ν) : ∫ u, H u * (ν / (ν ^ 2 + (u / L) ^ 2)) =
      L * ∫ x, H (ν * L * x) * (1 + x ^ 2)⁻¹ := by
    have hc : 0 < ν * L := mul_pos hν hL
    have h1 := Measure.integral_comp_mul_left (fun u => H u * (ν / (ν ^ 2 + (u / L) ^ 2))) (ν * L)
    rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc.ne'] at h1
    rw [← h1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 : 1 + x ^ 2 ≠ 0 := by positivity
    simp only
    field_simp
  have hlim : Tendsto (fun ν : ℝ => ∫ x, H (ν * L * x) * (1 + x ^ 2)⁻¹) (𝓝[>] 0)
      (𝓝 (∫ x, H 0 * (1 + x ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * (1 + x ^ 2)⁻¹)
      (.of_forall fun ν => ?_) (.of_forall fun ν => .of_forall fun x => ?_)
      (integrable_inv_one_add_sq.const_mul C) (.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact (hH.comp (by fun_prop)).mul
        (Continuous.inv₀ (by fun_prop) fun x => by positivity)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + x ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · refine Tendsto.mul_const _ ?_
      have h1 : Continuous fun ν : ℝ => H (ν * L * x) := hH.comp (by fun_prop)
      simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hlim
  have h1 := hlim.const_mul L
  rw [show L * (H 0 * Real.pi) = Real.pi * L * H 0 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact (hscale ν hν).symm

/-!

## C. The diffusion coefficient

-/

/-- The diffusion coefficient at the collision rate `ν` for a Maxwellian distribution with the
thermal speed `v = √(2 T / m)`. It is the integral over the velocities of
`(w² / 2) ν / (ν² + (u / (q R))²)` with the normalized Maxwellian, where `u` is the parallel
velocity and `x = v_⊥²`, so that the volume element is `π dx du`. -/
noncomputable def plateauDiffusivity (v Ω R q ν : ℝ) : ℝ :=
  ∫ u : ℝ, (∫ x in Ioi (0 : ℝ), Real.pi * ((x / 2 + u ^ 2) / (Ω * R)) ^ 2 / 2 *
    (Real.exp (-(x + u ^ 2) / v ^ 2) / (Real.pi ^ (3 / 2 : ℝ) * v ^ 3))) *
      (ν / (ν ^ 2 + (u / (q * R)) ^ 2))

/-- The integral over the perpendicular velocity. -/
private lemma integral_perp {v : ℝ} (hv : 0 < v) (u : ℝ) :
    ∫ x in Ioi (0 : ℝ), (x / 2 + u ^ 2) ^ 2 * Real.exp (-(x / v ^ 2)) =
      v ^ 6 / 2 + u ^ 2 * v ^ 4 + u ^ 4 * v ^ 2 := by
  have hb : 0 < (v ^ 2)⁻¹ := by positivity
  have hmom (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-((v ^ 2)⁻¹ * x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-((v ^ 2)⁻¹ * x)) = n.factorial * v ^ (2 * n + 2) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (by positivity) hb
    simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h1
    have h3 : (1 / (v ^ 2)⁻¹) ^ ((n : ℝ) + 1) * n.factorial = n.factorial * v ^ (2 * n + 2) := by
      rw [one_div, inv_inv, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← pow_mul, mul_comm]
      congr 2
    rw [h3] at h1
    refine ⟨?_, h1⟩
    by_contra hcon
    rw [integral_undef hcon] at h1
    have : (0 : ℝ) < n.factorial * v ^ (2 * n + 2) := by positivity
    linarith
  obtain ⟨i0, e0⟩ := hmom 0
  obtain ⟨i1, e1⟩ := hmom 1
  obtain ⟨i2, e2⟩ := hmom 2
  have h1 (x : ℝ) : (x / 2 + u ^ 2) ^ 2 * Real.exp (-(x / v ^ 2)) =
      1 / 4 * (x ^ 2 * Real.exp (-((v ^ 2)⁻¹ * x))) +
        u ^ 2 * (x ^ 1 * Real.exp (-((v ^ 2)⁻¹ * x))) +
        u ^ 4 * (x ^ 0 * Real.exp (-((v ^ 2)⁻¹ * x))) := by
    rw [div_eq_inv_mul x (v ^ 2)]
    ring
  simp only [h1]
  have i12 : IntegrableOn (fun x : ℝ => 1 / 4 * (x ^ 2 * Real.exp (-((v ^ 2)⁻¹ * x))) +
      u ^ 2 * (x ^ 1 * Real.exp (-((v ^ 2)⁻¹ * x)))) (Ioi 0) :=
      (i2.const_mul _).add (i1.const_mul _)
  rw [integral_add i12 (i0.const_mul _), integral_add (i2.const_mul _) (i1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, e0, e1, e2]
  norm_num [Nat.factorial]
  ring

/-- The polynomial in the parallel velocity times the Gaussian is bounded by `2 v⁶`. -/
private lemma poly_mul_gaussian_le {v : ℝ} (hv : 0 < v) (u : ℝ) :
    (v ^ 6 / 2 + u ^ 2 * v ^ 4 + u ^ 4 * v ^ 2) * Real.exp (-(u ^ 2 / v ^ 2)) ≤ 2 * v ^ 6 := by
  set y := u ^ 2 / v ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : v ^ 6 / 2 + u ^ 2 * v ^ 4 + u ^ 4 * v ^ 2 = v ^ 6 * (1 / 2 + y + y ^ 2) := by
    rw [hy]
    field_simp
  have h2 := Real.quadratic_le_exp_of_nonneg hy0
  have h3 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : (1 / 2 + y + y ^ 2) * Real.exp (-y) ≤ 2 := by
    calc (1 / 2 + y + y ^ 2) * Real.exp (-y) ≤ 2 * Real.exp y * Real.exp (-y) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith
      _ = 2 := by rw [mul_assoc, h3, mul_one]
  rw [h1, mul_assoc, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **The plateau regime.** For small collision rate the diffusion coefficient has the limit
`(√π / 4) q v ρ² / R` with the gyroradius `ρ = v / Ω`. The limit does not depend on the collision
rate. -/
lemma tendsto_plateauDiffusivity {v Ω R q : ℝ} (hv : 0 < v) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hq : 0 < q) :
    Tendsto (plateauDiffusivity v Ω R q) (𝓝[>] 0)
      (𝓝 (√Real.pi / 4 * (q * v * (v / Ω) ^ 2 / R))) := by
  have hπ := Real.pi_pos
  have hπ3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hπ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.mpr hπ
  set A := (2 * √Real.pi * v ^ 3 * (Ω * R) ^ 2)⁻¹ with hA
  set H : ℝ → ℝ := fun u => A * ((v ^ 6 / 2 + u ^ 2 * v ^ 4 + u ^ 4 * v ^ 2) *
    Real.exp (-(u ^ 2 / v ^ 2))) with hH
  have hperp (u : ℝ) : ∫ x in Ioi (0 : ℝ), Real.pi * ((x / 2 + u ^ 2) / (Ω * R)) ^ 2 / 2 *
      (Real.exp (-(x + u ^ 2) / v ^ 2) / (Real.pi ^ (3 / 2 : ℝ) * v ^ 3)) = H u := by
    have h1 (x : ℝ) : Real.pi * ((x / 2 + u ^ 2) / (Ω * R)) ^ 2 / 2 *
        (Real.exp (-(x + u ^ 2) / v ^ 2) / (Real.pi ^ (3 / 2 : ℝ) * v ^ 3)) =
        A * Real.exp (-(u ^ 2 / v ^ 2)) * ((x / 2 + u ^ 2) ^ 2 * Real.exp (-(x / v ^ 2))) := by
      rw [hπ3, hA, show -(x + u ^ 2) / v ^ 2 = -(x / v ^ 2) + -(u ^ 2 / v ^ 2) by ring,
        Real.exp_add]
      field_simp
    simp only [h1]
    rw [integral_const_mul, integral_perp hv, hH]
    ring
  have hHc : Continuous H := by rw [hH]; fun_prop
  have hA0 : 0 ≤ A := by positivity
  have hbound (u : ℝ) : |H u| ≤ A * (2 * v ^ 6) := by
    rw [abs_of_nonneg (by simp only [hH]; positivity)]
    exact mul_le_mul_of_nonneg_left (poly_mul_gaussian_le hv u) hA0
  have h := tendsto_integral_resonance hHc hbound (mul_pos hq hR)
  have hval : Real.pi * (q * R) * H 0 = √Real.pi / 4 * (q * v * (v / Ω) ^ 2 / R) := by
    have h1 : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt hπ.le).symm
    simp only [hH, hA]
    nth_rewrite 1 [h1]
    simp only [mul_inv_rev, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    field_simp
    norm_num
  rw [hval] at h
  refine h.congr fun ν => ?_
  rw [plateauDiffusivity]
  simp only [hperp]

end Plasma
