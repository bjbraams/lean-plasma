/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.VelocityDistribution.RelativeEntropy
public import Alpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.PDE.HeatKernel.Basic
/-!

# Entropy growth by diffusion in velocity

Diffusion in velocity increases the entropy of a distribution function.

## i. Overview

In the collisionless kinetic equation the entropy of the distribution function does not change. In
contrast, diffusion in velocity with a constant coefficient `D > 0`, that is `∂f/∂t = D Δ f` with
the Laplacian in velocity, increases the entropy.

The example is a Maxwellian. It remains a Maxwellian during the diffusion, and its temperature grows
at the rate `2 m D / k_B`. The entropy of a Maxwellian is a strictly increasing function of the
temperature.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.entropy_maxwellian` : The entropy of a Maxwellian.
- `ClassicalMechanics.ChargedParticle.entropy_maxwellian_lt` : The entropy increases with
  temperature.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_maxwellian_diffusion` : A Maxwellian that satisfies
  the diffusion equation.
- `ClassicalMechanics.ChargedParticle.entropy_diffusion_strictMonoOn` : The growth of the entropy in
  this solution.

## iii. Table of contents

- A. The entropy of a Maxwellian
- B. Diffusion of a Maxwellian

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the entropy of a plasma. [ref: nicholson_1983]
-/

@[expose] public section

open ClassicalMechanics
open MeasureTheory KineticTheory.VelocityDistribution Laplacian

namespace ClassicalMechanics.ChargedParticle

open KineticTheory

variable (s : ChargedParticle) (kB : BoltzmannConstant) {T T₁ T₂ : Temperature} {n f₀ : ℝ}
  {u : EuclideanSpace ℝ (Fin 3)}

/-!

## A. The entropy of a Maxwellian

-/

/-- The entropy density of a Maxwellian is `n k_B (3/2 - log (n / (√π v_t)³ / f₀))`, where `v_t` is
the thermal speed. -/
lemma entropy_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀) :
    entropy kB f₀ (maxwellian s.mass kB T n u) =
      n * kB * (3 / 2 - Real.log (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3 / f₀)) := by
  have hm := s.mass_ne_zero
  have hk : (kB : ℝ) * T ≠ 0 := (mul_pos kB.val_pos hT).ne'
  rw [entropy, integral_mul_log_maxwellian s.mass_pos kB hT hn hf₀
      (integrable_maxwellian s.mass_pos kB hT)
    (integrable_norm_sq_mul_maxwellian s.mass_pos kB hT)
        (meanVelocity_maxwellian s.mass_pos kB hT hn.ne'),
    density_maxwellian s.mass_pos kB hT, pressure_maxwellian s.mass_pos kB hT hn.ne',
        thermalSpeed_sq s.mass_pos]
  field_simp
  ring

/-- At equal density the entropy of a Maxwellian increases with temperature. -/
lemma entropy_maxwellian_lt (h₁ : 0 < (T₁ : ℝ)) (h : (T₁ : ℝ) < T₂) (hn : 0 < n) (hf₀ : 0 < f₀) :
    entropy kB f₀ (maxwellian s.mass kB T₁ n u) < entropy kB f₀ (maxwellian s.mass kB T₂ n u) := by
  have hv₁ := thermalSpeed_pos s.mass_pos kB T₁ h₁
  have hv₂ := thermalSpeed_pos s.mass_pos kB T₂ (h₁.trans h)
  have hv : thermalSpeed s.mass kB T₁ < thermalSpeed s.mass kB T₂ := by
    refine lt_of_pow_lt_pow_left₀ 2 hv₂.le ?_
    rw [thermalSpeed_sq s.mass_pos, thermalSpeed_sq s.mass_pos]
    have := s.mass_pos
    have := kB.val_pos
    gcongr
  rw [s.entropy_maxwellian kB h₁ hn hf₀, s.entropy_maxwellian kB (h₁.trans h) hn hf₀]
  have hk := mul_pos hn kB.val_pos
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.log_lt_log (by positivity) ?_) _) hk
  gcongr

/-!

## B. Diffusion of a Maxwellian

-/

/-- The Maxwellian is the heat kernel about the mean velocity at the time `v_T² / 4`, times the
density. -/
private lemma maxwellian_eq_heatKernel (hT : 0 < (T : ℝ)) (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian s.mass kB T n u v =
      n * TauCeti.heatKernel (thermalSpeed s.mass kB T ^ 2 / 4) (v - u) := by
  have hv := thermalSpeed_pos s.mass_pos kB T hT
  have h4 : 4 * Real.pi * (thermalSpeed s.mass kB T ^ 2 / 4) =
      (√Real.pi * thermalSpeed s.mass kB T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hp : 0 < √Real.pi * thermalSpeed s.mass kB T := by positivity
  have hpow : ((√Real.pi * thermalSpeed s.mass kB T) ^ 2) ^ (-((3 : ℕ) : ℝ) / 2) =
      ((√Real.pi * thermalSpeed s.mass kB T) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le,
      show ((2 : ℕ) : ℝ) * (-((3 : ℕ) : ℝ) / 2) = -((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hp.le, Real.rpow_natCast]
  rw [TauCeti.heatKernel_apply, h4, maxwellian, finrank_euclideanSpace_fin, hpow, ← mul_assoc,
    ← div_eq_mul_inv]
  congr 2
  field_simp

/-- A Maxwellian with the temperature `T₀ + 2 m D t / k_B` satisfies the equation of diffusion in
velocity, `∂f/∂t = D Δ f`. -/
lemma hasDerivAt_maxwellian_diffusion {D T₀ : ℝ} {T : ℝ → Temperature}
    (hT : ∀ t, 0 ≤ t → (T t : ℝ) = T₀ + 2 * s.mass * D * t / kB) (hD : 0 < D) (hT₀ : 0 < T₀)
    {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t => maxwellian s.mass kB (T t) n u v)
      (D * Δ (maxwellian s.mass kB (T t) n u) v) t := by
  have hm := s.mass_pos
  have hk := kB.val_pos
  have hpos {r : ℝ} (hr : 0 ≤ r) : 0 < (T r : ℝ) := by
    rw [hT r hr]
    positivity
  have hvt {r : ℝ} (hr : 0 ≤ r) :
      thermalSpeed s.mass kB (T r) ^ 2 / 4 = kB * T₀ / (2 * s.mass) + D * r := by
    rw [thermalSpeed_sq s.mass_pos, hT r hr]
    field_simp
    ring
  have hτ : 0 < kB * T₀ / (2 * s.mass) + D * t := by positivity
  have hh := ((TauCeti.hasDerivAt_heatKernel hτ (v - u)).comp t
    (((hasDerivAt_id t).const_mul D).const_add (kB * T₀ / (2 * s.mass)))).const_mul n
  have hl : Δ (maxwellian s.mass kB (T t) n u) v =
      n * Δ (TauCeti.heatKernel (kB * T₀ / (2 * s.mass) + D * t) :
        EuclideanSpace ℝ (Fin 3) → ℝ) (v - u) := by
    have hfun : maxwellian s.mass kB (T t) n u = n • fun v : EuclideanSpace ℝ (Fin 3) =>
        TauCeti.heatKernel (kB * T₀ / (2 * s.mass) + D * t) (v - u) := by
      funext v
      rw [s.maxwellian_eq_heatKernel kB (hpos ht.le), hvt ht.le]
      rfl
    have hc : ContDiff ℝ 2 fun v : EuclideanSpace ℝ (Fin 3) =>
        TauCeti.heatKernel (kB * T₀ / (2 * s.mass) + D * t) (v - u) :=
      (TauCeti.contDiff_heatKernel _).comp (contDiff_id.sub contDiff_const)
    rw [hfun, InnerProductSpace.laplacian_smul _ hc.contDiffAt]
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_sub, smul_eq_mul]
  have hev : (fun t => maxwellian s.mass kB (T t) n u v) =ᶠ[nhds t]
      fun t => n * TauCeti.heatKernel (kB * T₀ / (2 * s.mass) + D * t) (v - u) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [s.maxwellian_eq_heatKernel kB (hpos hr.le), hvt hr.le]
  refine (hh.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hl]
  simp only [mul_one]
  ring

/-- The entropy of the Maxwellian that satisfies the equation of diffusion in velocity increases
strictly in time. -/
lemma entropy_diffusion_strictMonoOn {D T₀ : ℝ} {T : ℝ → Temperature}
    (hT : ∀ t, 0 ≤ t → (T t : ℝ) = T₀ + 2 * s.mass * D * t / kB) (hD : 0 < D) (hT₀ : 0 < T₀)
    (hn : 0 < n) (hf₀ : 0 < f₀) :
    StrictMonoOn (fun t => entropy kB f₀ (maxwellian s.mass kB (T t) n u)) (Set.Ici 0) := by
  intro t₁ h₁ t₂ h₂ h
  have hm := s.mass_pos
  have hk := kB.val_pos
  have h₁' : 0 ≤ t₁ := h₁
  refine s.entropy_maxwellian_lt kB ?_ ?_ hn hf₀
  · rw [hT t₁ h₁]
    positivity
  · rw [hT t₁ h₁, hT t₂ h₂]
    gcongr

end ClassicalMechanics.ChargedParticle
