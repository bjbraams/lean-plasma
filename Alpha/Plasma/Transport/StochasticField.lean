/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
/-!

# Transport along stochastic field lines

The heat conduction that results from the random walk of field lines.

## i. Overview

In a stochastic magnetic field the radial displacement `Δr` of a field line over the length `l` has
the mean square `2 D_m l`. The constant `D_m` is the diffusion coefficient of the field lines and
has the dimension of a length. A particle with the velocity `v_∥` that follows a field line without
collisions covers the length `|v_∥| t` in the time `t`. Its mean-square displacement divided by
`2 t` is therefore `D_m |v_∥|`. The average over a Maxwellian distribution is `D_m v_t / √π` with
the thermal speed `v_t = √(2 k_B T / m)`.

The diffusion coefficient of the field lines is given. Drifts and collisions, which take particles
from one field line to another, are neglected.

## ii. Key results

- `Plasma.IsFieldLineDiffusion` : The law of the mean-square displacement of field lines.
- `Plasma.IsFieldLineDiffusion.particleDiffusivity` : The diffusion coefficient of particles with a
  given parallel velocity.
- `ClassicalMechanics.ChargedParticle.stochasticDiffusivity_maxwellian` : The average over a
  Maxwellian distribution.

## iii. Table of contents

- A. Particles that follow the field lines
- B. The average over a Maxwellian distribution

## iv. References

* A. B. Rechester and M. N. Rosenbluth, Electron heat transport in a tokamak with destroyed
  magnetic surfaces. [ref: rechester_rosenbluth_1978]
-/

@[expose] public section

open KineticTheory
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open MeasureTheory ProbabilityTheory KineticTheory.VelocityDistribution

namespace Plasma

/-!

## A. Particles that follow the field lines

-/

/-- The mean square of the radial displacement `Δr l` of the field lines over the length `l` is
`2 D_m l`. The average is over the probability measure `P`, which describes the choice of the field
line. -/
def IsFieldLineDiffusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Δr : ℝ → Ω → ℝ)
    (Dm : ℝ) : Prop := ∀ l, 0 ≤ l → ∫ ω, Δr l ω ^ 2 ∂P = 2 * Dm * l

/-- Particles with the parallel velocity `v` that follow the field lines diffuse with the
coefficient `D_m |v|`. -/
lemma IsFieldLineDiffusion.particleDiffusivity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δr : ℝ → Ω → ℝ} {Dm : ℝ} (h : IsFieldLineDiffusion P Δr Dm) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ ω, Δr (|v| * t) ω ^ 2 ∂P) / (2 * t) = Dm * |v| := by
  rw [h _ (mul_nonneg (abs_nonneg v) ht.le)]
  field_simp

/-!

## B. The average over a Maxwellian distribution

-/

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (s : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature} {n : ℝ}

/-- The mean absolute value of a velocity component in a Maxwellian distribution at rest is
`v_t / √π`. -/
lemma integral_abs_mul_maxwellian (hT : 0 < (T : ℝ)) (i : Fin 3) :
    ∫ v, |v i| * maxwellian s.mass kB T n 0 v = n * (thermalSpeed s.mass kB T / √Real.pi) := by
  rw [maxwellian_eq_gaussianDistribution s.mass_pos,
    integral_comp_apply_mul_gaussianDistribution
        (fun _ => velocityVariance_ne_zero s.mass_pos kB hT) i]
  have h := TauCeti.Probability.integral_abs_gaussianReal (velocityVariance s.mass kB T)
  rw [two_mul_velocityVariance s.mass_pos, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (thermalSpeed_nonneg s.mass kB T)] at h
  rw [← h]
  rfl

/-- The average of the diffusion coefficient `D_m |v_∥|` over a Maxwellian distribution is
`D_m v_t / √π`. -/
lemma stochasticDiffusivity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) (Dm : ℝ) (i : Fin 3) :
    (∫ v, Dm * |v i| * maxwellian s.mass kB T n 0 v) / n = Dm * thermalSpeed s.mass kB T /
        √Real.pi := by
  simp only [mul_assoc, integral_const_mul]
  rw [s.integral_abs_mul_maxwellian kB hT]
  field_simp

end ClassicalMechanics.ChargedParticle
