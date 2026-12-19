/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Alpha.Plasma.Fusion.SlowingDown
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
/-!

# The drag on fast ions

The drag on fast ions by electrons and by thermal ions.

## i. Overview

In the Coulomb interaction with an isotropic distribution of field particles only the particles that
are slower than the test particle exert a net drag on it, as in the theorem of Newton for a
spherical shell. For a Maxwellian distribution with the thermal speed `v_t` the fraction of slower
particles is `H(v / v_t)` with `H(x) = erf x - 2 x exp (-x²) / √π`, and the drag of the species is
proportional to `H(v / v_t) / v²`.

The speed of a fast ion from a fusion reaction lies between the thermal speeds of the ions and of
the electrons. Almost all ions are slower, so that their drag is proportional to `1 / v²`. For the
electrons `H(x)` is close to `4 x³ / (3 √π)`, which gives a drag proportional to `v`. Together this
is the law `dv/dt = -(v³ + v_c³) / (τ v²)`, with explicit bounds for the relative error.

The particles also diffuse in velocity. For field particles with the temperature `T` the coefficient
of diffusion parallel to the velocity is `T / (m v)` times the drag, by the relation of Einstein. In
the steady distribution function of slowing down the diffusive flux is at most `3 T / (m v²)` times
the flux by the drag.

## ii. Key results

- `Plasma.slowerFraction` : The fraction of slower particles in a Maxwellian distribution.
- `Plasma.slowerFraction_bounds` : The approximation for low speeds.
- `Plasma.one_sub_slowerFraction_le` : The approximation for high speeds.
- `Plasma.fastIonDrag_bounds` : The law of slowing down with its error.
- `Plasma.abs_diffusiveFlux_le` : The size of the neglected diffusion in velocity.

## iii. Table of contents

- A. The fraction of slower particles
- B. The drag
- C. Diffusion in velocity

## iv. References

* J. D. Gaffey, Energetic ion distribution resulting from neutral beam injection in tokamaks.
  [ref: gaffey_1976]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 31 and 32, for the
  slowing down of a test particle and its limits for low and high speed. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Set TauCeti
open scoped Real

/-!

## A. The fraction of slower particles

-/

/-- The fraction `erf x - 2 x exp (-x²) / √π` of the particles of a Maxwellian distribution with a
speed less than `x` times the thermal speed. -/
noncomputable def slowerFraction (x : ℝ) : ℝ := Real.erf x - 2 / √π * (x * Real.exp (-x ^ 2))

/-- No particle has a speed less than zero. -/
@[simp] lemma slowerFraction_zero : slowerFraction 0 = 0 := by simp [slowerFraction]

/-- The derivative is the Maxwellian distribution `4 x² exp (-x²) / √π` of the speed. -/
lemma hasDerivAt_slowerFraction (x : ℝ) :
    HasDerivAt slowerFraction (4 / √π * x ^ 2 * Real.exp (-x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * -(2 * x)) x := by
    simpa using ((hasDerivAt_id x).fun_pow 2).fun_neg.exp
  refine ((Real.hasDerivAt_erf x).sub
    (((hasDerivAt_id x).fun_mul h1).const_mul (2 / √π))).congr_deriv ?_
  simp only [id]
  ring

/-- A comparison of two functions that are equal at zero by their derivatives. -/
private lemma le_of_deriv_le {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 = g 0) (h : ∀ x, 0 < x → f' x ≤ g' x) {x : ℝ}
    (hx : 0 ≤ x) : f x ≤ g x := by
  have h1 : MonotoneOn (fun x => g x - f x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => ((hg x).fun_sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).fun_sub (hf x)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [((hg x).fun_sub (hf x)).deriv]
    exact sub_nonneg.mpr (h x hx)
  have h2 := h1 self_mem_Ici (mem_Ici.mpr hx) hx
  simp only [h0, sub_self] at h2
  linarith

/-- At low speed the fraction of slower particles is close to `4 x³ / (3 √π)`. The relative
error is at most `3 x² / 5`. -/
lemma slowerFraction_bounds {x : ℝ} (hx : 0 ≤ x) :
    4 / (3 * √π) * x ^ 3 * (1 - 3 / 5 * x ^ 2) ≤ slowerFraction x ∧
      slowerFraction x ≤ 4 / (3 * √π) * x ^ 3 := by
  have hc : 0 ≤ 4 / √π := by positivity
  have h3 (x : ℝ) : HasDerivAt (fun x : ℝ => 4 / (3 * √π) * x ^ 3) (4 / √π * x ^ 2) x := by
    refine ((hasDerivAt_pow 3 x).const_mul _).congr_deriv ?_
    field_simp
    ring
  have h5 (x : ℝ) : HasDerivAt (fun x : ℝ => 4 / (3 * √π) * x ^ 3 * (1 - 3 / 5 * x ^ 2))
      (4 / √π * x ^ 2 * (1 - x ^ 2)) x := by
    have h1 := (h3 x).fun_mul (((hasDerivAt_pow 2 x).const_mul (3 / 5 : ℝ)).const_sub 1)
    refine h1.congr_deriv ?_
    field_simp
    ring
  constructor
  · refine le_of_deriv_le h5 hasDerivAt_slowerFraction (by simp) (fun x _ => ?_) hx
    have := Real.add_one_le_exp (-x ^ 2)
    gcongr
    linarith
  · refine le_of_deriv_le hasDerivAt_slowerFraction h3 (by simp) (fun x _ => ?_) hx
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- The fraction of faster particles is at most `2 exp (-x²) (x + 1 / (2 x)) / √π` for `x > 0`. -/
lemma one_sub_slowerFraction_le {x : ℝ} (hx : 0 < x) :
    1 - slowerFraction x ≤ 2 / √π * (x + 1 / (2 * x)) * Real.exp (-x ^ 2) := by
  set F : ℝ → ℝ := fun x => 2 / √π * (x + 1 / (2 * x)) * Real.exp (-x ^ 2) + slowerFraction x
  have hF {y : ℝ} (hy : 0 < y) :
      HasDerivAt F (-(1 / (√π * y ^ 2) * Real.exp (-y ^ 2))) y := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-y ^ 2) * -(2 * y)) y := by
      simpa using ((hasDerivAt_id y).fun_pow 2).fun_neg.exp
    have h2 : HasDerivAt (fun x : ℝ => x + 1 / (2 * x)) (1 - 1 / (2 * y ^ 2)) y := by
      refine ((hasDerivAt_id y).fun_add ((hasDerivAt_const y (1 : ℝ)).fun_div
        ((hasDerivAt_id y).const_mul 2) (mul_ne_zero two_ne_zero hy.ne'))).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    refine (((h2.const_mul (2 / √π)).fun_mul h1).add (hasDerivAt_slowerFraction y)).congr_deriv ?_
    field_simp
    ring
  have hanti : AntitoneOn F (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun y hy => (hF (hx.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hF (hx.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy0 := hx.trans_le (interior_subset hy)
    rw [(hF hy0).deriv, neg_nonpos]
    positivity
  have hge (y : ℝ) (hy : x ≤ y) : Real.erf y ≤ F x := by
    have hy0 := hx.trans_le hy
    refine le_trans ?_ (hanti self_mem_Ici hy hy)
    have h1 : 0 ≤ 1 / (√π * y) * Real.exp (-y ^ 2) := by positivity
    have h2 : F y = Real.erf y + 1 / (√π * y) * Real.exp (-y ^ 2) := by
      simp only [F, slowerFraction]
      field_simp
      ring
    linarith
  have h := le_of_tendsto Real.tendsto_erf_atTop (Filter.eventually_atTop.mpr ⟨x, hge⟩)
  simp only [F] at h
  linarith

/-- The fraction of slower particles is at most one. -/
lemma slowerFraction_le_one {x : ℝ} (hx : 0 ≤ x) : slowerFraction x ≤ 1 := by
  have h1 := Real.erf_le_one x
  have h2 : 0 ≤ 2 / √π * (x * Real.exp (-x ^ 2)) := by positivity
  rw [slowerFraction]
  linarith

/-!

## B. The drag

-/

/-- The deceleration of a fast ion by electrons with the thermal speed `ve` and by ions with the
thermal speed `vi`. The coefficients `Ae` and `Ai` contain the densities, the charges, the masses
and the Coulomb logarithms. -/
noncomputable def fastIonDrag (Ae Ai ve vi v : ℝ) : ℝ :=
  (Ae * slowerFraction (v / ve) + Ai * slowerFraction (v / vi)) / v ^ 2

/-- The slowing-down time on the electrons. -/
noncomputable def electronSlowingDownTime (Ae ve : ℝ) : ℝ := 3 * √π * ve ^ 3 / (4 * Ae)

/-- The speed at which the drag by the ions is equal to the drag by the electrons, for speeds
between the thermal speeds of the ions and the electrons. -/
noncomputable def criticalSpeed (Ae Ai ve : ℝ) : ℝ :=
  (3 * √π * Ai / (4 * Ae)) ^ (1 / 3 : ℝ) * ve

/-- For speeds between the thermal speeds of the ions and the electrons the deceleration of a fast
ion is `(v³ + v_c³) / (τ v²)`. The relative error of the electron part is at most `3 v² / (5 v_e²)`
and the relative error of the ion part is exponentially small in `v² / v_i²`. -/
lemma fastIonDrag_bounds {Ae Ai ve vi v : ℝ} (hAe : 0 < Ae) (hAi : 0 ≤ Ai) (hve : 0 < ve)
    (hvi : 0 < vi) (hv : 0 < v) :
    fastIonDrag Ae Ai ve vi v ≤
        -slowingDownRate (electronSlowingDownTime Ae ve) (criticalSpeed Ae Ai ve) v ∧
      (v ^ 3 * (1 - 3 / 5 * (v / ve) ^ 2) + criticalSpeed Ae Ai ve ^ 3 *
        (1 - 2 / √π * (v / vi + 1 / (2 * (v / vi))) * Real.exp (-(v / vi) ^ 2))) /
          (electronSlowingDownTime Ae ve * v ^ 2) ≤ fastIonDrag Ae Ai ve vi v := by
  have hcube : criticalSpeed Ae Ai ve ^ 3 = 3 * √π * Ai / (4 * Ae) * ve ^ 3 := by
    rw [criticalSpeed, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have he := slowerFraction_bounds (div_pos hv hve).le
  have hi := one_sub_slowerFraction_le (div_pos hv hvi)
  have hi' := slowerFraction_le_one (div_pos hv hvi).le
  have hform (a b : ℝ) : (v ^ 3 * a + criticalSpeed Ae Ai ve ^ 3 * b) /
      (electronSlowingDownTime Ae ve * v ^ 2) =
        (Ae * (4 / (3 * √π) * (v / ve) ^ 3 * a) + Ai * b) / v ^ 2 := by
    rw [hcube, electronSlowingDownTime]
    field_simp
  constructor
  · have h1 := hform 1 1
    simp only [mul_one] at h1
    rw [slowingDownRate, neg_div, neg_neg, h1, fastIonDrag]
    have h2 := mul_le_mul_of_nonneg_left he.2 hAe.le
    have h3 := mul_le_mul_of_nonneg_left hi' hAi
    gcongr
    linarith
  · rw [hform, fastIonDrag]
    have h2 := mul_le_mul_of_nonneg_left he.1 hAe.le
    gcongr
    linarith

/-!

## C. Diffusion in velocity

-/

/-- The steady distribution function of slowing down varies slowly, `|v f'(v)| ≤ 3 f(v)`. -/
lemma abs_mul_deriv_slowingDown_le {τ vc S₀ v : ℝ} (hτ : 0 < τ) (hvc : 0 ≤ vc) (hS : 0 ≤ S₀)
    (hv : 0 < v) :
    |v * deriv (fun v => S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))) v| ≤
      3 * (S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))) := by
  have hpos : 0 < v ^ 3 + vc ^ 3 := by positivity
  have h1 : HasDerivAt (fun v => S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3)))
      (-(3 * v ^ 2 / (v ^ 3 + vc ^ 3) * (S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))))) v := by
    refine ((hasDerivAt_const v (S₀ * τ)).fun_div
      (((hasDerivAt_pow 3 v).add_const (vc ^ 3)).const_mul (4 * π))
        (by positivity)).congr_deriv ?_
    field_simp
    push_cast
    ring
  rw [h1.deriv, abs_mul, abs_neg, abs_of_pos hv, abs_of_nonneg (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc', div_le_iff₀ hpos]
  nlinarith [pow_nonneg hvc 3]

/-- The flux in velocity by parallel diffusion with the coefficient `D v = T / (m v)` times the
deceleration `a`, that field particles of the temperature `T` cause, is at most `3 T / (m v²)` times
the flux `a f` by the drag. -/
lemma abs_diffusiveFlux_le {τ vc S₀ v m T a : ℝ} (hτ : 0 < τ) (hvc : 0 ≤ vc) (hS : 0 ≤ S₀)
    (hv : 0 < v) (hm : 0 < m) (hT : 0 ≤ T) (ha : 0 ≤ a) :
    |T / (m * v) * a * deriv (fun v => S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))) v| ≤
      3 * T / (m * v ^ 2) * (a * (S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3)))) := by
  have h1 := abs_mul_deriv_slowingDown_le (v := v) hτ hvc hS hv
  have h2 : T / (m * v) * a * deriv (fun v => S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))) v =
      T * a / (m * v ^ 2) * (v * deriv (fun v => S₀ * τ / (4 * π * (v ^ 3 + vc ^ 3))) v) := by
    field_simp
  rw [h2, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

end Plasma
