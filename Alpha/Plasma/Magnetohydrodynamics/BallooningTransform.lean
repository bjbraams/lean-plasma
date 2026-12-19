/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Magnetohydrodynamics.Ballooning
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!

# The ballooning transform

Periodic perturbations of a torus as sums of functions on an extended angle.

## i. Overview

A perturbation in a torus has the period `2 π` in the poloidal angle `θ` and the toroidal angle `ζ`.
With magnetic shear this is in conflict with a slow variation along the field lines. The phase
`n (ζ - q θ)` is constant on the field lines, but it is periodic in `θ` only if `n q` is an integer,
and the safety factor `q` varies with the radius. The ballooning transform resolves the conflict.
The amplitude `X` is a function of an angle `ϑ` on the whole line, and the perturbation is the sum

`Φ(q, θ, ζ) = ∑_j X(θ + 2 π j) exp (i n (ζ - q (θ + 2 π j)))`.

The transform assumes that `X` decreases sufficiently fast for `|ϑ| → ∞`. Under this assumption the
sum has both periods for every `q`, and the operators on the torus correspond to operators on the
line.

- The multiplication by a function of `θ` with the period `2 π` is the same on both sides.
- The derivative along the field, `∂/∂θ + q ∂/∂ζ`, corresponds to `d/dϑ`.
- The derivative `(i / n) ∂/∂q` corresponds to the multiplication by `ϑ`. The radial derivative is
  `q'(r) ∂/∂q` up to the slow variation of the amplitude with the radius, which is neglected to
  leading order in `1 / n`.

An equation on the torus with periodic coefficients thus becomes an equation on the line whose
coefficients grow with `ϑ` because of the shear. With the inertia of the plasma the ballooning
equation of the `s`-`α` model is

`((1 + Λ²) X')' = (Γ (1 + Λ²) - α (cos ϑ + Λ sin ϑ)) X`, `Λ = s ϑ - α sin ϑ`,

where `Γ` is the square of the growth rate, measured in units of the inverse time in which an Alfvén
wave moves over the distance `q R` along the field. For an unstable mode, `Γ > 0`, the amplitude
decreases exponentially, and it gives a solution of the equation on the torus. At marginal
stability, `Γ = 0`, the functions `X` and `ϑ X` decrease too slowly in general, and the sums for the
terms of the equation do not converge absolutely. The result then has no direct application.

## ii. Key results

- `Plasma.ballooningTransform` : The transform.
- `Plasma.ballooningTransform_add_two_pi_angle`, `Plasma.ballooningTransform_add_two_pi_toroidal` :
  The periods.
- `Plasma.ballooningTransform_mul` : The multiplication by a periodic function.
- `Plasma.hasDerivAt_ballooningTransform_line` : The derivative along the field.
- `Plasma.hasDerivAt_ballooningTransform_safety` : The derivative with respect to `q`.
- `Plasma.ballooningTransform_of_solution` : The equation on the torus.

## iii. Table of contents

- A. Amplitudes that decrease on the line
- B. The transform and its periods
- C. The derivatives
- D. The ballooning equation on the torus

## iv. References

* J. W. Connor, R. J. Hastie and J. B. Taylor, Shear, periodicity, and plasma ballooning modes.
  [ref: connor_hastie_taylor_1978]
-/

@[expose] public section

namespace Plasma

open Complex

/-!

## A. Amplitudes that decrease on the line

-/

/-- The amplitude decreases at least as fast as `1 / (1 + ϑ²)`. -/
def IsDecreasingAmplitude (X : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ ϑ, ‖X ϑ‖ ≤ C / (1 + ϑ ^ 2)

/-- A bound for the weight at `θ + 2 π j` that is uniform for bounded `θ`. -/
private lemma weight_le {A θ : ℝ} (h : |θ| ≤ A) (j : ℤ) :
    1 / (1 + (θ + 2 * Real.pi * j) ^ 2) ≤ 2 * (1 + A ^ 2) * (1 / (1 + (j : ℝ) ^ 2)) := by
  have h1 : θ ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
  have h2 : (j : ℝ) ^ 2 ≤ (2 * Real.pi * j) ^ 2 := by
    rw [mul_pow]
    have : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    nlinarith [sq_nonneg (j : ℝ)]
  have h3 : 1 + (2 * Real.pi * j) ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + 2 * Real.pi * j) ^ 2) := by
    nlinarith [sq_nonneg (2 * θ + 2 * Real.pi * j), sq_nonneg (θ * (θ + 2 * Real.pi * j))]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc 1 + (j : ℝ) ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + 2 * Real.pi * j) ^ 2) := by linarith
    _ ≤ 2 * (1 + A ^ 2) * (1 + (θ + 2 * Real.pi * j) ^ 2) := by gcongr

/-- The sum of the weights converges. -/
private lemma summable_weight : Summable fun j : ℤ => 1 / (1 + (j : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with j hj
  have h1 : (0 : ℝ) < (j : ℝ) ^ 2 := by
    have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le h1 (by linarith)

/-!

## B. The transform and its periods

-/

/-- The phase factor `exp (i n (ζ - q ϑ))`, which is constant on the field lines. -/
noncomputable def ballooningPhase (n : ℤ) (q ϑ ζ : ℝ) : ℂ := exp (((n * (ζ - q * ϑ) : ℝ) : ℂ) * I)

/-- The absolute value of the phase factor is one. -/
lemma norm_ballooningPhase (n : ℤ) (q ϑ ζ : ℝ) : ‖ballooningPhase n q ϑ ζ‖ = 1 := by
  rw [ballooningPhase, norm_exp_ofReal_mul_I]

/-- The perturbation on the torus with the amplitude `X`, the toroidal mode number `n` and the
safety factor `q`. -/
noncomputable def ballooningTransform (n : ℤ) (X : ℝ → ℂ) (q θ ζ : ℝ) : ℂ :=
  ∑' j : ℤ, X (θ + 2 * Real.pi * j) * ballooningPhase n q (θ + 2 * Real.pi * j) ζ

variable {n : ℤ} {X X' Y : ℝ → ℂ}

/-- The sum converges absolutely. -/
lemma IsDecreasingAmplitude.summable (hX : IsDecreasingAmplitude X) (n : ℤ) (q θ ζ : ℝ) :
    Summable fun j : ℤ =>
      X (θ + 2 * Real.pi * j) * ballooningPhase n q (θ + 2 * Real.pi * j) ζ := by
  obtain ⟨C, hC⟩ := hX
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine Summable.of_norm_bounded (summable_weight.mul_left (C * (2 * (1 + |θ| ^ 2)))) fun j => ?_
  rw [norm_mul, norm_ballooningPhase, mul_one]
  refine (hC _).trans ?_
  rw [div_eq_mul_one_div, mul_assoc C]
  exact mul_le_mul_of_nonneg_left (weight_le le_rfl j) hC0

/-- The perturbation has the period `2 π` in the poloidal angle, for every safety factor. -/
lemma ballooningTransform_add_two_pi_angle (n : ℤ) (X : ℝ → ℂ) (q θ ζ : ℝ) :
    ballooningTransform n X q (θ + 2 * Real.pi) ζ = ballooningTransform n X q θ ζ := by
  rw [ballooningTransform, ballooningTransform, ← (Equiv.addRight (1 : ℤ)).tsum_eq
    fun j : ℤ => X (θ + 2 * Real.pi * j) * ballooningPhase n q (θ + 2 * Real.pi * j) ζ]
  refine tsum_congr fun j => ?_
  have h1 : θ + 2 * Real.pi + 2 * Real.pi * j =
      θ + 2 * Real.pi * ((Equiv.addRight (1 : ℤ)) j : ℤ) := by
    rw [Equiv.coe_addRight]
    push_cast
    ring
  rw [h1]

/-- The perturbation has the period `2 π` in the toroidal angle. -/
lemma ballooningTransform_add_two_pi_toroidal (n : ℤ) (X : ℝ → ℂ) (q θ ζ : ℝ) :
    ballooningTransform n X q θ (ζ + 2 * Real.pi) = ballooningTransform n X q θ ζ := by
  refine tsum_congr fun j => ?_
  rw [ballooningPhase, ballooningPhase, ← mul_one (exp (((n * (ζ - q * (θ + 2 * Real.pi * j)) : ℝ) :
    ℂ) * I)), ← exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The multiplication by a function with the period `2 π`. -/
lemma ballooningTransform_mul {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi)) (n : ℤ)
    (X : ℝ → ℂ) (q θ ζ : ℝ) :
    ballooningTransform n (fun ϑ => f ϑ * X ϑ) q θ ζ = f θ * ballooningTransform n X q θ ζ := by
  rw [ballooningTransform, ballooningTransform, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [show f (θ + 2 * Real.pi * j) = f θ by
    rw [mul_comm (2 * Real.pi)]
    exact hf.int_mul j θ, mul_assoc]

/-- The transform of a sum. -/
lemma ballooningTransform_add (hX : IsDecreasingAmplitude X) (hY : IsDecreasingAmplitude Y)
    (n : ℤ)
    (q θ ζ : ℝ) : ballooningTransform n (fun ϑ => X ϑ + Y ϑ) q θ ζ =
      ballooningTransform n X q θ ζ + ballooningTransform n Y q θ ζ := by
  rw [ballooningTransform, ballooningTransform, ballooningTransform,
    ← (hX.summable n q θ ζ).tsum_add (hY.summable n q θ ζ)]
  exact tsum_congr fun j => add_mul _ _ _

/-!

## C. The derivatives

-/

/-- **The derivative along the field.** The derivative of the perturbation along a field line, in
the direction `∂/∂θ + q ∂/∂ζ`, is the transform of the derivative of the amplitude. -/
lemma hasDerivAt_ballooningTransform_line (hX : IsDecreasingAmplitude X)
    (hX' : IsDecreasingAmplitude X') (hd : ∀ ϑ, HasDerivAt X (X' ϑ) ϑ) (n : ℤ) (q θ ζ : ℝ) :
    HasDerivAt (fun t => ballooningTransform n X q (θ + t) (ζ + q * t))
      (ballooningTransform n X' q θ ζ) 0 := by
  obtain ⟨C, hC⟩ := hX'
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hphase (j : ℤ) (t : ℝ) : ballooningPhase n q (θ + t + 2 * Real.pi * j) (ζ + q * t) =
      ballooningPhase n q (θ + 2 * Real.pi * j) ζ := by
    rw [ballooningPhase, ballooningPhase]
    congr 3
    ring
  have h1 := hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℤ) t => X (θ + t + 2 * Real.pi * j) *
      ballooningPhase n q (θ + t + 2 * Real.pi * j) (ζ + q * t))
    (g' := fun (j : ℤ) t => X' (θ + t + 2 * Real.pi * j) *
      ballooningPhase n q (θ + 2 * Real.pi * j) ζ)
    (summable_weight.mul_left (C * (2 * (1 + (|θ| + 1) ^ 2)))) (t := Set.Ioo (-1) 1) isOpen_Ioo
    isPreconnected_Ioo (fun j t _ => ?_) (fun j t ht => ?_) (y₀ := 0) (y := 0) (by norm_num) ?_
    (by norm_num)
  · simpa only [add_zero, ballooningTransform] using h1
  · simp only [hphase]
    have h2 : HasDerivAt (fun t : ℝ => θ + t + 2 * Real.pi * j) 1 t :=
      ((hasDerivAt_id' t).const_add θ).add_const _
    have h3 := (hd (θ + t + 2 * Real.pi * j)).scomp t h2
    rw [one_smul] at h3
    exact h3.mul_const _
  · rw [norm_mul, norm_ballooningPhase, mul_one]
    refine (hC _).trans ?_
    rw [div_eq_mul_one_div, mul_assoc C]
    refine mul_le_mul_of_nonneg_left (weight_le ?_ j) hC0
    exact (abs_add_le θ t).trans (by linarith [(abs_lt.mpr ht).le])
  · simpa using hX.summable n q θ ζ

/-- **The derivative across the surfaces.** The derivative of the perturbation with respect to the
safety factor is the transform of `- i n ϑ X`. -/
lemma hasDerivAt_ballooningTransform_safety (hX : IsDecreasingAmplitude X)
    (hϑ : IsDecreasingAmplitude fun ϑ => ϑ * X ϑ) (n : ℤ) (q θ ζ : ℝ) :
    HasDerivAt (fun q => ballooningTransform n X q θ ζ)
      (-(n * I) * ballooningTransform n (fun ϑ => ϑ * X ϑ) q θ ζ) q := by
  obtain ⟨C, hC⟩ := hϑ
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have h1 := hasDerivAt_tsum
    (g := fun (j : ℤ) q => X (θ + 2 * Real.pi * j) * ballooningPhase n q (θ + 2 * Real.pi * j) ζ)
    (g' := fun (j : ℤ) q => -(n * I) * (((θ + 2 * Real.pi * j : ℝ) : ℂ) * X (θ + 2 * Real.pi * j) *
      ballooningPhase n q (θ + 2 * Real.pi * j) ζ))
    (summable_weight.mul_left (|(n : ℝ)| * (C * (2 * (1 + |θ| ^ 2))))) (fun j q => ?_)
    (fun j q => ?_) (y₀ := q) (hX.summable n q θ ζ) q
  · rw [tsum_mul_left] at h1
    exact h1
  · have h2 : HasDerivAt (fun q : ℝ => n * (ζ - q * (θ + 2 * Real.pi * j)))
        (-(n * (θ + 2 * Real.pi * j))) q :=
      ((((hasDerivAt_id' q).mul_const (θ + 2 * Real.pi * j)).const_sub ζ).const_mul
        (n : ℝ)).congr_deriv (by ring)
    refine (((h2.ofReal_comp.mul_const I).cexp).const_mul (X (θ + 2 * Real.pi * j))).congr_deriv ?_
    rw [ballooningPhase]
    push_cast
    ring
  · rw [norm_mul, norm_mul _ (ballooningPhase _ _ _ _), norm_ballooningPhase, mul_one, norm_neg,
      norm_mul, norm_I, mul_one, norm_intCast, mul_assoc |(n : ℝ)|]
    refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (abs_nonneg _)
    rw [div_eq_mul_one_div, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (weight_le le_rfl j) hC0

/-!

## D. The ballooning equation on the torus

-/

/-- A bounded function times a decreasing amplitude. -/
private lemma IsDecreasingAmplitude.bdd_mul (hX : IsDecreasingAmplitude X) {f : ℝ → ℂ} {M : ℝ}
    (hf : ∀ ϑ, ‖f ϑ‖ ≤ M) : IsDecreasingAmplitude fun ϑ => f ϑ * X ϑ := by
  obtain ⟨C, hC⟩ := hX
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
  refine ⟨M * C, fun ϑ => ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul (hf ϑ) (hC ϑ) (norm_nonneg _) hM

/-- The sum of two decreasing amplitudes. -/
private lemma IsDecreasingAmplitude.add (hX : IsDecreasingAmplitude X)
    (hY : IsDecreasingAmplitude Y) : IsDecreasingAmplitude fun ϑ => X ϑ + Y ϑ := by
  obtain ⟨C₁, h1⟩ := hX
  obtain ⟨C₂, h2⟩ := hY
  refine ⟨C₁ + C₂, fun ϑ => (norm_add_le _ _).trans ?_⟩
  rw [add_div]
  exact add_le_add (h1 ϑ) (h2 ϑ)

/-- **The equation on the torus.** Let `X` be a solution of the ballooning equation
`((1 + Λ²) X')' = (Γ (1 + Λ²) - α (cos ϑ + Λ sin ϑ)) X` with `Λ = s ϑ - α sin ϑ`, such that `X`,
`ϑ X`, `ϑ² X` and `(1 + Λ²) X'` decrease at least as fast as `1 / (1 + ϑ²)`. This holds for the
unstable modes, `Γ > 0`, whose amplitude decreases exponentially. Let `Φ₀`, `Φ₁`, `Φ₂` and `Ψ` be
the transforms of `X`, `ϑ X`, `ϑ² X` and `(1 + Λ²) X'`. Then the derivative of `Φ₀` along the field
is the transform of `X'`, and the derivative of `Ψ` along the field is
`Γ ((1 + α² sin² θ) Φ₀ - 2 s α sin θ Φ₁ + s² Φ₂) - α ((cos θ - α sin² θ) Φ₀ + s sin θ Φ₁)`. The
functions `Φ₁` and `(i / n) ∂Φ₀/∂q` are equal, likewise `Φ₂` and `(i / n) ∂Φ₁/∂q`, and the
coefficients have the period `2 π`. -/
lemma ballooningTransform_of_solution {s α Γ : ℝ} (hX : IsDecreasingAmplitude X)
    (hϑ : IsDecreasingAmplitude fun ϑ => ϑ * X ϑ)
    (hϑ2 : IsDecreasingAmplitude fun ϑ => ϑ ^ 2 * X ϑ)
    (hP : IsDecreasingAmplitude fun ϑ => ((1 + ballooningShear s α ϑ ^ 2 : ℝ) : ℂ) * X' ϑ)
    (hd : ∀ ϑ, HasDerivAt X (X' ϑ) ϑ)
    (hode : ∀ ϑ, HasDerivAt (fun ϑ => ((1 + ballooningShear s α ϑ ^ 2 : ℝ) : ℂ) * X' ϑ)
      (((Γ * (1 + ballooningShear s α ϑ ^ 2) -
        α * (Real.cos ϑ + ballooningShear s α ϑ * Real.sin ϑ) : ℝ) : ℂ) * X ϑ) ϑ)
    (n : ℤ) (q θ ζ : ℝ) :
    HasDerivAt (fun t => ballooningTransform n X q (θ + t) (ζ + q * t))
        (ballooningTransform n X' q θ ζ) 0 ∧
      HasDerivAt (fun t => ballooningTransform n
          (fun ϑ => ((1 + ballooningShear s α ϑ ^ 2 : ℝ) : ℂ) * X' ϑ) q (θ + t) (ζ + q * t))
        (Γ * ((1 + α ^ 2 * Real.sin θ ^ 2 : ℝ) * ballooningTransform n X q θ ζ -
            (2 * s * α * Real.sin θ : ℝ) * ballooningTransform n (fun ϑ => ϑ * X ϑ) q θ ζ +
            s ^ 2 * ballooningTransform n (fun ϑ => ϑ ^ 2 * X ϑ) q θ ζ) -
          α * ((Real.cos θ - α * Real.sin θ ^ 2 : ℝ) * ballooningTransform n X q θ ζ +
            (s * Real.sin θ : ℝ) * ballooningTransform n (fun ϑ => ϑ * X ϑ) q θ ζ)) 0 := by
  have hX' : IsDecreasingAmplitude X' := by
    obtain ⟨C, hC⟩ := hP
    refine ⟨C, fun ϑ => le_trans ?_ (hC ϑ)⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg (ballooningShear s α ϑ)])
  refine ⟨hasDerivAt_ballooningTransform_line hX hX' hd n q θ ζ, ?_⟩
  set f : ℝ → ℂ := fun ϑ => ((Γ * (1 + α ^ 2 * Real.sin ϑ ^ 2) -
    α * (Real.cos ϑ - α * Real.sin ϑ ^ 2) : ℝ) : ℂ) with hf
  set g : ℝ → ℂ := fun ϑ => ((-(2 * Γ * s * α + α * s) * Real.sin ϑ : ℝ) : ℂ) with hg
  set h : ℝ → ℂ := fun _ => ((Γ * s ^ 2 : ℝ) : ℂ) with hh
  have hfp : Function.Periodic f (2 * Real.pi) := fun ϑ => by
    simp only [hf, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hgp : Function.Periodic g (2 * Real.pi) := fun ϑ => by
    simp only [hg, Real.sin_add_two_pi]
  have hs (ϑ : ℝ) : |Real.sin ϑ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one ϑ
  have hfb (ϑ : ℝ) : ‖f ϑ‖ ≤ |Γ| * (1 + α ^ 2) + |α| * (1 + |α|) := by
    rw [hf, norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg Γ)
      rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg α)]
      exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg α) (hs ϑ)) 1
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        (Real.abs_cos_le_one ϑ) ?_)) (abs_nonneg α)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg α) (hs ϑ)
  have hgb (ϑ : ℝ) : ‖g ϑ‖ ≤ |-(2 * Γ * s * α + α * s)| := by
    rw [hg, norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ϑ)
  have hsum : (fun ϑ => ((Γ * (1 + ballooningShear s α ϑ ^ 2) -
      α * (Real.cos ϑ + ballooningShear s α ϑ * Real.sin ϑ) : ℝ) : ℂ) * X ϑ) =
      fun ϑ => (f ϑ * X ϑ + g ϑ * (ϑ * X ϑ)) + h ϑ * (ϑ ^ 2 * X ϑ) := by
    funext ϑ
    simp only [hf, hg, hh, ballooningShear]
    push_cast
    ring
  have h0 := hX.bdd_mul hfb
  have h1 := hϑ.bdd_mul hgb
  have h2 := hϑ2.bdd_mul (f := h) (M := ‖((Γ * s ^ 2 : ℝ) : ℂ)‖) fun _ => le_rfl
  have h3 := (h0.add h1).add h2
  refine (hasDerivAt_ballooningTransform_line hP (hsum ▸ h3) hode n q θ ζ).congr_deriv ?_
  rw [hsum, ballooningTransform_add (h0.add h1) h2, ballooningTransform_add h0 h1,
    ballooningTransform_mul hfp, ballooningTransform_mul hgp,
    ballooningTransform_mul (f := h) fun _ => rfl]
  simp only [hf, hg, hh]
  push_cast
  ring

end Plasma
