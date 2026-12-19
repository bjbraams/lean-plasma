/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.ParticleMotion.ToroidalPrecession
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!

# The trapped electron mode

The growth of a drift wave that is driven by trapped electrons.

## i. Overview

The model describes a drift wave of small amplitude in a torus with a fraction `f` of trapped
electrons. The passing electrons are in equilibrium along the field. The perturbed distribution of
the trapped electrons, relative to a Maxwellian, is `φ + g`, where `φ` is the potential in units of
`T_e / e`. The wave is slow compared to the bounce motion, so `g` depends on the field-line label
`α`, the time and the constants `x` of the bounce motion, the energy and the pitch angle. It obeys

`∂g/∂t + Ω(x) ∂g/∂α = - ν(x) g - (∂φ/∂t + V(x) ∂φ/∂α)`.

Here `Ω` is the toroidal precession frequency, `ν` the rate at which collisions remove electrons
from the trapped region, and `V` the diamagnetic velocity with its dependence on the energy. The
collision operator is replaced by a loss term. For a wave `exp (i (n α - ω t))` this is

`(ω - d + i ν) g = - (ω - ω_T) φ`, `d = n Ω`, `ω_T = n V`.

The ions are cold, and their continuity equation with the polarization drift is
`ω n_i = (ω_s - b ω) φ`, where `ω_s` is the diamagnetic frequency and `b > 0` is the square of the
perpendicular wave number in units of the ion gyroradius at the electron temperature. With
quasineutrality the dispersion relation is

`(1 + b) ω - ω_s = f ω ⟨(ω - ω_T) / (ω - d + i ν)⟩`

with the average over the trapped electrons. If `d`, `ν` and `ω_T = ω_s` do not depend on `x` it is
a quadratic equation.

* Without collisions it has an unstable solution exactly if
  `((1 - f) ω_s + (1 + b) d)² < 4 (1 + b - f) ω_s d`. This requires that the precession is in the
  direction of the diamagnetic drift, `ω_s d > 0`.
* With collisions, `ν > 0`, there is exactly one unstable solution for every precession frequency.

The second result belongs to the model with one value of the energy. In the model with a
distribution of energies the temperature gradient also contributes to the growth.

## ii. Key results

- `Plasma.bounceAveraged_planeWave_iff` : The equation for a plane wave.
- `Plasma.IsTrappedElectronMode` : The equations of the mode.
- `Plasma.exists_trappedElectronMode_iff` : The dispersion relation.
- `Plasma.exists_unstable_collisionless_iff` : The instability without collisions.
- `Plasma.not_unstable_of_precession_reversed` : Stability for the opposite precession.
- `Plasma.existsUnique_unstable_collisional` : The instability with collisions.

## iii. Table of contents

- A. The bounce-averaged kinetic equation
- B. The dispersion relation
- C. The collisionless mode
- D. The collisional mode

## iv. References

* W. Horton, Drift waves and transport. [ref: horton_1999]
* W. Horton, Turbulent Transport in Magnetized Plasmas. [ref: horton_2018]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open Complex MeasureTheory

/-!

## A. The bounce-averaged kinetic equation

-/

/-- The wave `c exp (i (n α - ω t))` with the toroidal mode number `n` and the frequency `ω`. -/
noncomputable def labelWave (n : ℝ) (ω c : ℂ) (α t : ℝ) : ℂ := c * exp (I * (n * α - ω * t))

/-- The bounce-averaged kinetic equation holds for a plane wave if and only if its amplitudes obey
an algebraic equation. -/
lemma bounceAveraged_planeWave_iff (n Ω ν V : ℝ) (ω φ g : ℂ) :
    (∀ α t, deriv (fun t => labelWave n ω g α t) t + Ω * deriv (fun α => labelWave n ω g α t) α =
      -(ν * labelWave n ω g α t) -
        (deriv (fun t => labelWave n ω φ α t) t + V * deriv (fun α => labelWave n ω φ α t) α)) ↔
      (ω - (n * Ω : ℝ) + I * ν) * g = -((ω - (n * V : ℝ)) * φ) := by
  have ht (c : ℂ) (α t : ℝ) : deriv (fun t => labelWave n ω c α t) t =
      -(I * ω) * labelWave n ω c α t := by
    have h1 : HasDerivAt (fun t : ℝ => I * (n * α - ω * t)) (I * -(ω * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul ω).const_sub _).const_mul I
    refine ((h1.cexp.const_mul c).congr_deriv ?_).deriv
    rw [labelWave]
    ring
  have hα (c : ℂ) (α t : ℝ) : deriv (fun α => labelWave n ω c α t) α =
      I * n * labelWave n ω c α t := by
    have h1 : HasDerivAt (fun α : ℝ => I * (n * α - ω * t)) (I * (n * 1)) α :=
      (((hasDerivAt_id α).ofReal_comp.const_mul (n : ℂ)).sub_const _).const_mul I
    refine ((h1.cexp.const_mul c).congr_deriv ?_).deriv
    rw [labelWave]
    ring
  simp only [ht, hα]
  have he (α t : ℝ) : exp (I * (n * α - ω * t)) ≠ 0 := exp_ne_zero _
  push_cast
  constructor
  · intro h
    have h1 := h 0 0
    simp only [labelWave, ofReal_zero, mul_zero, sub_self, exp_zero, mul_one] at h1
    linear_combination I * h1 + (g * ω - Ω * n * g + (ω - n * V) * φ) * I_sq
  · intro h α t
    simp only [labelWave]
    linear_combination (-I * exp (I * (n * α - ω * t))) * h +
      (ν * g * exp (I * (n * α - ω * t))) * I_sq

/-!

## B. The dispersion relation

-/

variable {X : Type*} [MeasurableSpace X]

/-- The equations for the amplitudes of the trapped electron mode. The measure `σ` is the normalized
distribution of the trapped electrons over the constants `x` of the bounce motion, `f` is the
trapped fraction, `d x` the product of the toroidal mode number and the precession frequency, `ν x`
the collision rate, `ωT x` the diamagnetic frequency at the energy of the particle and `ωs` the
diamagnetic frequency. -/
structure IsTrappedElectronMode (σ : Measure X) (f b ωs : ℝ) (ωT d ν : X → ℝ) (ω φ : ℂ)
    (g : X → ℂ) : Prop where
  /-- The bounce-averaged kinetic equation of the trapped electrons. -/
  kinetic : ∀ x, (ω - d x + I * ν x) * g x = -((ω - ωT x) * φ)
  /-- The continuity equation of the ions, where the ion density is equal to the electron density
  `φ + f ⟨g⟩`. -/
  continuity : ω * (φ + f * ∫ x, g x ∂σ) = (ωs - b * ω) * φ

/-- The dispersion relation of the trapped electron mode. A mode with a potential different from
zero exists if and only if the frequency satisfies it. It is assumed that `ω` is not a resonant
frequency, which holds in particular for each frequency with a positive imaginary part. -/
lemma exists_trappedElectronMode_iff {σ : Measure X} {f b ωs : ℝ} {ωT d ν : X → ℝ} {ω φ : ℂ}
    (hφ : φ ≠ 0) (hω : ∀ x, ω - d x + I * ν x ≠ 0) :
    (∃ g, IsTrappedElectronMode σ f b ωs ωT d ν ω φ g) ↔
      (1 + b) * ω - ωs = f * ω * ∫ x, (ω - ωT x) / (ω - d x + I * ν x) ∂σ := by
  have hint (g : X → ℂ) (hg : ∀ x, (ω - d x + I * ν x) * g x = -((ω - ωT x) * φ)) :
      ∫ x, g x ∂σ = -φ * ∫ x, (ω - ωT x) / (ω - d x + I * ν x) ∂σ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine mul_left_cancel₀ (hω x) ?_
    simp only [hg]
    have := hω x
    field_simp
  constructor
  · rintro ⟨g, h⟩
    have h1 := h.continuity
    rw [hint g h.kinetic] at h1
    refine mul_right_cancel₀ hφ ?_
    linear_combination h1
  · intro h
    have hk (x : X) : (ω - d x + I * ν x) * (-((ω - ωT x) * φ) / (ω - d x + I * ν x)) =
        -((ω - ωT x) * φ) := mul_div_cancel₀ _ (hω x)
    refine ⟨fun x => -((ω - ωT x) * φ) / (ω - d x + I * ν x), hk, ?_⟩
    rw [hint _ hk]
    linear_combination φ * h

/-- Frequencies with a positive imaginary part are not resonant. -/
lemma trappedElectron_not_resonant {ω : ℂ} (hω : 0 < ω.im) {d ν : ℝ} (hν : 0 ≤ ν) :
    ω - d + I * ν ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  linarith

/-- The quadratic polynomial in the dispersion relation for trapped electrons with one value of the
precession frequency and the collision rate. -/
noncomputable def trappedElectronPolynomial (f b ωs d ν : ℝ) (ω : ℂ) : ℂ :=
  ((1 + b) * ω - ωs) * (ω - d + I * ν) - f * ω * (ω - ωs)

/-- A growing mode for trapped electrons with one value of the precession frequency and the
collision rate exists if and only if the frequency is a zero of the quadratic polynomial. -/
lemma exists_trappedElectronMode_const_iff {σ : Measure X} [IsProbabilityMeasure σ]
    {f b ωs d ν : ℝ} {ω φ : ℂ} (hφ : φ ≠ 0) (hω : 0 < ω.im) (hν : 0 ≤ ν) :
    (∃ g, IsTrappedElectronMode σ f b ωs (fun _ => ωs) (fun _ => d) (fun _ => ν) ω φ g) ↔
      trappedElectronPolynomial f b ωs d ν ω = 0 := by
  have h := trappedElectron_not_resonant hω (d := d) hν
  rw [exists_trappedElectronMode_iff hφ fun _ => h, integral_const, probReal_univ, one_smul,
    trappedElectronPolynomial, sub_eq_zero, mul_div_assoc', eq_div_iff h]

/-!

## C. The collisionless mode

-/

variable {f b ωs d ν : ℝ}

/-- **The collisionless trapped electron mode.** Without collisions there is a growing mode if and
only if `((1 - f) ω_s + (1 + b) d)² < 4 (1 + b - f) ω_s d`. -/
lemma exists_unstable_collisionless_iff (hf : f < 1 + b) :
    (∃ ω : ℂ, 0 < ω.im ∧ trappedElectronPolynomial f b ωs d 0 ω = 0) ↔
      ((1 - f) * ωs + (1 + b) * d) ^ 2 < 4 * (1 + b - f) * (ωs * d) := by
  set A := 1 + b - f with hA
  set B := (1 - f) * ωs + (1 + b) * d with hB
  have hA0 : 0 < A := by rw [hA]; linarith
  have hpoly (ω : ℂ) : trappedElectronPolynomial f b ωs d 0 ω =
      A * ω ^ 2 - B * ω + (ωs * d : ℝ) := by
    rw [trappedElectronPolynomial, hA, hB]
    push_cast
    ring
  constructor
  · rintro ⟨ω, hω, h⟩
    rw [hpoly] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [sq] at hre him
    have h1 : 2 * A * ω.re = B := by
      refine mul_right_cancel₀ hω.ne' ?_
      linarith
    have h2 : 4 * A * (ωs * d) - B ^ 2 = 4 * A ^ 2 * ω.im ^ 2 := by
      rw [← h1] at hre ⊢
      linear_combination 4 * A * hre
    have h3 : 0 < 4 * A ^ 2 * ω.im ^ 2 := by positivity
    linarith
  · intro h
    have hD : 0 < 4 * A * (ωs * d) - B ^ 2 := by linarith
    have hs := Real.sqrt_pos.mpr hD
    have hs2 := Real.sq_sqrt hD.le
    set s := √(4 * A * (ωs * d) - B ^ 2)
    refine ⟨⟨B / (2 * A), s / (2 * A)⟩, by positivity, ?_⟩
    rw [hpoly]
    apply Complex.ext
    · simp [sq]
      field_simp
      nlinarith
    · simp [sq]
      field_simp
      ring

/-- Without collisions the mode does not grow if the precession is opposite to the diamagnetic
drift, or zero. -/
lemma not_unstable_of_precession_reversed (hf : f < 1 + b) (hd : ωs * d ≤ 0) :
    ¬ ∃ ω : ℂ, 0 < ω.im ∧ trappedElectronPolynomial f b ωs d 0 ω = 0 := by
  rw [exists_unstable_collisionless_iff hf, not_lt]
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hd).trans (sq_nonneg _)

/-- Without an electric field the precession frequency is proportional to the precession factor. If
deeply trapped particles precess in the direction of the diamagnetic drift then particles with a
negative precession factor, which include the barely trapped ones, do not drive a collisionless
mode. -/
lemma not_unstable_of_precessionFactor_nonpos {C k s : ℝ} (hf : f < 1 + b) (hC : 0 ≤ ωs * C)
    (hG : precessionFactor k s ≤ 0) :
    ¬ ∃ ω : ℂ, 0 < ω.im ∧
      trappedElectronPolynomial f b ωs (C * precessionFactor k s) 0 ω = 0 :=
  not_unstable_of_precession_reversed hf (by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hC hG)

/-!

## D. The collisional mode

-/

/-- A monic quadratic polynomial over the complex numbers is a product of linear factors. -/
private lemma exists_factorization (p q : ℂ) :
    ∃ z₁ z₂ : ℂ, ∀ z, z ^ 2 + p * z + q = (z - z₁) * (z - z₂) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (p ^ 2 - 4 * q) (n := 2) two_pos
  refine ⟨(-p + s) / 2, (-p - s) / 2, fun z => ?_⟩
  linear_combination hs / 4

/-- The factorization of the quadratic polynomial in the dispersion relation. The sum of the
imaginary parts of its zeros is negative. -/
private lemma exists_trappedElectronPolynomial_eq_mul (hf : f < 1 + b) :
    ∃ z₁ z₂ : ℂ, z₁.im + z₂.im = -(ν * (1 + b) / (1 + b - f)) ∧
      ∀ ω, trappedElectronPolynomial f b ωs d ν ω =
        ((1 + b - f : ℝ) : ℂ) * ((ω - z₁) * (ω - z₂)) := by
  set A := 1 + b - f with hA
  have hA0 : 0 < A := by rw [hA]; linarith
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  obtain ⟨z₁, z₂, hz⟩ := exists_factorization
    ((-((1 - f) * ωs + (1 + b) * d) + I * (ν * (1 + b))) / A) ((ωs * d - I * (ν * ωs)) / A)
  have hfac (ω : ℂ) : trappedElectronPolynomial f b ωs d ν ω = A * ((ω - z₁) * (ω - z₂)) := by
    rw [← hz, trappedElectronPolynomial]
    field_simp
    rw [hA]
    push_cast
    ring
  refine ⟨z₁, z₂, ?_, hfac⟩
  have h1 : z₁ + z₂ = ((1 - f) * ωs + (1 + b) * d - I * (ν * (1 + b))) / A := by
    have h0 := hz 0
    have h1 := hz 1
    have h2 : z₁ + z₂ = -((-((1 - f) * ωs + (1 + b) * d) + I * (ν * (1 + b))) / A) := by
      linear_combination h1 - h0
    rw [h2]
    ring
  have h2 := congrArg Complex.im h1
  rw [div_ofReal_im] at h2
  simp at h2
  rw [h2]
  ring

/-- Let the quadratic polynomial `(z - z₁) (z - z₂)` have a positive value at a real point `x`, and
let the sum of the imaginary parts of its zeros be negative. Then one of the zeros lies in the upper
half-plane and the other one in the lower half-plane. -/
private lemma im_pos_and_im_neg_of_mul_eq {z₁ z₂ : ℂ} {x c : ℝ} (hsum : z₁.im + z₂.im < 0)
    (hc : 0 < c) (hval : (x - z₁) * (x - z₂) = (c : ℂ)) :
    (0 < z₁.im ∧ z₂.im < 0) ∨ (0 < z₂.im ∧ z₁.im < 0) := by
  have hre := congrArg Complex.re hval
  have him := congrArg Complex.im hval
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_sub] at hre him
  have him' : (x - z₁.re) * z₂.im + (x - z₂.re) * z₁.im = 0 := by linear_combination -him
  have hre' : 0 < (x - z₁.re) * (x - z₂.re) - z₁.im * z₂.im := by linarith
  set a₁ := x - z₁.re
  set a₂ := x - z₂.re
  rcases lt_or_ge 0 z₁.im with h1 | h1
  · exact .inl ⟨h1, by linarith⟩
  rcases lt_or_ge 0 z₂.im with h2 | h2
  · exact .inr ⟨h2, by linarith⟩
  -- Both imaginary parts would be zero.
  exfalso
  have h3 : 0 ≤ z₁.im * z₂.im := mul_nonneg_of_nonpos_of_nonpos h1 h2
  have h4 : 0 < a₁ * a₂ := by linarith
  have h5 : a₁ * a₂ * z₂.im + a₂ ^ 2 * z₁.im = 0 := by linear_combination a₂ * him'
  have h6 : a₂ ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact h4.false
  have h7 : a₁ * a₂ * z₂.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le h2
  have h8 : a₂ ^ 2 * z₁.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1
  have h9 : z₂.im = 0 := by
    have h10 : a₁ * a₂ * z₂.im = 0 := by linarith
    exact (mul_eq_zero.mp h10).resolve_left h4.ne'
  have h11 : z₁.im = 0 := by
    have h10 : a₂ ^ 2 * z₁.im = 0 := by linarith
    exact (mul_eq_zero.mp h10).resolve_left (pow_ne_zero 2 h6)
  linarith

/-- **The dissipative trapped electron mode.** With collisions there is exactly one growing mode,
for every value of the precession frequency. -/
lemma existsUnique_unstable_collisional (hf0 : 0 < f) (hf : f < 1 + b) (hb : 0 < b)
    (hωs : ωs ≠ 0) (hν : 0 < ν) :
    ∃! ω : ℂ, 0 < ω.im ∧ trappedElectronPolynomial f b ωs d ν ω = 0 := by
  have hA0 : 0 < 1 + b - f := by linarith
  have hA : ((1 + b - f : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA0.ne'
  have hb1 : 0 < 1 + b := by linarith
  obtain ⟨z₁, z₂, hsum, hfac⟩ :=
    exists_trappedElectronPolynomial_eq_mul (ωs := ωs) (d := d) (ν := ν) hf
  have hsum0 : z₁.im + z₂.im < 0 := by
    rw [hsum]
    exact neg_neg_of_pos (by positivity)
  -- the value of the polynomial at the frequency `ω_s / (1 + b)`
  obtain ⟨x, hx⟩ : ∃ x, x = ωs / (1 + b) := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := hx ▸ div_ne_zero hωs hb1.ne'
  have hval : (x - z₁) * (x - z₂) = (f * b * x ^ 2 / (1 + b - f) : ℝ) := by
    rw [ofReal_div, eq_div_iff hA, mul_comm, ← hfac, trappedElectronPolynomial]
    have h1 : ωs = (1 + b) * x := by rw [hx]; field_simp
    rw [h1]
    push_cast
    ring
  have hone := im_pos_and_im_neg_of_mul_eq hsum0 (by positivity) hval
  have hzero (ω : ℂ) : trappedElectronPolynomial f b ωs d ν ω = 0 ↔ ω = z₁ ∨ ω = z₂ := by
    rw [hfac, mul_eq_zero, or_iff_right hA, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨z₁, ⟨h1, (hzero _).mpr (.inl rfl)⟩, fun ω hω => ?_⟩
    rcases (hzero ω).mp hω.2 with h | h
    · exact h
    · exact absurd hω.1 (by rw [h]; exact h2.le.not_gt)
  · refine ⟨z₂, ⟨h1, (hzero _).mpr (.inr rfl)⟩, fun ω hω => ?_⟩
    rcases (hzero ω).mp hω.2 with h | h
    · exact absurd hω.1 (by rw [h]; exact h2.le.not_gt)
    · exact h

end Plasma
