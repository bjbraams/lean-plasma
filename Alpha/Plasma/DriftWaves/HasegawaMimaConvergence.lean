/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.HasegawaMimaDerivation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# The convergence of the ion fluid to the Hasegawa–Mima equation

An estimate of the error of the Hasegawa–Mima model of a cold ion fluid.

## i. Overview

Cold ions in a uniform magnetic field with electrons in equilibrium along the field satisfy, in the
units of the drift ordering with the small parameter `ε`, the equations

`ε (σ (∂ₜ φ + v ⬝ ∇ φ) - κ v_x) + ∇ ⬝ v = 0` and `ε (∂ₜ + v ⬝ ∇) v = -∇φ + v ⨯ e_z`

for the potential `φ` and the velocity `v`. The number `σ > 0` is the square of the ratio of the
unit of length and the ion sound gyroradius. This module compares their solutions with a solution
`Φ` of the Hasegawa–Mima equation. The velocity that belongs to `Φ` is the sum `V` of the electric
drift and of the polarization drift. It satisfies the equations of the ions up to terms of the order
`ε²`.

The equations contain the fast motion, the rotation with the gyrofrequency and the ion sound wave,
with the rates `1 / ε`. The terms of this motion are antisymmetric and do not change the quantity

`E(t) = ∫ (σ (φ - Φ)² + |v - V|²) dx dy`.

Its rate of change is therefore bounded uniformly in `ε`, and the inequality of Grönwall gives

`E(t) ≤ exp (C t) (E(0) + C ε² t)` for `0 ≤ t ≤ T`.

If the initial values agree up to terms of the order `ε` then the potentials and the velocities
differ by terms of the order `ε` on the whole interval, in the mean over the plane.

The constant `C` depends on `Φ`, on `σ`, on `T` and on an upper bound `K` for the divergence of the
velocity of the ions. The result assumes this bound. The equations of the ions are assumed on the
interval `0 ≤ t ≤ T` only, because their smooth solutions may break down after a finite time. The
function `Φ` is assumed to be a solution of the Hasegawa–Mima equation for all times.

## ii. Key results

- `Plasma.comparisonEnergy` : The mean square difference of the solutions.
- `Plasma.comparisonEnergy_le` : The estimate for the difference.
- `Plasma.IsColdIonFlow.difference_le` : The convergence of the potential and the velocity.

## iii. Table of contents

- A. The equations for the difference
- B. Bounds on an interval of time
- C. The estimate

## iv. References

* A. Hasegawa and K. Mima, Pseudo-three-dimensional turbulence in magnetized nonuniform plasma.
  [ref: hasegawa_mima_1978]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane Set ColdIon

/-!

## A. The equations for the difference

-/

/-- The sum `σ χ² + w² + z²` of the squares of three functions. -/
noncomputable def squareSum (σ : ℝ) (χ w z : PeriodicPlane) : PeriodicPlane :=
  σ • (χ * χ) + w * w + z * z

/-- The sum of the squares is nonnegative. -/
lemma squareSum_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (χ w z : PeriodicPlane) (q : ℝ × ℝ × ℝ) :
    0 ≤ squareSum σ χ w z q :=
  add_nonneg (add_nonneg (mul_nonneg hσ (mul_self_nonneg (χ q))) (mul_self_nonneg (w q)))
      (mul_self_nonneg (z q))

/-- The rate of change of the squared difference, up to derivatives with respect to `x` and `y`. The
fast motion with the rate `1 / ε` contributes only to these derivatives. -/
private lemma dt_difference_eq (σ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {χ w z u v a b c d f g R₀ R₁ R₂ : PeriodicPlane}
    (h₀ : ε • (σ • (dt χ + u * dx χ + v * dy χ) + w * a + z * b) + (dx w + dy z) = -(ε ^ 2 • R₀))
    (h₁ : ε • (dt w + u * dx w + v * dy w + w * c + z * d) + dx χ - z = -(ε ^ 2 • R₁))
    (h₂ : ε • (dt z + u * dx z + v * dy z + w * f + z * g) + dy χ + w = -(ε ^ 2 • R₂)) :
    dt (squareSum σ χ w z) =
      ((dx u + dy v) * squareSum σ χ w z - (2 : ℝ) • (χ * w * a + χ * z * b + w * w * c +
        w * z * d + z * w * f + z * z * g) - (2 * ε) • (χ * R₀ + w * R₁ + z * R₂)) +
      dx (-(u * squareSum σ χ w z) - (2 * ε⁻¹) • (χ * w)) +
        dy (-(v * squareSum σ χ w z) - (2 * ε⁻¹) • (χ * z)) := by
  simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat] at h₀ h₁ h₂ ⊢
  set e := algebraMap ℝ PeriodicPlane ε with he
  set i := algebraMap ℝ PeriodicPlane ε⁻¹ with hi
  set S := algebraMap ℝ PeriodicPlane σ with hS
  have hSt : dt S = 0 := dt.map_algebraMap _
  have hSx : dx S = 0 := dx.map_algebraMap _
  have hSy : dy S = 0 := dy.map_algebraMap _
  have hei : e * i = 1 := by rw [he, hi, ← map_mul, mul_inv_cancel₀ hε, map_one]
  have hdx : dx i = 0 := dx.map_algebraMap _
  have hdy : dy i = 0 := dy.map_algebraMap _
  have h2x : dx (2 : PeriodicPlane) = 0 := by
    have h := dx.map_natCast 2
    simpa using h
  have h2y : dy (2 : PeriodicPlane) = 0 := by
    have h := dy.map_natCast 2
    simpa using h
  simp only [squareSum, Algebra.smul_def, ← hS, map_add, map_sub, map_neg, dt_mul, dx_mul, dy_mul,
    hdx, hdy, h2x, h2y, hSt, hSx, hSy]
  linear_combination 2 * i * (χ * h₀ + w * h₁ + z * h₂) -
    2 * (χ * (S * (dt χ + u * dx χ + v * dy χ) + w * a + z * b) +
      w * (dt w + u * dx w + v * dy w + w * c + z * d) +
        z * (dt z + u * dx z + v * dy z + w * f + z * g) +
          e * (χ * R₀ + w * R₁ + z * R₂)) * hei

/-- The errors of the two drifts in the equations for the ions, divided by `ε²`. -/
noncomputable def driftError (σ κ ε : ℝ) (Φ : PeriodicPlane) : Fin 3 → PeriodicPlane :=
  ![polarizationDriftX Φ * (σ • dx Φ - algebraMap ℝ PeriodicPlane κ) +
      polarizationDriftY Φ * (σ • dy Φ),
    convectiveDerivative (electricDriftX Φ + ε • polarizationDriftX Φ)
        (electricDriftY Φ + ε • polarizationDriftY Φ) (polarizationDriftX Φ) +
      polarizationDriftX Φ * dx (electricDriftX Φ) + polarizationDriftY Φ * dy (electricDriftX Φ),
    convectiveDerivative (electricDriftX Φ + ε • polarizationDriftX Φ)
        (electricDriftY Φ + ε • polarizationDriftY Φ) (polarizationDriftY Φ) +
      polarizationDriftX Φ * dx (electricDriftY Φ) + polarizationDriftY Φ * dy (electricDriftY Φ)]

/-- The squared difference of a solution for the ions and of the potential `Φ` with the sum of the
electric drift and the polarization drift. The potential has the weight `σ`. -/
noncomputable def squaredDifference (σ ε : ℝ) (φ u v Φ : PeriodicPlane) : PeriodicPlane :=
  squareSum σ (φ - Φ) (u - (electricDriftX Φ + ε • polarizationDriftX Φ))
    (v - (electricDriftY Φ + ε • polarizationDriftY Φ))

/-- The integral of the squared difference over the plane. -/
noncomputable def comparisonEnergy (σ ε : ℝ) (φ u v Φ : PeriodicPlane) (t : ℝ) : ℝ :=
  PeriodicPlane.integral t (squaredDifference σ ε φ u v Φ)

/-- The left-hand sides of the equations of the ions, which vanish for a solution. -/
private noncomputable def ionResidual (σ ε κ : ℝ) (φ u v : PeriodicPlane) : Fin 3 → PeriodicPlane :=
  ![continuityResidual σ ε κ φ u v, momentumResidualX ε φ u v, momentumResidualY ε φ u v]

/-- The error in the equations for the difference of the two solutions, divided by `ε²`. It is the
error of the drifts where the equations of the ions hold. -/
private noncomputable def differenceError (σ κ ε : ℝ) (φ u v Φ : PeriodicPlane) (i : Fin 3) :
    PeriodicPlane :=
  driftError σ κ ε Φ i - (ε ^ 2)⁻¹ • ionResidual σ ε κ φ u v i

/-- The error is that of the drifts at the times for which the equations of the ions hold. -/
private lemma differenceError_apply {σ κ ε T : ℝ} {φ u v Φ : PeriodicPlane}
    (h : IsColdIonFlow σ ε κ T φ u v) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) (i : Fin 3) :
    differenceError σ κ ε φ u v Φ i (t, x, y) = driftError σ κ ε Φ i (t, x, y) := by
  have h0 : ionResidual σ ε κ φ u v i (t, x, y) = 0 := by
    fin_cases i
    · exact h.continuity t ht x y
    · exact h.momentumX t ht x y
    · exact h.momentumY t ht x y
  rw [differenceError, PeriodicPlane.sub_apply, PeriodicPlane.smul_apply, h0, mul_zero, sub_zero]

/-- The equations for the difference of the two solutions. -/
private lemma difference_equations {σ ε κ : ℝ} (hε : ε ≠ 0) {φ u v Φ : PeriodicPlane}
    (hΦ : IsHasegawaMima σ κ Φ) {U V : PeriodicPlane}
    (hU : U = electricDriftX Φ + ε • polarizationDriftX Φ)
    (hV : V = electricDriftY Φ + ε • polarizationDriftY Φ) :
    ε • (σ • (dt (φ - Φ) + u * dx (φ - Φ) + v * dy (φ - Φ)) +
        (u - U) * (σ • dx Φ - algebraMap ℝ PeriodicPlane κ) + (v - V) * (σ • dy Φ)) +
          (dx (u - U) + dy (v - V)) = -(ε ^ 2 • differenceError σ κ ε φ u v Φ 0) ∧
      ε • (dt (u - U) + u * dx (u - U) + v * dy (u - U) + (u - U) * dx U + (v - V) * dy U) +
          dx (φ - Φ) - (v - V) = -(ε ^ 2 • differenceError σ κ ε φ u v Φ 1) ∧
      ε • (dt (v - V) + u * dx (v - V) + v * dy (v - V) + (u - U) * dx V + (v - V) * dy V) +
          dy (φ - Φ) + (u - U) = -(ε ^ 2 • differenceError σ κ ε φ u v Φ 2) := by
  have e0 := continuityResidual_of_isHasegawaMima hΦ ε
  have e1 := momentumResidualX_eq ε Φ
  have e2 := momentumResidualY_eq ε Φ
  rw [← hU, ← hV] at e0 e1 e2
  have hs (a b : PeriodicPlane) : -(ε ^ 2 • (a - (ε ^ 2)⁻¹ • b)) = -(ε ^ 2 • a) + b := by
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero 2 hε), neg_sub, sub_eq_neg_add]
  simp only [differenceError, hs]
  obtain ⟨F₀, f0⟩ : ∃ F, continuityResidual σ ε κ φ u v = F := ⟨_, rfl⟩
  obtain ⟨F₁, f1⟩ : ∃ F, momentumResidualX ε φ u v = F := ⟨_, rfl⟩
  obtain ⟨F₂, f2⟩ : ∃ F, momentumResidualY ε φ u v = F := ⟨_, rfl⟩
  simp only [ionResidual, f0, f1, f2]
  simp only [driftError, ← hU, ← hV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← e0, ← e1, ← e2]
  simp only [continuityResidual, momentumResidualX, momentumResidualY, convectiveDerivative,
    Algebra.smul_def] at f0 f1 f2 ⊢
  simp only [map_sub]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination f0
  · linear_combination f1
  · linear_combination f2

/-!

## B. Bounds on an interval of time

-/

/-- A smooth function that is linear in `ε` is bounded for `0 ≤ t ≤ T` and `0 < ε ≤ 1`. -/
private lemma exists_bound (a b : PeriodicPlane) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
    ∀ q ∈ Icc 0 T ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi), |(a + ε • b) q| ≤ M := by
  have hK : IsCompact (Icc 0 T ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn a.contDiff.continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn b.contDiff.continuous.continuousOn
  refine ⟨|A| + |B|, by positivity, fun ε hε q hq => ?_⟩
  have h1 := hA q hq
  have h2 := hB q hq
  rw [Real.norm_eq_abs] at h1 h2
  rw [PeriodicPlane.add_apply, PeriodicPlane.smul_apply]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans (le_abs_self A)) ?_)
  rw [abs_mul, abs_of_pos hε.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hε.2).trans (h2.trans (le_abs_self B))

/-- The coefficients in the equations for the difference, which are derivatives of the potential and
of the sum of the two drifts, have a bound that does not depend on `ε`. -/
private lemma exists_bound_coefficients (σ κ : ℝ) (Φ : PeriodicPlane) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ q ∈ Icc 0 T ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
        |(σ • dx Φ - algebraMap ℝ PeriodicPlane κ) q| ≤ M ∧ |(σ • dy Φ) q| ≤ M ∧
        |dx (electricDriftX Φ + ε • polarizationDriftX Φ) q| ≤ M ∧
        |dy (electricDriftX Φ + ε • polarizationDriftX Φ) q| ≤ M ∧
        |dx (electricDriftY Φ + ε • polarizationDriftY Φ) q| ≤ M ∧
        |dy (electricDriftY Φ + ε • polarizationDriftY Φ) q| ≤ M := by
  obtain ⟨M₁, p₁, b₁⟩ := exists_bound (σ • dx Φ - algebraMap ℝ PeriodicPlane κ) 0 T
  obtain ⟨M₂, p₂, b₂⟩ := exists_bound (σ • dy Φ) 0 T
  obtain ⟨M₃, p₃, b₃⟩ := exists_bound (dx (electricDriftX Φ)) (dx (polarizationDriftX Φ)) T
  obtain ⟨M₄, p₄, b₄⟩ := exists_bound (dy (electricDriftX Φ)) (dy (polarizationDriftX Φ)) T
  obtain ⟨M₅, p₅, b₅⟩ := exists_bound (dx (electricDriftY Φ)) (dx (polarizationDriftY Φ)) T
  obtain ⟨M₆, p₆, b₆⟩ := exists_bound (dy (electricDriftY Φ)) (dy (polarizationDriftY Φ)) T
  refine ⟨M₁ + M₂ + M₃ + M₄ + M₅ + M₆, by positivity, fun ε hε q hq => ?_⟩
  have c₁ := b₁ ε hε q hq
  have c₂ := b₂ ε hε q hq
  rw [smul_zero, add_zero] at c₁ c₂
  simp only [map_add, Derivation.map_smul]
  exact ⟨c₁.trans (by linarith), c₂.trans (by linarith), (b₃ ε hε q hq).trans (by linarith),
    (b₄ ε hε q hq).trans (by linarith), (b₅ ε hε q hq).trans (by linarith),
    (b₆ ε hε q hq).trans (by linarith)⟩

/-- The errors of the two drifts in the equations for the ions, divided by `ε²`, have a bound that
does not depend on `ε`. -/
private lemma exists_bound_driftError (σ κ : ℝ) (Φ : PeriodicPlane) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ q ∈ Icc 0 T ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
        ∀ i, |driftError σ κ ε Φ i q| ≤ M := by
  set pX := polarizationDriftX Φ with hpX
  set pY := polarizationDriftY Φ with hpY
  set eX := electricDriftX Φ with heX
  set eY := electricDriftY Φ with heY
  obtain ⟨M₀, p₀, b₀⟩ := exists_bound
    (pX * (σ • dx Φ - algebraMap ℝ PeriodicPlane κ) + pY * (σ • dy Φ)) 0 T
  obtain ⟨M₁, p₁, b₁⟩ := exists_bound (convectiveDerivative eX eY pX + pX * dx eX + pY * dy eX)
    (pX * dx pX + pY * dy pX) T
  obtain ⟨M₂, p₂, b₂⟩ := exists_bound (convectiveDerivative eX eY pY + pX * dx eY + pY * dy eY)
    (pX * dx pY + pY * dy pY) T
  refine ⟨M₀ + M₁ + M₂, by positivity, fun ε hε q hq => ?_⟩
  have c₀ := b₀ ε hε q hq
  have c₁ := b₁ ε hε q hq
  have c₂ := b₂ ε hε q hq
  rw [smul_zero, add_zero] at c₀
  have r₁ : driftError σ κ ε Φ 1 = convectiveDerivative eX eY pX + pX * dx eX + pY * dy eX +
      ε • (pX * dx pX + pY * dy pX) := by
    simp only [driftError, ← heX, ← hpX, ← heY, ← hpY, Matrix.cons_val_one, Matrix.cons_val_zero,
      convectiveDerivative, Algebra.smul_def]
    ring
  have r₂ : driftError σ κ ε Φ 2 = convectiveDerivative eX eY pY + pX * dx eY + pY * dy eY +
      ε • (pX * dx pY + pY * dy pY) := by
    simp only [driftError, ← heX, ← hpX, ← heY, ← hpY, Matrix.cons_val,
      convectiveDerivative, Algebra.smul_def]
    ring
  rw [← r₁] at c₁
  rw [← r₂] at c₂
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  exact ⟨c₀.trans (by linarith), c₁.trans (by linarith), c₂.trans (by linarith)⟩

/-- The integral is monotone for functions that are ordered on one period. -/
private lemma integral_le_of_le {f g : PeriodicPlane} {t : ℝ}
    (h : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ y ∈ Icc 0 (2 * Real.pi), f (t, x, y) ≤ g (t, x, y)) :
    PeriodicPlane.integral t f ≤ PeriodicPlane.integral t g := by
  have hc (f : PeriodicPlane) :
      Continuous fun x => ∫ y in (0 : ℝ)..2 * Real.pi, f (t, x, y) :=
    (contDiff_integral_y f).continuous.comp (by fun_prop : Continuous fun x : ℝ => (t, x))
  rw [integral_apply, integral_apply]
  exact intervalIntegral.integral_mono_on Real.two_pi_pos.le ((hc f).intervalIntegrable _ _)
    ((hc g).intervalIntegrable _ _) fun x hx =>
      intervalIntegral.integral_mono_on Real.two_pi_pos.le (f.intervalIntegrable_y _ _ _ _)
        (g.intervalIntegrable_y _ _ _ _) fun y hy => h x hx y hy

/-- The pointwise bound for the rate of change. -/
private lemma rate_le {M K σ ε χ w z D a b c d f g R₀ R₁ R₂ : ℝ} (hσ : 0 < σ) (hD : D ≤ K)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) (hf : |f| ≤ M) (hg : |g| ≤ M)
    (h₀ : |R₀| ≤ M) (h₁ : |R₁| ≤ M) (h₂ : |R₂| ≤ M) :
    D * (σ * (χ * χ) + w * w + z * z) - 2 * (χ * w * a + χ * z * b + w * w * c + w * z * d +
        z * w * f + z * z * g) - 2 * ε * (χ * R₀ + w * R₁ + z * R₂) ≤
      (K + (5 * M + 1) * (1 + σ⁻¹)) * (σ * (χ * χ) + w * w + z * z) + 3 * M ^ 2 * ε ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h (x y a : ℝ) (ha : |a| ≤ M) : -(2 * (x * y * a)) ≤ M * (x * x + y * y) := by
    obtain ⟨h1, h2⟩ := abs_le.mp ha
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (x - y)),
      mul_nonneg (by linarith : 0 ≤ M + a) (sq_nonneg (x + y))]
  have h' (x R : ℝ) (hR : |R| ≤ M) : -(2 * ε * (x * R)) ≤ x * x + M ^ 2 * ε ^ 2 := by
    have h1 : R ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp hR).1 (abs_le.mp hR).2
    nlinarith [sq_nonneg (x + ε * R), mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)]
  have hD' : D * (σ * (χ * χ) + w * w + z * z) ≤ K * (σ * (χ * χ) + w * w + z * z) :=
    mul_le_mul_of_nonneg_right hD
      (add_nonneg (add_nonneg (mul_nonneg hσ.le (mul_self_nonneg χ)) (mul_self_nonneg w))
        (mul_self_nonneg z))
  have t1 := h χ w a ha
  have t2 := h χ z b hb
  have t3 := h w w c hc
  have t4 := h w z d hd
  have t5 := h z w f hf
  have t6 := h z z g hg
  have t7 := h' χ R₀ h₀
  have t8 := h' w R₁ h₁
  have t9 := h' z R₂ h₂
  have t10 := mul_nonneg hM (mul_self_nonneg χ)
  have t11 : χ * χ + w * w + z * z ≤ (1 + σ⁻¹) * (σ * (χ * χ) + w * w + z * z) := by
    have e1 : (1 + σ⁻¹) * (σ * (χ * χ) + w * w + z * z) = χ * χ + w * w + z * z +
        (σ * (χ * χ) + σ⁻¹ * (w * w) + σ⁻¹ * (z * z)) := by
      field_simp
      ring
    rw [e1, le_add_iff_nonneg_right]
    have e2 := mul_self_nonneg χ
    have e3 := mul_self_nonneg w
    have e4 := mul_self_nonneg z
    positivity
  have t12 := mul_le_mul_of_nonneg_left t11 (by linarith : 0 ≤ 5 * M + 1)
  linarith

/-!

## C. The estimate

-/

/-- The inequality of Grönwall for a function with `y' ≤ L y + s`. -/
private lemma le_exp_mul_of_deriv_le {y y' : ℝ → ℝ} {L s T : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hy : ∀ t, HasDerivAt y (y' t) t) (h : ∀ t ∈ Icc 0 T, y' t ≤ L * y t + s) :
    ∀ t ∈ Icc 0 T, y t ≤ Real.exp (L * t) * (y 0 + s * t) := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (-(L * t)) * y t - s * t)
      (Real.exp (-(L * t)) * (y' t - L * y t) - s) t := by
    refine (((((hasDerivAt_id' t).const_mul L).fun_neg.exp).fun_mul (hy t)).fun_sub
      ((hasDerivAt_id' t).const_mul s)).congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun t => Real.exp (-(L * t)) * y t - s * t) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have h1 := h t (Ioo_subset_Icc_self ht)
    have h2 : Real.exp (-(L * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hL ht.1.le
      linarith)
    have h3 := mul_le_mul_of_nonneg_left (by linarith : y' t - L * y t ≤ s)
      (Real.exp_pos (-(L * t))).le
    have h4 := mul_le_mul_of_nonneg_right h2 hs
    linarith
  intro t ht
  have h1 := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at h1
  have h2 : y t = Real.exp (L * t) * (Real.exp (-(L * t)) * y t) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Let `Φ` be a solution of the Hasegawa–Mima equation. There is a constant `C` such that for every
`ε` in `(0, 1]` and every solution for the ions whose velocity has a divergence of at most `K` for
`0 ≤ t ≤ T`, the difference of the solutions satisfies `E(t) ≤ exp (C t) (E(0) + C ε² t)` on this
interval. -/
lemma comparisonEnergy_le {σ κ : ℝ} (hσ : 0 < σ) {Φ : PeriodicPlane} (hΦ : IsHasegawaMima σ κ Φ)
    (T : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ φ u v : PeriodicPlane, IsColdIonFlow σ ε κ T φ u v →
      (∀ t ∈ Icc 0 T, ∀ x y, (dx u + dy v) (t, x, y) ≤ K) →
        ∀ t ∈ Icc 0 T, comparisonEnergy σ ε φ u v Φ t ≤
          Real.exp (C * t) * (comparisonEnergy σ ε φ u v Φ 0 + C * ε ^ 2 * t) := by
  -- The bounds for the coefficients and for the errors.
  obtain ⟨M₁, p₁, b₁⟩ := exists_bound_coefficients σ κ Φ T
  obtain ⟨M₂, p₂, b₂⟩ := exists_bound_driftError σ κ Φ T
  set M := M₁ + M₂ with hM
  set s := PeriodicPlane.integral 0 (1 : PeriodicPlane) with hs
  have hs0 : 0 ≤ s := PeriodicPlane.integral_nonneg _ (fun _ => zero_le_one) 0
  refine ⟨K + (5 * M + 1) * (1 + σ⁻¹) + 3 * M ^ 2 * s, by positivity, fun ε hε φ u v h hdiv => ?_⟩
  obtain ⟨g₀, g₁, g₂⟩ := difference_equations (φ := φ) (u := u) (v := v) hε.1.ne' hΦ rfl rfl
  have hid := dt_difference_eq σ hε.1.ne' g₀ g₁ g₂
  have hderiv := hasDerivAt_integral_of_eq hid
  have hL : 0 ≤ K + (5 * M + 1) * (1 + σ⁻¹) := by positivity
  have hmain := le_exp_mul_of_deriv_le (T := T) hL (s := 3 * M ^ 2 * ε ^ 2 * s) (by positivity)
    hderiv fun t ht => ?_
  · intro t ht
    refine (hmain t ht).trans ?_
    have hE : 0 ≤ comparisonEnergy σ ε φ u v Φ 0 := by
      refine PeriodicPlane.integral_nonneg _ (fun q => ?_) 0
      exact squareSum_nonneg hσ.le _ _ _ q
    have e1 : 0 ≤ 3 * M ^ 2 * s := by positivity
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ht.1)) ?_ (Real.exp_pos _).le
    · nlinarith [sq_nonneg ε]
    · have := ht.1
      exact add_nonneg hE (by positivity)
  · set S := squareSum σ (φ - Φ) (u - (electricDriftX Φ + ε • polarizationDriftX Φ))
      (v - (electricDriftY Φ + ε • polarizationDriftY Φ))
    have hint : (K + (5 * M + 1) * (1 + σ⁻¹)) * PeriodicPlane.integral t S +
        3 * M ^ 2 * ε ^ 2 * s = PeriodicPlane.integral t ((K + (5 * M + 1) * (1 + σ⁻¹)) • S +
          (3 * M ^ 2 * ε ^ 2) • (1 : PeriodicPlane)) := by
      rw [map_add, map_smul, map_smul]
      rfl
    rw [hint]
    refine integral_le_of_le fun x hx y hy => ?_
    have hq : (t, x, y) ∈ Icc 0 T ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) := ⟨ht, hx, hy⟩
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := b₁ ε hε _ hq
    have r (i : Fin 3) : |differenceError σ κ ε φ u v Φ i (t, x, y)| ≤ M₂ := by
      rw [differenceError_apply h ht]
      exact b₂ ε hε _ hq i
    have hone : (3 * M ^ 2 * ε ^ 2) * (1 : PeriodicPlane) (t, x, y) = 3 * M ^ 2 * ε ^ 2 :=
      mul_one _
    change _ ≤ _ + (3 * M ^ 2 * ε ^ 2) * (1 : PeriodicPlane) (t, x, y)
    rw [hone]
    exact rate_le hσ (hdiv t ht x y) (c₁.trans (by linarith)) (c₂.trans (by linarith))
      (c₃.trans (by linarith)) (c₄.trans (by linarith)) (c₅.trans (by linarith))
      (c₆.trans (by linarith)) ((r 0).trans (by linarith)) ((r 1).trans (by linarith))
      ((r 2).trans (by linarith))

/-- Let the initial values for the ions agree with those of a solution `Φ` of the Hasegawa–Mima
equation up to terms of the order `ε` in the mean. Then for `0 ≤ t ≤ T` the potential differs from
`Φ`, and the velocity from the electric drift of `Φ`, by terms of the order `ε` in the mean. -/
lemma IsColdIonFlow.difference_le {σ κ : ℝ} (hσ : 0 < σ) {Φ : PeriodicPlane}
    (hΦ : IsHasegawaMima σ κ Φ) (T : ℝ) {K : ℝ} (hK : 0 ≤ K) (C₀ : ℝ) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ φ u v : PeriodicPlane, IsColdIonFlow σ ε κ T φ u v →
      (∀ t ∈ Icc 0 T, ∀ x y, (dx u + dy v) (t, x, y) ≤ K) →
        comparisonEnergy σ ε φ u v Φ 0 ≤ C₀ * ε ^ 2 → ∀ t ∈ Icc 0 T,
          PeriodicPlane.integral t
            (squareSum σ (φ - Φ) (u - electricDriftX Φ) (v - electricDriftY Φ)) ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, hmain⟩ := comparisonEnergy_le hσ hΦ T hK
  obtain ⟨N, -, hN⟩ := exists_bound (polarizationDriftX Φ * polarizationDriftX Φ +
    polarizationDriftY Φ * polarizationDriftY Φ) 0 T
  set s := PeriodicPlane.integral 0 (1 : PeriodicPlane) with hs
  refine ⟨2 * (Real.exp (C * T) * (C₀ + C * T)) + 2 * N * s, fun ε hε φ u v h hdiv h0 t ht => ?_⟩
  have h1 := hmain ε hε φ u v h hdiv t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h2 : comparisonEnergy σ ε φ u v Φ t ≤ Real.exp (C * T) * (C₀ + C * T) * ε ^ 2 := by
    refine h1.trans ?_
    rw [mul_assoc (Real.exp (C * T))]
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)) ?_ ?_
      (Real.exp_pos _).le
    · have h3 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC (sq_nonneg ε))
      linarith
    · exact add_nonneg (PeriodicPlane.integral_nonneg _ (fun q => squareSum_nonneg hσ.le _ _ _ q) 0)
        (mul_nonneg (mul_nonneg hC (sq_nonneg ε)) ht.1)
  have h4 : PeriodicPlane.integral t
      (squareSum σ (φ - Φ) (u - electricDriftX Φ) (v - electricDriftY Φ)) ≤
        PeriodicPlane.integral t ((2 : ℝ) • squaredDifference σ ε φ u v Φ +
          (2 * N * ε ^ 2) • (1 : PeriodicPlane)) := by
    refine integral_le_of_le fun x hx y hy => ?_
    have h5 := hN ε hε (t, x, y) ⟨ht, hx, hy⟩
    rw [smul_zero, add_zero] at h5
    have h6 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h5) (sq_nonneg ε)
    have hone : (2 * N * ε ^ 2) * (1 : PeriodicPlane) (t, x, y) = 2 * N * ε ^ 2 := mul_one _
    change _ ≤ _ + (2 * N * ε ^ 2) * (1 : PeriodicPlane) (t, x, y)
    rw [hone]
    simp only [squaredDifference, squareSum, PeriodicPlane.add_apply, PeriodicPlane.sub_apply,
      PeriodicPlane.mul_apply, PeriodicPlane.smul_apply] at h6 ⊢
    generalize φ (t, x, y) - Φ (t, x, y) = a at *
    generalize polarizationDriftX Φ (t, x, y) = p at *
    generalize polarizationDriftY Φ (t, x, y) = q at *
    generalize electricDriftX Φ (t, x, y) = e at *
    generalize electricDriftY Φ (t, x, y) = f at *
    nlinarith [sq_nonneg (u (t, x, y) - (e + ε * p) - ε * p),
      sq_nonneg (v (t, x, y) - (f + ε * q) - ε * q), mul_nonneg hσ.le (mul_self_nonneg a)]
  refine h4.trans ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change 2 * comparisonEnergy σ ε φ u v Φ t + 2 * N * ε ^ 2 * s ≤ _
  linarith

end Plasma
