/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-!

# The radially local drift-kinetic equation

The balance equations if the radial drift of the perturbation is neglected.

## i. Overview

In a torus the motion of guiding centers is described by a radial coordinate `r`, a poloidal angle
`θ` and the parallel velocity `u`. The rates of change of these coordinates, multiplied by the
Jacobian of phase space, are functions `a`, `b` and `c` of `(r, θ, u)`. The motion preserves phase
space volume, `∂a/∂r + ∂b/∂θ + ∂c/∂u = 0`.

The operator `a ∂f/∂r + b ∂f/∂θ + c ∂f/∂u` describes the full orbits. Its product with a
quantity `g` that is constant along the motion has an integral over `θ` and `u` that is the radial
derivative of a flux. In a confined plasma the total amount of the quantity is therefore conserved.

The radially local form of the theory omits the term `a ∂f/∂r`, and the radius becomes a
parameter. The integral of the product with `g` is then `∫ f ∂(a g)/∂r`, which is not a radial
derivative. The local equation therefore contains sources of particles, momentum and energy that are
absent for the full orbits. The sources vanish if the radial drift `a g` does not depend on the
radius. The term that is lost is `∫ a g ∂f/∂r`.

## ii. Key results

- `Plasma.RadialOrbitModel` : The rates of change of the coordinates.
- `Plasma.RadialOrbitModel.fullOperator`, `Plasma.RadialOrbitModel.localOperator` : The two forms of
  the operator.
- `Plasma.RadialOrbitModel.integral_fullOperator` : The balance for the full orbits.
- `Plasma.RadialOrbitModel.integral_localOperator` : The balance for the local form.
- `Plasma.RadialOrbitModel.radial_derivative_sub_source` : The term that is lost.

## iii. Table of contents

- A. The model
- B. Integrals over angle and velocity
- C. The two balances

## iv. References

* R. D. Hazeltine, Recursive derivation of drift-kinetic equation. [ref: hazeltine_1973]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The model

-/

/-- The rates of change of the radius, the poloidal angle and the parallel velocity multiplied by
the Jacobian, as functions of `(r, θ, u)`. The parallel velocity is in the interval `[-U, U]`. -/
structure RadialOrbitModel where
  /-- The Jacobian times the rate of change of the radius. -/
  a : ℝ × ℝ × ℝ → ℝ
  /-- The Jacobian times the rate of change of the angle. -/
  b : ℝ × ℝ × ℝ → ℝ
  /-- The Jacobian times the rate of change of the parallel velocity. -/
  c : ℝ × ℝ × ℝ → ℝ
  /-- The largest parallel velocity. -/
  U : ℝ
  /-- The bound `U` of the parallel velocity is not negative. -/
  U_nonneg : 0 ≤ U
  /-- The rate `a` is continuously differentiable. -/
  contDiff_a : ContDiff ℝ 1 a
  /-- The rate `b` is continuously differentiable. -/
  contDiff_b : ContDiff ℝ 1 b
  /-- The rate `c` is continuously differentiable. -/
  contDiff_c : ContDiff ℝ 1 c
  /-- The rate of change of the angle is periodic in the angle. -/
  periodic_b : ∀ r u, b (r, 2 * Real.pi, u) = b (r, 0, u)
  /-- The motion preserves the volume of phase space. -/
  incompressible : ∀ q, fderiv ℝ a q (1, 0, 0) + fderiv ℝ b q (0, 1, 0) +
    fderiv ℝ c q (0, 0, 1) = 0

namespace RadialOrbitModel

variable (m : RadialOrbitModel) {f g : ℝ × ℝ × ℝ → ℝ}

/-- The operator `a ∂f/∂r + b ∂f/∂θ + c ∂f/∂u` of the full orbits. -/
noncomputable def fullOperator (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  m.a q * fderiv ℝ f q (1, 0, 0) + m.b q * fderiv ℝ f q (0, 1, 0) + m.c q * fderiv ℝ f q (0, 0, 1)

/-- The operator `b ∂f/∂θ + c ∂f/∂u` of the radially local form. -/
noncomputable def localOperator (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  m.b q * fderiv ℝ f q (0, 1, 0) + m.c q * fderiv ℝ f q (0, 0, 1)

/-!

## B. Integrals over angle and velocity

-/

/-- The integral over one period of the angle and over the parallel velocity. -/
noncomputable def surfaceIntegral (h : ℝ × ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ w in Icc ((0, -m.U) : ℝ × ℝ) (2 * Real.pi, m.U), h (r, w)

/-- A continuous function is integrable over the poloidal angle and the bounded range of parallel
velocities at each radius. -/
private lemma integrableOn {h : ℝ × ℝ × ℝ → ℝ} (hh : Continuous h) (r : ℝ) :
    IntegrableOn (fun w : ℝ × ℝ => h (r, w)) (Icc ((0, -m.U) : ℝ × ℝ) (2 * Real.pi, m.U)) :=
  (hh.comp (by fun_prop : Continuous fun w : ℝ × ℝ => (r, w))).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The derivative of a continuously differentiable function in a fixed direction is continuous. -/
private lemma continuous_partial {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (v : ℝ × ℝ × ℝ) :
    Continuous fun q => fderiv ℝ h q v :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The radial derivative of an integral over angle and velocity. -/
lemma hasDerivAt_surfaceIntegral {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (r : ℝ) :
    HasDerivAt (m.surfaceIntegral h) (m.surfaceIntegral (fun q => fderiv ℝ h q (1, 0, 0)) r) r := by
  have h1 := (hasFDerivAt_setIntegral_of_contDiff (μ := volume) (H := ℝ) (V := ℝ × ℝ) hh
    (isCompact_Icc (a := ((0, -m.U) : ℝ × ℝ)) (b := (2 * Real.pi, m.U))) r).hasDerivAt
  refine h1.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · exact (((hh.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun w : ℝ × ℝ =>
      (r, w))).clm_comp continuous_const).continuousOn.integrableOn_compact isCompact_Icc

/-- The integral of the divergence with respect to angle and velocity is zero if the flux is
periodic in the angle and vanishes at the ends of the interval of velocities. -/
private lemma surfaceIntegral_divergence {P Q : ℝ × ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (r : ℝ) (hper : ∀ u, P (r, 2 * Real.pi, u) = P (r, 0, u))
    (hend : ∀ θ, Q (r, θ, m.U) = 0 ∧ Q (r, θ, -m.U) = 0) :
    m.surfaceIntegral (fun q => fderiv ℝ P q (0, 1, 0) + fderiv ℝ Q q (0, 0, 1)) r = 0 := by
  have hs {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (w : ℝ × ℝ) :
      HasFDerivAt (fun w : ℝ × ℝ => h (r, w)) ((fderiv ℝ h (r, w)).comp (.inr ℝ ℝ (ℝ × ℝ))) w :=
    HasFDerivAt.comp (f := fun w : ℝ × ℝ => (r, w)) w
      (hh.differentiable one_ne_zero (r, w)).hasFDerivAt
      ((hasFDerivAt_const r w).prodMk (hasFDerivAt_id w))
  have hc : Continuous fun w : ℝ × ℝ =>
      fderiv ℝ P (r, w) (0, 1, 0) + fderiv ℝ Q (r, w) (0, 0, 1) :=
    ((continuous_partial hP _).add (continuous_partial hQ _)).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ => (r, w))
  have h1 := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun w => P (r, w))
    (fun w => Q (r, w)) (fun w => (fderiv ℝ P (r, w)).comp (.inr ℝ ℝ (ℝ × ℝ)))
    (fun w => (fderiv ℝ Q (r, w)).comp (.inr ℝ ℝ (ℝ × ℝ))) (0, -m.U) (2 * Real.pi, m.U)
    ⟨by positivity, by simpa using m.U_nonneg⟩
    (fun w _ => (hs hP w).continuousAt.continuousWithinAt)
    (fun w _ => (hs hQ w).continuousAt.continuousWithinAt) (fun w _ => hs hP w)
    (fun w _ => hs hQ w) (by simpa using hc.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hper, hend, intervalIntegral.integral_zero, sub_self, zero_add] at h1
  simpa [surfaceIntegral] using h1

/-- The product rule for the derivative in a fixed direction. -/
private lemma fderiv_mul_apply {h k : ℝ × ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 1 k)
    (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q => h q * k q) q v = h q * fderiv ℝ k q v + k q * fderiv ℝ h q v := by
  rw [fderiv_fun_mul (hh.differentiable one_ne_zero q) (hk.differentiable one_ne_zero q)]
  rfl

/-!

## C. The two balances

-/

/-- The balance for the radially local form. If `g` is constant along the full orbits, the integral
of `g` times the local operator is `∫ f ∂(a g)/∂r`. -/
lemma integral_localOperator (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : ∀ r u, f (r, 2 * Real.pi, u) = f (r, 0, u))
    (hgp : ∀ r u, g (r, 2 * Real.pi, u) = g (r, 0, u))
    (hend : ∀ r θ, f (r, θ, m.U) = 0 ∧ f (r, θ, -m.U) = 0) (hg0 : ∀ q, m.fullOperator g q = 0)
    (r : ℝ) : m.surfaceIntegral (fun q => g q * m.localOperator f q) r =
      m.surfaceIntegral (fun q => f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0)) r := by
  have ha := m.contDiff_a
  have hb := m.contDiff_b
  have hc := m.contDiff_c
  have h1 := m.surfaceIntegral_divergence (P := fun q => m.b q * (g q * f q))
    (Q := fun q => m.c q * (g q * f q)) (hb.mul (hg.mul hf)) (hc.mul (hg.mul hf)) r
    (fun u => by simp only [m.periodic_b, hfp, hgp]) (fun θ => by simp [hend])
  have h2 (q : ℝ × ℝ × ℝ) : fderiv ℝ (fun q => m.b q * (g q * f q)) q (0, 1, 0) +
      fderiv ℝ (fun q => m.c q * (g q * f q)) q (0, 0, 1) = g q * m.localOperator f q -
        f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0) := by
    rw [fderiv_mul_apply hb (hg.mul hf), fderiv_mul_apply hc (hg.mul hf), fderiv_mul_apply hg hf,
      fderiv_mul_apply hg hf, fderiv_mul_apply ha hg, localOperator]
    have h3 := hg0 q
    rw [fullOperator] at h3
    linear_combination f q * h3 + g q * f q * m.incompressible q
  simp only [h2] at h1
  have hc1 : Continuous fun q => g q * m.localOperator f q :=
    hg.continuous.mul ((hb.continuous.mul (continuous_partial hf _)).add
      (hc.continuous.mul (continuous_partial hf _)))
  have hc2 : Continuous fun q => f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0) :=
    hf.continuous.mul (continuous_partial (ha.mul hg) _)
  have h4 : m.surfaceIntegral (fun q => g q * m.localOperator f q -
      f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0)) r =
        m.surfaceIntegral (fun q => g q * m.localOperator f q) r -
          m.surfaceIntegral (fun q => f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0)) r :=
    integral_sub (m.integrableOn hc1 r) (m.integrableOn hc2 r)
  exact sub_eq_zero.mp (h4.symm.trans h1)

/-- The term that is lost in the radially local form. The radial derivative of the flux of `g`
exceeds the source in the local form by `∫ a g ∂f/∂r`. -/
lemma radial_derivative_sub_source (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (r : ℝ) :
    deriv (m.surfaceIntegral fun q => m.a q * g q * f q) r -
        m.surfaceIntegral (fun q => f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0)) r =
      m.surfaceIntegral (fun q => m.a q * g q * fderiv ℝ f q (1, 0, 0)) r := by
  have hag := m.contDiff_a.mul hg
  rw [(m.hasDerivAt_surfaceIntegral (hag.mul hf) r).deriv, sub_eq_iff_eq_add]
  have h1 : m.surfaceIntegral (fun q => fderiv ℝ (fun q => m.a q * g q * f q) q (1, 0, 0)) r =
      m.surfaceIntegral (fun q => m.a q * g q * fderiv ℝ f q (1, 0, 0) +
        f q * fderiv ℝ (fun q => m.a q * g q) q (1, 0, 0)) r := by
    simp only [fderiv_mul_apply hag hf]
  refine h1.trans ?_
  exact integral_add (m.integrableOn (hag.continuous.mul (continuous_partial hf _)) r)
    (m.integrableOn (hf.continuous.mul (continuous_partial hag _)) r)

/-- The balance for the full orbits. If `g` is constant along the full orbits, the integral of `g`
times the full operator is the radial derivative of the flux `∫ a g f`. -/
lemma integral_fullOperator (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : ∀ r u, f (r, 2 * Real.pi, u) = f (r, 0, u))
    (hgp : ∀ r u, g (r, 2 * Real.pi, u) = g (r, 0, u))
    (hend : ∀ r θ, f (r, θ, m.U) = 0 ∧ f (r, θ, -m.U) = 0) (hg0 : ∀ q, m.fullOperator g q = 0)
    (r : ℝ) : m.surfaceIntegral (fun q => g q * m.fullOperator f q) r =
      deriv (m.surfaceIntegral fun q => m.a q * g q * f q) r := by
  have hc1 : Continuous fun q => m.a q * g q * fderiv ℝ f q (1, 0, 0) :=
    (m.contDiff_a.continuous.mul hg.continuous).mul (continuous_partial hf _)
  have hc2 : Continuous fun q => g q * m.localOperator f q :=
    hg.continuous.mul ((m.contDiff_b.continuous.mul (continuous_partial hf _)).add
      (m.contDiff_c.continuous.mul (continuous_partial hf _)))
  have h1 : m.surfaceIntegral (fun q => g q * m.fullOperator f q) r =
      m.surfaceIntegral (fun q => m.a q * g q * fderiv ℝ f q (1, 0, 0)) r +
        m.surfaceIntegral (fun q => g q * m.localOperator f q) r := by
    refine Eq.trans ?_ (integral_add (m.integrableOn hc1 r) (m.integrableOn hc2 r))
    refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
    simp only [fullOperator, localOperator]
    ring
  rw [h1, m.integral_localOperator hf hg hfp hgp hend hg0, ← m.radial_derivative_sub_source hf hg]
  ring

end RadialOrbitModel

end Plasma
