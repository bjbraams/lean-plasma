/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.FluidModel.ConvectiveDerivative
public import Alpha.Plasma.Waves.DoubleAdiabaticWaves
public import Physlib.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Alpha.SpaceAndTime.Space.CrossProductIdentities
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# The linearization of the double-adiabatic equations

The equations of small perturbations with separate parallel and perpendicular pressures.

## i. Overview

The double-adiabatic model of Chew, Goldberger and Low consists of the equations

* `∂ₜ ρ + ∇ ⬝ (ρ u) = 0`,
* `ρ (∂ₜ u + (u ⬝ ∇) u) + ∇ ⬝ P = (∇ ⨯ B) ⨯ B / μ₀` with `P = p⊥ 1 + (p∥ - p⊥) B B / B²`,
* `d/dt (p⊥ / (ρ |B|)) = 0` and `d/dt (p∥ |B|² / ρ³) = 0`,
* `∂ₜ B = ∇ ⨯ (u ⨯ B)` and `∇ ⬝ B = 0`.

This module linearizes them about a uniform plasma at rest with the field `B` along the third axis.
Each field has the form `c + ε Re (a exp (i (kx x + kz z - ω t)))` with the uniform value `c`, the
complex amplitude `a` and the small parameter `ε`. The derivative of each equation with respect to
`ε` at `ε = 0` is the real part of an amplitude times the same exponential function. All these
derivatives vanish, at all times and points, if and only if the amplitudes satisfy the linear
equations of `Plasma.IsDoubleAdiabaticMode`. The dispersion relation and the thresholds of the
firehose and the mirror instability then follow from the nonlinear model.

The linearization is formal. The existence of solutions of the nonlinear equations close to the
linear waves is not shown.

## ii. Key results

- `Plasma.doubleAdiabaticResidual`, `Plasma.IsDoubleAdiabaticFlow` : The nonlinear model.
- `Plasma.perturbedField` : A uniform value with a plane wave of small amplitude.
- `Plasma.hasDerivAt_doubleAdiabaticResidual` : The terms of first order in the amplitude.
- `Plasma.isDoubleAdiabaticFlow_uniform` : The uniform plasma at rest.
- `Plasma.isDoubleAdiabaticMode_iff_linearization` : The linear equations.

## iii. Table of contents

- A. The nonlinear model
- B. Plane waves
- C. Derivatives with respect to the amplitude
- D. The linearized equations

## iv. References

* G. F. Chew, M. L. Goldberger and F. E. Low, The Boltzmann equation and the one-fluid hydromagnetic
  equations in the absence of particle collisions. [ref: chew_goldberger_low_1956]
* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures. Part 1.
  CGL description and collisionless fluid hierarchy. [ref: hunana_2019]
-/

@[expose] public section

namespace Plasma

open Electromagnetism Time Space Matrix Topology Filter
open Complex (I)

/-!

## A. The nonlinear model

-/

/-- The component `i j` of the pressure tensor `p⊥ 1 + (p∥ - p⊥) B B / B²`. -/
noncomputable def anisotropicPressure (pPar pPerp : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℝ :=
  (if i = j then pPerp else 0) + (pPar - pPerp) * (B i * B j / ‖B‖ ^ 2)

/-- The differences of the two sides of the equations of the double-adiabatic model, in the order
continuity equation, equation of motion, `p⊥ / (ρ |B|)`, `p∥ |B|² / ρ³`, induction equation and
divergence of the magnetic field. -/
noncomputable def doubleAdiabaticResidual (𝓕 : FreeSpace) (ρ pPar pPerp : Time → Space → ℝ)
    (u B : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) :
    Fin 1 ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 3 ⊕ Fin 1 → ℝ
  | .inl _ => ∂ₜ (fun t => ρ t x) t + ∑ j, ∂[j] (fun x => ρ t x * u t x j) x
  | .inr (.inl i) => ρ t x * (∂ₜ (fun t => u t x i) t + ∑ j, u t x j * ∂[j] (fun x => u t x i) x) +
      ∑ j, ∂[j] (fun x => anisotropicPressure (pPar t x) (pPerp t x) (B t x) i j) x -
        𝓕.μ₀⁻¹ * ((∇ ⨯ B t) x ⨯ₑ₃ B t x) i
  | .inr (.inr (.inl n)) => convectiveDeriv u (if n = 0 then
      fun t x => pPerp t x / (ρ t x * ‖B t x‖) else
        fun t x => pPar t x * ‖B t x‖ ^ 2 / ρ t x ^ 3) t x
  | .inr (.inr (.inr (.inl i))) => ∂ₜ (fun t => B t x i) t - (∇ ⨯ fun x => u t x ⨯ₑ₃ B t x) x i
  | .inr (.inr (.inr (.inr _))) => ∑ j, ∂[j] (fun x => B t x j) x

/-- The mass density, the two pressures, the velocity and the magnetic field satisfy the equations
of the double-adiabatic model. -/
structure IsDoubleAdiabaticFlow (𝓕 : FreeSpace) (ρ pPar pPerp : Time → Space → ℝ)
    (u B : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The equations of the model. -/
  equation : ∀ t x n, doubleAdiabaticResidual 𝓕 ρ pPar pPerp u B t x n = 0
  /-- The mass density is positive. -/
  density_pos : ∀ t x, 0 < ρ t x
  /-- The magnetic field is not zero. -/
  magneticField_ne_zero : ∀ t x, B t x ≠ 0
  /-- The mass density is differentiable in time and space. -/
  differentiable_density : Differentiable ℝ ↿ρ
  /-- The parallel pressure is differentiable in time and space. -/
  differentiable_parallelPressure : Differentiable ℝ ↿pPar
  /-- The perpendicular pressure is differentiable in time and space. -/
  differentiable_perpendicularPressure : Differentiable ℝ ↿pPerp
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿u
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿B

/-!

## B. Plane waves

-/

/-- The real part of `a exp (i (kx x + kz z - ω t))`. -/
noncomputable def realPlaneWave (kx kz : ℝ) (ω a : ℂ) (t : Time) (x : Space) : ℝ :=
  (a * Complex.exp (I * (kx * x 0 + kz * x 2 - ω * t.val))).re

/-- The uniform value `c` with a plane wave of the amplitude `ε a`. -/
noncomputable def perturbedField (kx kz : ℝ) (ω : ℂ) (c : ℝ) (a : ℂ) (ε : ℝ) (t : Time)
    (x : Space) : ℝ :=
  c + ε * realPlaneWave kx kz ω a t x

/-- The vector field with the components `c i + ε Re (a i exp (i (kx x + kz z - ω t)))`. -/
noncomputable def perturbedVector (kx kz : ℝ) (ω : ℂ) (c : Fin 3 → ℝ) (a : Fin 3 → ℂ) (ε : ℝ)
    (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => perturbedField kx kz ω (c i) (a i) ε t x

/-- The wavevector `(kx, 0, kz)`. -/
def obliqueWaveVector (kx kz : ℝ) : Fin 3 → ℝ := ![kx, 0, kz]

variable {kx kz : ℝ} {ω : ℂ}

/-- The plane wave is linear in the amplitude. -/
lemma realPlaneWave_add (a b : ℂ) (t : Time) (x : Space) : realPlaneWave kx kz ω (a + b) t x =
    realPlaneWave kx kz ω a t x + realPlaneWave kx kz ω b t x := by
  simp only [realPlaneWave, add_mul, Complex.add_re]

/-- A real factor of the amplitude. -/
lemma realPlaneWave_real_mul (c : ℝ) (a : ℂ) (t : Time) (x : Space) :
    realPlaneWave kx kz ω (c * a) t x = c * realPlaneWave kx kz ω a t x := by
  simp only [realPlaneWave, mul_assoc, Complex.re_ofReal_mul]

/-- The plane wave with the amplitude zero. -/
lemma realPlaneWave_zero (t : Time) (x : Space) : realPlaneWave kx kz ω 0 t x = 0 := by
  simp [realPlaneWave]

/-- The plane wave is a smooth function of the time. -/
lemma contDiff_realPlaneWave_time (a : ℂ) (x : Space) :
    ContDiff ℝ 2 fun t => realPlaneWave kx kz ω a t x := by
  have h : ContDiff ℝ 2 fun t : Time => (t.val : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun t : Time => t.val)
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul h)))))

/-- The plane wave is a smooth function of the position. -/
lemma contDiff_realPlaneWave_space (a : ℂ) (t : Time) :
    ContDiff ℝ 2 (realPlaneWave kx kz ω a t) := by
  have h (i : Fin 3) : ContDiff ℝ 2 fun x : Space => ((x i : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun x : Space => x i)
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (((contDiff_const.mul (h 0)).add (contDiff_const.mul (h 2))).sub
      contDiff_const))))

/-- The time derivative multiplies the amplitude by `-i ω`. -/
lemma time_deriv_realPlaneWave (a : ℂ) (t : Time) (x : Space) :
    ∂ₜ (fun t => realPlaneWave kx kz ω a t x) t = realPlaneWave kx kz ω (-(I * ω) * a) t x := by
  have h : HasFDerivAt (fun t : Time => t.val) (fderiv ℝ (fun t : Time => t.val) t) t :=
    (by fun_prop : DifferentiableAt ℝ (fun t : Time => t.val) t).hasFDerivAt
  have h1 : fderiv ℝ (fun t : Time => t.val) t 1 = 1 := Time.fderiv_val t
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp t h)
  have h3 := Complex.reCLM.hasFDerivAt.comp t
    ((((h2.const_mul ω).const_sub (kx * (x 0 : ℂ) + kz * (x 2 : ℂ))).const_mul I).cexp.const_mul a)
  rw [Time.deriv_eq]
  refine (congrArg (fun L => L 1) h3.fderiv).trans ?_
  simp [h1, realPlaneWave]
  ring

/-- The derivative with respect to the coordinate `j` multiplies the amplitude by `i k_j`. -/
lemma space_deriv_realPlaneWave (a : ℂ) (t : Time) (x : Space) (j : Fin 3) :
    ∂[j] (realPlaneWave kx kz ω a t) x =
      realPlaneWave kx kz ω (I * obliqueWaveVector kx kz j * a) t x := by
  have h (i : Fin 3) := Complex.ofRealCLM.hasFDerivAt.comp x
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x i) x).hasFDerivAt
  have h2 := Complex.reCLM.hasFDerivAt.comp x ((((((h 0).const_mul (kx : ℂ)).fun_add
    ((h 2).const_mul (kz : ℂ))).sub_const (ω * t.val)).const_mul I).cexp.const_mul a)
  rw [Space.deriv_eq]
  refine (congrArg (fun L => L (Space.basis j)) h2.fderiv).trans ?_
  fin_cases j <;> simp [realPlaneWave, obliqueWaveVector, Space.basis_apply] <;> ring

/-- A plane wave with a wavevector that is not zero vanishes at all times and points only if its
amplitude is zero. -/
lemma realPlaneWave_eq_zero_iff (hk : kx ≠ 0 ∨ kz ≠ 0) (a : ℂ) :
    (∀ t x, realPlaneWave kx kz ω a t x = 0) ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h t x => by rw [h, realPlaneWave_zero]⟩
  have hφ (φ : ℝ) : ∃ x : Space, (kx * x 0 + kz * x 2 : ℝ) = φ := by
    rcases hk with hk | hk
    · exact ⟨(φ / kx) • Space.basis 0, by simp [Space.basis_apply, mul_div_cancel₀ _ hk]⟩
    · exact ⟨(φ / kz) • Space.basis 2, by simp [Space.basis_apply, mul_div_cancel₀ _ hk]⟩
  have key (φ : ℝ) : (a * Complex.exp (I * φ)).re = 0 := by
    obtain ⟨x, hx⟩ := hφ φ
    have h1 := h 0 x
    rw [realPlaneWave] at h1
    rw [← hx]
    push_cast
    simpa using h1
  have h1 := key 0
  have h2 := key (Real.pi / 2)
  have e2 : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
    rw [mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [e2] at h2
  simp at h1 h2
  exact Complex.ext h1 h2

/-!

## C. Derivatives with respect to the amplitude

-/

section Swap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative with respect to a parameter commutes with a derivative in the direction `v`. -/
lemma hasDerivAt_fderiv_param {F : ℝ → V → ℝ} {f : V → ℝ} {x : V}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × V => F q.1 q.2) (0, x))
    (hf : ∀ y, HasDerivAt (fun ε => F ε y) (f y) 0) (v : V) :
    HasDerivAt (fun ε => fderiv ℝ (F ε) x v) (fderiv ℝ f x v) 0 := by
  set G : ℝ × V → ℝ := fun q => F q.1 q.2 with hG
  have hd : ∀ᶠ q in 𝓝 ((0 : ℝ), x), DifferentiableAt ℝ G q :=
    (hF.eventually (by simp)).mono fun q hq => hq.differentiableAt two_ne_zero
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, x)) (0, x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := (hF.isSymmSndFDerivAt (by simp)) (1, 0) (0, v)
  have hi1 (ε : ℝ) (y : V) : HasFDerivAt (fun y : V => ((ε, y) : ℝ × V))
      (ContinuousLinearMap.inr ℝ ℝ V) y := hasFDerivAt_prodMk_right ε y
  have hi2 (ε : ℝ) (y : V) : HasFDerivAt (fun ε : ℝ => ((ε, y) : ℝ × V))
      (ContinuousLinearMap.inl ℝ ℝ V) ε := hasFDerivAt_prodMk_left ε y
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), fderiv ℝ (F ε) x v = fderiv ℝ G (ε, x) (0, v) := by
    have hc : Tendsto (fun ε : ℝ => (ε, x)) (𝓝 0) (𝓝 (0, x)) := by
      exact (by fun_prop : Continuous fun ε : ℝ => (ε, x)).tendsto 0
    filter_upwards [hc.eventually hd] with ε hε
    have h := (HasFDerivAt.comp x hε.hasFDerivAt (hi1 ε x)).fderiv
    calc fderiv ℝ (F ε) x v = (fderiv ℝ G (ε, x) ∘L ContinuousLinearMap.inr ℝ ℝ V) v :=
          congrArg (fun L => L v) h
      _ = fderiv ℝ G (ε, x) (0, v) := by simp
  have e2 : ∀ᶠ y in 𝓝 x, f y = fderiv ℝ G (0, y) (1, 0) := by
    have hc : Tendsto (fun y : V => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) := by
      exact (by fun_prop : Continuous fun y : V => ((0 : ℝ), y)).tendsto x
    filter_upwards [hc.eventually hd] with y hy
    have h := (HasFDerivAt.comp (0 : ℝ) hy.hasFDerivAt (hi2 0 y)).hasDerivAt
    refine (hf y).unique (h.congr_deriv ?_)
    simp
  have h3 := ((HasFDerivAt.comp (0 : ℝ) h2 (hi2 0 x)).clm_apply
    (hasFDerivAt_const ((0 : ℝ), v) (0 : ℝ))).hasDerivAt
  have h4 := (HasFDerivAt.comp x h2 (hi1 0 x)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : V)) x)
  refine (h3.congr_of_eventuallyEq e1).congr_deriv ?_
  rw [Filter.EventuallyEq.fderiv_eq e2]
  have h5 := congrArg (fun L => L v) h4.fderiv
  refine Eq.trans ?_ h5.symm
  simpa using hsymm

/-- The function `c + ε g(y)` is smooth in `ε` and `y`. -/
private lemma contDiffAt_affine (c : ℝ) {g : V → ℝ} (hg : ContDiff ℝ 2 g) (q : ℝ × V) :
    ContDiffAt ℝ 2 (fun q : ℝ × V => c + q.1 * g q.2) q :=
  (contDiff_const.add (contDiff_fst.mul (hg.comp contDiff_snd))).contDiffAt

end Swap

/-- The derivative of `c + ε g` with respect to `ε`. -/
private lemma hasDerivAt_affine (c g : ℝ) (ε : ℝ) : HasDerivAt (fun ε : ℝ => c + ε * g) g ε :=
  (((hasDerivAt_id' ε).mul_const g).const_add c).congr_deriv (one_mul g)

/-!

## D. The linearized equations

-/

/-- The amplitudes of the linearized equations for the amplitudes `ρ₁` of the density, `q∥` and `q⊥`
of the pressures, `v` of the velocity and `b` of the magnetic field. -/
noncomputable def doubleAdiabaticAmplitude (𝓕 : FreeSpace) (pPar pPerp ρ B kx kz : ℝ)
    (ω ρ₁ qPar qPerp : ℂ) (v b : Fin 3 → ℂ) : Fin 1 ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 3 ⊕ Fin 1 → ℂ
  | .inl _ => ω * ρ₁ - ρ * (kx * v 0 + kz * v 2)
  | .inr (.inl i) => ![ω * ρ * v 0 - (kx * qPerp + kz * (pPar - pPerp) * (b 0 / B) +
        (kx * B * b 2 - kz * B * b 0) / 𝓕.μ₀),
      ω * ρ * v 1 - (kz * (pPar - pPerp) * (b 1 / B) - kz * B * b 1 / 𝓕.μ₀),
      ω * ρ * v 2 - (kz * qPar + kx * (pPar - pPerp) * (b 0 / B))] i
  | .inr (.inr (.inl n)) => if n = 0 then
      ω * (((ρ * |B|)⁻¹ : ℝ) * (qPerp - pPerp * (ρ₁ / ρ) - pPerp * (b 2 / B))) else
      ω * ((B ^ 2 / ρ ^ 3 : ℝ) * (qPar + 2 * pPar * (b 2 / B) - 3 * pPar * (ρ₁ / ρ)))
  | .inr (.inr (.inr (.inl i))) =>
      ![ω * b 0 + kz * B * v 0, ω * b 1 + kz * B * v 1, ω * b 2 - kx * B * v 0] i
  | .inr (.inr (.inr (.inr _))) => -(kx * b 0 + kz * b 2)

/-- The uniform magnetic field along the third axis. -/
def axialField (B : ℝ) : Fin 3 → ℝ := ![0, 0, B]

section Linearization

variable {c : ℝ} {a : ℂ} {t : Time} {x : Space}

/-- The perturbed field has its uniform value for `ε = 0`. -/
private lemma perturbedField_zero : perturbedField kx kz ω c a 0 t x = c := by
  simp [perturbedField]

/-- The derivative of the perturbed field with respect to `ε`. -/
private lemma hasDerivAt_perturbedField (c : ℝ) (a : ℂ) (t : Time) (x : Space) :
    HasDerivAt (fun ε => perturbedField kx kz ω c a ε t x) (realPlaneWave kx kz ω a t x) 0 :=
  hasDerivAt_affine _ _ _

/-- The perturbed field is smooth in `ε` and the time. -/
private lemma contDiffAt_perturbedField_time (c : ℝ) (a : ℂ) (x : Space) (q : ℝ × Time) :
    ContDiffAt ℝ 2 (fun q : ℝ × Time => perturbedField kx kz ω c a q.1 q.2 x) q :=
  contDiffAt_affine c (contDiff_realPlaneWave_time a x) q

/-- The perturbed field is smooth in `ε` and the position. -/
private lemma contDiffAt_perturbedField_space (c : ℝ) (a : ℂ) (t : Time) (q : ℝ × Space) :
    ContDiffAt ℝ 2 (fun q : ℝ × Space => perturbedField kx kz ω c a q.1 t q.2) q :=
  contDiffAt_affine c (contDiff_realPlaneWave_space a t) q

/-- The first-order change of a time derivative. -/
private lemma hasDerivAt_time {F : ℝ → Time → ℝ} {a : ℂ} {t : Time} {x : Space}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × Time => F q.1 q.2) (0, t))
    (hf : ∀ t, HasDerivAt (fun ε => F ε t) (realPlaneWave kx kz ω a t x) 0) :
    HasDerivAt (fun ε => ∂ₜ (F ε) t) (realPlaneWave kx kz ω (-(I * ω) * a) t x) 0 := by
  rw [← time_deriv_realPlaneWave]
  exact hasDerivAt_fderiv_param hF hf 1

/-- The first-order change of a derivative with respect to a coordinate. -/
private lemma hasDerivAt_space {F : ℝ → Space → ℝ} {a : ℂ} {t : Time} {x : Space}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × Space => F q.1 q.2) (0, x))
    (hf : ∀ x, HasDerivAt (fun ε => F ε x) (realPlaneWave kx kz ω a t x) 0) (j : Fin 3) :
    HasDerivAt (fun ε => ∂[j] (F ε) x)
      (realPlaneWave kx kz ω (I * obliqueWaveVector kx kz j * a) t x) 0 := by
  rw [← space_deriv_realPlaneWave]
  simp only [Space.deriv_eq]
  exact hasDerivAt_fderiv_param hF hf (Space.basis j)

/-- The first-order change of the time derivative of a perturbed field. -/
private lemma hasDerivAt_time_perturbedField (c : ℝ) (a : ℂ) (t : Time) (x : Space) :
    HasDerivAt (fun ε => ∂ₜ (fun t => perturbedField kx kz ω c a ε t x) t)
      (realPlaneWave kx kz ω (-(I * ω) * a) t x) 0 :=
  hasDerivAt_time (contDiffAt_perturbedField_time c a x _)
    fun t => hasDerivAt_perturbedField c a t x

/-- The first-order change of the derivative of a perturbed field with respect to a coordinate. -/
private lemma hasDerivAt_space_perturbedField (c : ℝ) (a : ℂ) (t : Time) (x : Space) (j : Fin 3) :
    HasDerivAt (fun ε => ∂[j] (fun x => perturbedField kx kz ω c a ε t x) x)
      (realPlaneWave kx kz ω (I * obliqueWaveVector kx kz j * a) t x) 0 :=
  hasDerivAt_space (contDiffAt_perturbedField_space c a t _)
    (fun x => hasDerivAt_perturbedField c a t x) j

/-- The derivatives of a function that does not depend on the time and the position vanish. -/
private lemma deriv_const_zero (c : ℝ) (t : Time) (x : Space) (j : Fin 3) :
    ∂ₜ (fun _ : Time => c) t = 0 ∧ ∂[j] (fun _ : Space => c) x = 0 := by
  constructor
  · simp [Time.deriv_eq]
  · simp [Space.deriv_eq]

/-- The square of the strength of the perturbed magnetic field. -/
private lemma norm_perturbedVector_sq (c : Fin 3 → ℝ) (a : Fin 3 → ℂ) (ε : ℝ) (t : Time)
    (x : Space) : ‖perturbedVector kx kz ω c a ε t x‖ ^ 2 =
      perturbedField kx kz ω (c 0) (a 0) ε t x ^ 2 + perturbedField kx kz ω (c 1) (a 1) ε t x ^ 2 +
        perturbedField kx kz ω (c 2) (a 2) ε t x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

variable {𝓕 : FreeSpace} {pPar pPerp ρ B : ℝ} {ρ₁ qPar qPerp : ℂ} {v b : Fin 3 → ℂ}

/-- The first-order change of the square of the field strength. -/
private lemma hasDerivAt_norm_sq (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    HasDerivAt (fun ε => ‖perturbedVector kx kz ω (axialField B) b ε t x‖ ^ 2)
      (2 * B * realPlaneWave kx kz ω (b 2) t x) 0 := by
  simp only [norm_perturbedVector_sq]
  have h (i : Fin 3) := (hasDerivAt_perturbedField (kx := kx) (kz := kz) (ω := ω)
    (axialField B i) (b i) t x).fun_pow 2
  refine (((h 0).fun_add (h 1)).fun_add (h 2)).congr_deriv ?_
  simp [perturbedField_zero, axialField]

/-- The square of the field strength for `ε = 0`. -/
private lemma norm_sq_zero (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    ‖perturbedVector kx kz ω (axialField B) b 0 t x‖ ^ 2 = B ^ 2 := by
  rw [norm_perturbedVector_sq]
  simp [perturbedField_zero, axialField]

/-- The first-order change of the field strength. -/
private lemma hasDerivAt_norm (hB : B ≠ 0) (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    HasDerivAt (fun ε => ‖perturbedVector kx kz ω (axialField B) b ε t x‖)
      (|B| * (realPlaneWave kx kz ω (b 2) t x / B)) 0 := by
  have h1 := (hasDerivAt_norm_sq (kx := kx) (kz := kz) (ω := ω) (B := B) b t x).sqrt
    (by rw [norm_sq_zero]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_deriv ?_
  have h2 : ‖perturbedVector kx kz ω (axialField B) b 0 t x‖ = |B| := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_zero, Real.sqrt_sq_eq_abs]
  rw [h2]
  have h3 : |B| * |B| = B * B := abs_mul_abs_self B
  have h4 : |B| ≠ 0 := abs_ne_zero.mpr hB
  field_simp
  linear_combination (-realPlaneWave kx kz ω (b 2) t x) * h3

variable (𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b) in
/-- The residuals of the model for a uniform plasma at rest with plane waves of the
amplitude `ε`. -/
noncomputable def perturbedResidual (kx kz : ℝ) (ω : ℂ) (ε : ℝ) :
    Time → Space → Fin 1 ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 3 ⊕ Fin 1 → ℝ :=
  doubleAdiabaticResidual 𝓕 (perturbedField kx kz ω ρ ρ₁ ε) (perturbedField kx kz ω pPar qPar ε)
    (perturbedField kx kz ω pPerp qPerp ε) (perturbedVector kx kz ω (fun _ => 0) v ε)
    (perturbedVector kx kz ω (axialField B) b ε)

/-- The continuity equation to first order. -/
private lemma hasDerivAt_residual_mass (t : Time) (x : Space) (n : Fin 1) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inl n))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inl n)) t x) 0 := by
  have h1 (j : Fin 3) := hasDerivAt_space (kx := kx) (kz := kz) (ω := ω) (x := x) (t := t)
    (F := fun ε x => perturbedField kx kz ω ρ ρ₁ ε t x * perturbedField kx kz ω 0 (v j) ε t x)
    (a := ρ * v j) ((contDiffAt_perturbedField_space _ _ t _).mul
      (contDiffAt_perturbedField_space _ _ t _)) (fun x => by
        refine ((hasDerivAt_perturbedField ρ ρ₁ t x).fun_mul
          (hasDerivAt_perturbedField 0 (v j) t x)).congr_deriv ?_
        rw [perturbedField_zero, perturbedField_zero, realPlaneWave_real_mul]
        ring) j
  refine ((hasDerivAt_time_perturbedField ρ ρ₁ t x).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j)).congr_deriv ?_
  simp [Fin.sum_univ_three, obliqueWaveVector, realPlaneWave, doubleAdiabaticAmplitude]
  ring

/-- The vanishing divergence of the magnetic field to first order. -/
private lemma hasDerivAt_residual_divergence (t : Time) (x : Space) (n : Fin 1) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inr (.inr (.inr n)))))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inr (.inr (.inr n))))) t x) 0 := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_space_perturbedField (axialField B j) (b j) t x j).congr_deriv ?_
  simp [Fin.sum_univ_three, obliqueWaveVector, realPlaneWave, doubleAdiabaticAmplitude]
  ring

/-- The component `u_i B_j - u_j B_i` of the electric field to first order, differentiated with
respect to a coordinate. -/
private lemma hasDerivAt_space_cross (t : Time) (x : Space) (i j l : Fin 3) :
    HasDerivAt (fun ε => ∂[l] (fun x =>
        perturbedField kx kz ω 0 (v i) ε t x * perturbedField kx kz ω (axialField B j) (b j) ε t x -
          perturbedField kx kz ω 0 (v j) ε t x *
            perturbedField kx kz ω (axialField B i) (b i) ε t x) x)
      (realPlaneWave kx kz ω (I * obliqueWaveVector kx kz l *
        ((axialField B j : ℝ) * v i - (axialField B i : ℝ) * v j)) t x) 0 := by
  refine hasDerivAt_space (((contDiffAt_perturbedField_space _ _ t _).mul
    (contDiffAt_perturbedField_space _ _ t _)).sub ((contDiffAt_perturbedField_space _ _ t _).mul
      (contDiffAt_perturbedField_space _ _ t _))) (fun x => ?_) l
  refine (((hasDerivAt_perturbedField 0 (v i) t x).fun_mul
    (hasDerivAt_perturbedField (axialField B j) (b j) t x)).fun_sub
      ((hasDerivAt_perturbedField 0 (v j) t x).fun_mul
        (hasDerivAt_perturbedField (axialField B i) (b i) t x))).congr_deriv ?_
  simp only [perturbedField_zero]
  rw [sub_eq_add_neg (((axialField B j : ℝ) : ℂ) * v i), realPlaneWave_add,
    realPlaneWave_real_mul, ← neg_mul, ← Complex.ofReal_neg, realPlaneWave_real_mul]
  ring

/-- The induction equation to first order. -/
private lemma hasDerivAt_residual_induction (t : Time) (x : Space) (i : Fin 3) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inr (.inr (.inl i)))))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inr (.inr (.inl i))))) t x) 0 := by
  have h (i j l : Fin 3) := hasDerivAt_space_cross (kx := kx) (kz := kz) (ω := ω) (B := B)
    (v := v) (b := b) t x i j l
  have h0 (i : Fin 3) := hasDerivAt_time_perturbedField (kx := kx) (kz := kz) (ω := ω)
    (axialField B i) (b i) t x
  have e (ε : ℝ) (i : Fin 3) : (∇ ⨯ fun x => perturbedVector kx kz ω (fun _ => 0) v ε t x ⨯ₑ₃
      perturbedVector kx kz ω (axialField B) b ε t x) x i =
      ∂[i + 1] (fun x => perturbedField kx kz ω 0 (v i) ε t x *
          perturbedField kx kz ω (axialField B (i + 1)) (b (i + 1)) ε t x -
        perturbedField kx kz ω 0 (v (i + 1)) ε t x *
          perturbedField kx kz ω (axialField B i) (b i) ε t x) x -
      ∂[i + 2] (fun x => perturbedField kx kz ω 0 (v (i + 2)) ε t x *
          perturbedField kx kz ω (axialField B i) (b i) ε t x -
        perturbedField kx kz ω 0 (v i) ε t x *
          perturbedField kx kz ω (axialField B (i + 2)) (b (i + 2)) ε t x) x := by
    fin_cases i
    · change ∂[1] (fun x => (_ ⨯ₑ₃ _) 2) x - ∂[2] (fun x => (_ ⨯ₑ₃ _) 1) x = _
      simp only [Space.cross_apply_two, Space.cross_apply_one]
      rfl
    · change ∂[2] (fun x => (_ ⨯ₑ₃ _) 0) x - ∂[0] (fun x => (_ ⨯ₑ₃ _) 2) x = _
      simp only [Space.cross_apply_two, Space.cross_apply_zero]
      rfl
    · change ∂[0] (fun x => (_ ⨯ₑ₃ _) 1) x - ∂[1] (fun x => (_ ⨯ₑ₃ _) 0) x = _
      simp only [Space.cross_apply_one, Space.cross_apply_zero]
      rfl
  have key := (h0 i).fun_sub ((h i (i + 1) (i + 1)).fun_sub (h (i + 2) i (i + 2)))
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  · fin_cases i <;>
      simp [obliqueWaveVector, realPlaneWave, doubleAdiabaticAmplitude, axialField] <;> ring
  · change ∂ₜ (fun t => perturbedVector kx kz ω (axialField B) b ε t x i) t - _ = _
    rw [e]
    rfl

/-- The convective derivative of a quantity with a uniform value. Only the time derivative
contributes to first order, since the plasma is at rest. -/
private lemma hasDerivAt_convective {G : ℝ → Time → Space → ℝ} {a : ℂ} {g : ℝ}
    (v : Fin 3 → ℂ) (h0 : ∀ t x, G 0 t x = g)
    (hT : ∀ t x, ContDiffAt ℝ 2 (fun q : ℝ × Time => G q.1 q.2 x) (0, t))
    (hX : ∀ t x, ContDiffAt ℝ 2 (fun q : ℝ × Space => G q.1 t q.2) (0, x))
    (hG : ∀ t x, HasDerivAt (fun ε => G ε t x) (realPlaneWave kx kz ω a t x) 0) (t : Time)
    (x : Space) :
    convectiveDeriv (perturbedVector kx kz ω (fun _ => 0) v 0) (G 0) t x = 0 ∧
      HasDerivAt (fun ε => convectiveDeriv (perturbedVector kx kz ω (fun _ => 0) v ε) (G ε) t x)
        (realPlaneWave kx kz ω (-(I * ω) * a) t x) 0 := by
  have e : G 0 = fun _ _ => g := by
    funext t x
    exact h0 t x
  have hj (j : Fin 3) : ∂[j] (G 0 t) x = 0 := by
    rw [e]
    exact (deriv_const_zero g t x j).2
  refine ⟨?_, ?_⟩
  · simp only [convectiveDeriv, hj, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e]
    exact (deriv_const_zero g t x 0).1
  · refine ((hasDerivAt_time (hT t x) fun t => hG t x).fun_add (HasDerivAt.fun_sum
      (u := Finset.univ) fun j _ => (hasDerivAt_perturbedField 0 (v j) t x).fun_mul
        (hasDerivAt_space (hX t x) (fun x => hG t x) j))).congr_deriv ?_
    simp only [perturbedField_zero, hj, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- The square of the field strength is smooth in `ε` and the time or the position. -/
private lemma contDiffAt_norm_sq (c : Fin 3 → ℝ) (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    ContDiffAt ℝ 2 (fun q : ℝ × Time => ‖perturbedVector kx kz ω c b q.1 q.2 x‖ ^ 2) (0, t) ∧
      ContDiffAt ℝ 2 (fun q : ℝ × Space => ‖perturbedVector kx kz ω c b q.1 t q.2‖ ^ 2) (0, x) := by
  simp only [norm_perturbedVector_sq]
  exact ⟨(((contDiffAt_perturbedField_time _ _ x _).pow 2).add
    ((contDiffAt_perturbedField_time _ _ x _).pow 2)).add
      ((contDiffAt_perturbedField_time _ _ x _).pow 2),
    (((contDiffAt_perturbedField_space _ _ t _).pow 2).add
      ((contDiffAt_perturbedField_space _ _ t _).pow 2)).add
        ((contDiffAt_perturbedField_space _ _ t _).pow 2)⟩

/-- The field strength for `ε = 0`. -/
private lemma norm_zero' (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    ‖perturbedVector kx kz ω (axialField B) b 0 t x‖ = |B| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_zero, Real.sqrt_sq_eq_abs]

/-- The field strength is smooth in `ε` and the time or the position. -/
private lemma contDiffAt_norm (hB : B ≠ 0) (b : Fin 3 → ℂ) (t : Time) (x : Space) :
    ContDiffAt ℝ 2 (fun q : ℝ × Time => ‖perturbedVector kx kz ω (axialField B) b q.1 q.2 x‖)
        (0, t) ∧
      ContDiffAt ℝ 2 (fun q : ℝ × Space => ‖perturbedVector kx kz ω (axialField B) b q.1 t q.2‖)
        (0, x) := by
  obtain ⟨h1, h2⟩ := contDiffAt_norm_sq (kx := kx) (kz := kz) (ω := ω) (axialField B) b t x
  have h3 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  constructor
  · simpa only [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt (by rw [norm_sq_zero]; exact h3)
  · simpa only [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt (by rw [norm_sq_zero]; exact h3)

/-- The equation for the adiabatic invariant `p_⊥ / (ρ |B|)` to first order. -/
private lemma hasDerivAt_residual_invariant_perp (hρ : ρ ≠ 0) (hB : B ≠ 0) (t : Time) (x : Space) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inr (.inl 0))))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inr (.inl 0)))) t x) 0 := by
  have hB' : |B| ≠ 0 := abs_ne_zero.mpr hB
  have hN (t : Time) (x : Space) := hasDerivAt_norm (kx := kx) (kz := kz) (ω := ω) hB b t x
  have hNS (t : Time) (x : Space) := contDiffAt_norm (kx := kx) (kz := kz) (ω := ω) hB b t x
  have hne (t : Time) (x : Space) : perturbedField kx kz ω ρ ρ₁ 0 t x ≠ 0 := by
    rwa [perturbedField_zero]
  have hne' (t : Time) (x : Space) : ‖perturbedVector kx kz ω (axialField B) b 0 t x‖ ≠ 0 := by
    rwa [norm_zero']
  have h := (hasDerivAt_convective (kx := kx) (kz := kz) (ω := ω)
    (a := ((ρ * |B|)⁻¹ : ℝ) * (qPerp - pPerp * (ρ₁ / ρ) - pPerp * (b 2 / B)))
    (G := fun ε t x => perturbedField kx kz ω pPerp qPerp ε t x /
      (perturbedField kx kz ω ρ ρ₁ ε t x * ‖perturbedVector kx kz ω (axialField B) b ε t x‖)) v
    (fun t x => by rw [perturbedField_zero, perturbedField_zero, norm_zero'])
    (fun t x => (contDiffAt_perturbedField_time _ _ x _).div
      ((contDiffAt_perturbedField_time _ _ x _).mul (hNS t x).1)
        (mul_ne_zero (hne t x) (hne' t x)))
    (fun t x => (contDiffAt_perturbedField_space _ _ t _).div
      ((contDiffAt_perturbedField_space _ _ t _).mul (hNS t x).2)
        (mul_ne_zero (hne t x) (hne' t x)))
    (fun t x => ?_) t x).2
  · refine h.congr_deriv ?_
    congr 1
    simp only [doubleAdiabaticAmplitude, ite_true]
    ring
  · refine ((hasDerivAt_perturbedField pPerp qPerp t x).fun_div
      ((hasDerivAt_perturbedField ρ ρ₁ t x).fun_mul (hN t x))
        (mul_ne_zero (hne t x) (hne' t x))).congr_deriv ?_
    rw [perturbedField_zero, perturbedField_zero, norm_zero', realPlaneWave_real_mul]
    simp [realPlaneWave, sub_mul, mul_assoc, div_mul_eq_mul_div]
    field_simp
    ring
/-- The equation for the adiabatic invariant `p_∥ |B|² / ρ³` to first order. -/
private lemma hasDerivAt_residual_invariant_par (hρ : ρ ≠ 0) (hB : B ≠ 0) (t : Time) (x : Space) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inr (.inl 1))))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inr (.inl 1)))) t x) 0 := by
  have hne (t : Time) (x : Space) : perturbedField kx kz ω ρ ρ₁ 0 t x ≠ 0 := by
    rwa [perturbedField_zero]
  have h := (hasDerivAt_convective (kx := kx) (kz := kz) (ω := ω)
    (a := (B ^ 2 / ρ ^ 3 : ℝ) * (qPar + 2 * pPar * (b 2 / B) - 3 * pPar * (ρ₁ / ρ)))
    (G := fun ε t x => perturbedField kx kz ω pPar qPar ε t x *
      ‖perturbedVector kx kz ω (axialField B) b ε t x‖ ^ 2 /
        perturbedField kx kz ω ρ ρ₁ ε t x ^ 3) v
    (fun t x => by rw [perturbedField_zero, perturbedField_zero, norm_sq_zero])
    (fun t x => ((contDiffAt_perturbedField_time _ _ x _).mul
      (contDiffAt_norm_sq _ b t x).1).div ((contDiffAt_perturbedField_time _ _ x _).pow 3)
        (pow_ne_zero 3 (hne t x)))
    (fun t x => ((contDiffAt_perturbedField_space _ _ t _).mul
      (contDiffAt_norm_sq _ b t x).2).div ((contDiffAt_perturbedField_space _ _ t _).pow 3)
        (pow_ne_zero 3 (hne t x)))
    (fun t x => ?_) t x).2
  · simp only [perturbedResidual, doubleAdiabaticResidual, doubleAdiabaticAmplitude,
      ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
    refine h.congr_deriv ?_
    congr 1
    ring
  · refine (((hasDerivAt_perturbedField pPar qPar t x).fun_mul
      (hasDerivAt_norm_sq b t x)).fun_div ((hasDerivAt_perturbedField ρ ρ₁ t x).fun_pow 3)
        (pow_ne_zero 3 (hne t x))).congr_deriv ?_
    rw [perturbedField_zero, perturbedField_zero, norm_sq_zero, realPlaneWave_real_mul]
    simp [realPlaneWave, add_mul, sub_mul, mul_assoc, div_mul_eq_mul_div]
    field_simp

/-- The two adiabatic invariants to first order. -/
private lemma hasDerivAt_residual_invariant (hρ : ρ ≠ 0) (hB : B ≠ 0) (t : Time) (x : Space)
    (n : Fin 2) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inr (.inl n))))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inr (.inl n)))) t x) 0 := by
  revert n
  exact Fin.forall_fin_two.mpr ⟨hasDerivAt_residual_invariant_perp hρ hB t x,
    hasDerivAt_residual_invariant_par hρ hB t x⟩

/-- The amplitude of the pressure tensor. -/
private noncomputable def pressureAmplitude (pPar pPerp B : ℝ) (qPar qPerp : ℂ) (b : Fin 3 → ℂ) :
    Fin 3 → Fin 3 → ℂ :=
  ![![qPerp, 0, ((pPar - pPerp) / B : ℝ) * b 0], ![0, qPerp, ((pPar - pPerp) / B : ℝ) * b 1],
    ![((pPar - pPerp) / B : ℝ) * b 0, ((pPar - pPerp) / B : ℝ) * b 1, qPar]]

/-- The pressure tensor to first order. -/
private lemma hasDerivAt_space_pressure (hB : B ≠ 0) (t : Time) (x : Space) (i j l : Fin 3) :
    HasDerivAt (fun ε => ∂[l] (fun x => anisotropicPressure (perturbedField kx kz ω pPar qPar ε t x)
        (perturbedField kx kz ω pPerp qPerp ε t x)
          (perturbedVector kx kz ω (axialField B) b ε t x) i j) x)
      (realPlaneWave kx kz ω (I * obliqueWaveVector kx kz l *
        pressureAmplitude pPar pPerp B qPar qPerp b i j) t x) 0 := by
  have hne (t : Time) (x : Space) :
      ‖perturbedVector kx kz ω (axialField B) b 0 t x‖ ^ 2 ≠ 0 := by
    rw [norm_sq_zero]
    exact pow_ne_zero 2 hB
  have hS (c : ℝ) (a : ℂ) (x : Space) := contDiffAt_perturbedField_space (kx := kx) (kz := kz)
    (ω := ω) c a t (0, x)
  refine hasDerivAt_space (ContDiffAt.add ?_ (((hS _ _ x).sub (hS _ _ x)).mul
    (((hS (axialField B i) (b i) x).mul (hS (axialField B j) (b j) x)).div
      (contDiffAt_norm_sq _ b t x).2 (hne t x)))) (fun x => ?_) l
  · split_ifs
    · exact hS _ _ x
    · exact contDiffAt_const
  · have h1 : HasDerivAt (fun ε => if i = j then perturbedField kx kz ω pPerp qPerp ε t x else 0)
        (if i = j then realPlaneWave kx kz ω qPerp t x else 0) 0 := by
      split_ifs
      · exact hasDerivAt_perturbedField _ _ t x
      · exact hasDerivAt_const _ _
    refine (h1.fun_add (((hasDerivAt_perturbedField pPar qPar t x).fun_sub
      (hasDerivAt_perturbedField pPerp qPerp t x)).fun_mul
        (((hasDerivAt_perturbedField (axialField B i) (b i) t x).fun_mul
          (hasDerivAt_perturbedField (axialField B j) (b j) t x)).fun_div
            (hasDerivAt_norm_sq b t x) (hne t x)))).congr_deriv ?_
    simp only [perturbedField_zero, norm_sq_zero]
    fin_cases i <;> fin_cases j <;>
      simp [axialField, pressureAmplitude, realPlaneWave_zero, -Complex.ofReal_sub,
        -Complex.ofReal_div, realPlaneWave_real_mul] <;> field_simp
    ring

/-- The components of the vector `(∇ ⨯ F) ⨯ F`, which is proportional to the magnetic force. -/
private lemma curl_cross_self_apply (F : Space → EuclideanSpace ℝ (Fin 3)) (x : Space)
    (i : Fin 3) :
    ((∇ ⨯ F) x ⨯ₑ₃ F x) i =
      (∂[i + 2] (fun x => F x i) x - ∂[i] (fun x => F x (i + 2)) x) * F x (i + 2) -
        (∂[i] (fun x => F x (i + 1)) x - ∂[i + 1] (fun x => F x i) x) * F x (i + 1) := by
  fin_cases i
  · change (_ ⨯ₑ₃ _) 0 = _
    rw [Space.cross_apply_zero]
    rfl
  · change (_ ⨯ₑ₃ _) 1 = _
    rw [Space.cross_apply_one]
    rfl
  · change (_ ⨯ₑ₃ _) 2 = _
    rw [Space.cross_apply_two]
    rfl

/-- The equation of motion to first order. -/
private lemma hasDerivAt_residual_momentum (hB : B ≠ 0) (t : Time) (x : Space) (i : Fin 3) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x
        (.inr (.inl i)))
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b (.inr (.inl i))) t x) 0 := by
  -- The inertial force.
  obtain ⟨c0, c1⟩ := hasDerivAt_convective (kx := kx) (kz := kz) (ω := ω) (a := v i)
    (G := perturbedField kx kz ω 0 (v i)) v (fun t x => perturbedField_zero)
    (fun t x => contDiffAt_perturbedField_time _ _ x _)
    (fun t x => contDiffAt_perturbedField_space _ _ t _)
    (fun t x => hasDerivAt_perturbedField _ _ t x) t x
  have h1 := (hasDerivAt_perturbedField (kx := kx) (kz := kz) (ω := ω) ρ ρ₁ t x).fun_mul c1
  -- The magnetic force.
  set D : ℝ → Fin 3 → Fin 3 → ℝ := fun ε j l =>
    ∂[j] (fun x => perturbedField kx kz ω (axialField B l) (b l) ε t x) x with hD
  have d0 (j l : Fin 3) : D 0 j l = 0 := by
    have e : (fun x => perturbedField kx kz ω (axialField B l) (b l) 0 t x) =
        fun _ => axialField B l := funext fun x => perturbedField_zero
    simp only [hD, e]
    exact (deriv_const_zero _ t x j).2
  have d1 (j l : Fin 3) : HasDerivAt (fun ε => D ε j l) _ 0 :=
    hasDerivAt_space_perturbedField (kx := kx) (kz := kz) (ω := ω) (axialField B l) (b l) t x j
  have b1 (l : Fin 3) := hasDerivAt_perturbedField (kx := kx) (kz := kz) (ω := ω)
    (axialField B l) (b l) t x
  have h3 := (((d1 (i + 2) i).fun_sub (d1 i (i + 2))).fun_mul (b1 (i + 2))).fun_sub
    (((d1 i (i + 1)).fun_sub (d1 (i + 1) i)).fun_mul (b1 (i + 1)))
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_space_pressure (kx := kx) (kz := kz) (ω := ω) (pPar := pPar) (pPerp := pPerp)
      (qPar := qPar) (qPerp := qPerp) (b := b) hB t x i j j
  refine (((h1.fun_add h2).fun_sub (h3.const_mul 𝓕.μ₀⁻¹)).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun ε => ?_)
  · have hμ := 𝓕.μ₀_ne_zero
    simp only [c0, d0, perturbedField_zero, Fin.sum_univ_three, mul_zero, zero_add, sub_zero,
      zero_mul, add_zero]
    fin_cases i <;>
      simp [obliqueWaveVector, realPlaneWave, doubleAdiabaticAmplitude, axialField,
        pressureAmplitude] <;> field_simp <;> ring
  · change _ + _ - 𝓕.μ₀⁻¹ * _ = _
    rw [curl_cross_self_apply]
    rfl

/-- The derivative of every equation of the model with respect to the amplitude `ε` of the plane
waves, at `ε = 0`, is the plane wave with the amplitude of the linearized equation. -/
lemma hasDerivAt_doubleAdiabaticResidual (hρ : ρ ≠ 0) (hB : B ≠ 0) (t : Time) (x : Space)
    (n : Fin 1 ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 3 ⊕ Fin 1) :
    HasDerivAt (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x n)
      (realPlaneWave kx kz ω (-I * doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp
        v b n) t x) 0 := by
  rcases n with n | n | n | n | n
  · exact hasDerivAt_residual_mass t x n
  · exact hasDerivAt_residual_momentum hB t x n
  · exact hasDerivAt_residual_invariant hρ hB t x n
  · exact hasDerivAt_residual_induction t x n
  · exact hasDerivAt_residual_divergence t x n

/-- The uniform plasma at rest is a solution of the model. -/
lemma isDoubleAdiabaticFlow_uniform (𝓕 : FreeSpace) {ρ B : ℝ} (hρ : 0 < ρ) (hB : B ≠ 0)
    (pPar pPerp : ℝ) :
    IsDoubleAdiabaticFlow 𝓕 (fun _ _ => ρ) (fun _ _ => pPar) (fun _ _ => pPerp) (fun _ _ => 0)
      (fun _ _ => WithLp.toLp 2 (axialField B)) := by
  refine ⟨?_, fun _ _ => hρ, fun _ _ h => hB ?_, differentiable_const _, differentiable_const _,
    differentiable_const _, differentiable_const _, differentiable_const _⟩
  swap
  · simpa [axialField] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  rintro t x (n | n | n | n | n)
  · simp [doubleAdiabaticResidual, Time.deriv_eq, Space.deriv_eq]
  · have h : (∇ ⨯ fun _ : Space => WithLp.toLp 2 (axialField B)) x = 0 := by
      rw [Space.curl_const]
      rfl
    simp [doubleAdiabaticResidual, Time.deriv_eq, Space.deriv_eq, h]
  · by_cases hn : n = 0 <;>
      simp [doubleAdiabaticResidual, convectiveDeriv, Time.deriv_eq, Space.deriv_eq, hn]
  · have h : (∇ ⨯ fun _ : Space => (0 : EuclideanSpace ℝ (Fin 3)) ⨯ₑ₃
        WithLp.toLp 2 (axialField B)) x = 0 := by
      rw [Space.curl_const]
      rfl
    simp only [doubleAdiabaticResidual, h]
    simp [Time.deriv_eq]
  · simp [doubleAdiabaticResidual, Space.deriv_eq]

/-- The amplitude of the linearized equation for the perpendicular pressure vanishes if and only if
this holds without the factor `1 / (ρ |B|)`. -/
private lemma amplitude_perp_eq_zero_iff (hρ : ρ ≠ 0) (hB : B ≠ 0) :
    doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b (.inr (.inr (.inl 0))) =
        0 ↔
      ω * (qPerp - pPerp * (ρ₁ / ρ) - pPerp * (b 2 / B)) = 0 := by
  have k1 : (((ρ * |B|)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_ne_zero hρ (abs_ne_zero.mpr hB)))
  simp only [doubleAdiabaticAmplitude, ite_true]
  rw [mul_left_comm, mul_eq_zero, or_iff_right k1]

/-- The amplitude of the linearized equation for the parallel pressure vanishes if and only if this
holds without the factor `B² / ρ³`. -/
private lemma amplitude_par_eq_zero_iff (hρ : ρ ≠ 0) (hB : B ≠ 0) :
    doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b (.inr (.inr (.inl 1))) =
        0 ↔
      ω * (qPar + 2 * pPar * (b 2 / B) - 3 * pPar * (ρ₁ / ρ)) = 0 := by
  have k2 : ((B ^ 2 / ρ ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hB) (pow_ne_zero 3 hρ))
  simp only [doubleAdiabaticAmplitude, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
  rw [mul_left_comm, mul_eq_zero, or_iff_right k2]

/-- The amplitudes of the linearized equations vanish if and only if the amplitudes of the fields
satisfy the equations of a wave. -/
lemma doubleAdiabaticAmplitude_eq_zero_iff (hρ : ρ ≠ 0) (hB : B ≠ 0) :
    (∀ n, doubleAdiabaticAmplitude 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b n = 0) ↔
      IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  -- The equations for the density and the field strength in units of the uniform values.
  have m1 (h : ω * ρ₁ = ρ * (kx * v 0 + kz * v 2)) : ω * (ρ₁ / ρ) = kx * v 0 + kz * v 2 := by
    rw [← mul_div_assoc, h, mul_div_cancel_left₀ _ hρ']
  have m2 (h : ω * b 2 = kx * B * v 0) : ω * (b 2 / B) = kx * v 0 := by
    rw [← mul_div_assoc, h]
    field_simp
  constructor
  · intro h
    have a0 := sub_eq_zero.mp (h (.inl 0))
    have a1 := sub_eq_zero.mp (h (.inr (.inl 0)))
    have a2 := sub_eq_zero.mp (h (.inr (.inl 1)))
    have a3 := sub_eq_zero.mp (h (.inr (.inl 2)))
    have a4 := (amplitude_perp_eq_zero_iff hρ hB).mp (h (.inr (.inr (.inl 0))))
    have a5 := (amplitude_par_eq_zero_iff hρ hB).mp (h (.inr (.inr (.inl 1))))
    have a6 : ω * b 0 + kz * B * v 0 = 0 := h (.inr (.inr (.inr (.inl 0))))
    have a7 : ω * b 1 + kz * B * v 1 = 0 := h (.inr (.inr (.inr (.inl 1))))
    have a8 : ω * b 2 - kx * B * v 0 = 0 := h (.inr (.inr (.inr (.inl 2))))
    have a9 : -(kx * b 0 + kz * b 2) = 0 := h (.inr (.inr (.inr (.inr 0))))
    have a8' := sub_eq_zero.mp a8
    exact ⟨a0, a1, a2, a3, by linear_combination a4 + pPerp * m1 a0 + pPerp * m2 a8',
      by linear_combination a5 + 3 * pPar * m1 a0 - 2 * pPar * m2 a8',
      eq_neg_of_add_eq_zero_left a6, eq_neg_of_add_eq_zero_left a7, a8', neg_eq_zero.mp a9⟩
  · intro h
    have n1 := m1 h.mass
    have n2 := m2 h.induction_two
    rintro (n | n | n | n | n)
    · exact sub_eq_zero.mpr h.mass
    · fin_cases n
      · exact sub_eq_zero.mpr h.momentum_zero
      · exact sub_eq_zero.mpr h.momentum_one
      · exact sub_eq_zero.mpr h.momentum_two
    · revert n
      refine Fin.forall_fin_two.mpr ⟨(amplitude_perp_eq_zero_iff hρ hB).mpr ?_,
        (amplitude_par_eq_zero_iff hρ hB).mpr ?_⟩
      · linear_combination h.pressure_perp - pPerp * n1 - pPerp * n2
      · linear_combination h.pressure_par - 3 * pPar * n1 + 2 * pPar * n2
    · fin_cases n
      · exact add_eq_zero_iff_eq_neg.mpr h.induction_zero
      · exact add_eq_zero_iff_eq_neg.mpr h.induction_one
      · exact sub_eq_zero.mpr h.induction_two
    · exact neg_eq_zero.mpr h.divergence

/-- Let a uniform plasma at rest be perturbed by plane waves of the amplitude `ε` with a wavevector
`(kx, 0, kz)` that is not zero. All equations of the double-adiabatic model are satisfied to first
order in `ε`, at all times and points, if and only if the amplitudes satisfy the equations of
`Plasma.IsDoubleAdiabaticMode`. -/
lemma isDoubleAdiabaticMode_iff_linearization (hρ : ρ ≠ 0) (hB : B ≠ 0)
    (hk : kx ≠ 0 ∨ kz ≠ 0) :
    (∀ t x n, HasDerivAt
        (fun ε => perturbedResidual 𝓕 pPar pPerp ρ B ρ₁ qPar qPerp v b kx kz ω ε t x n) 0 0) ↔
      IsDoubleAdiabaticMode 𝓕 pPar pPerp ρ B kx kz ω ρ₁ qPar qPerp v b := by
  rw [← doubleAdiabaticAmplitude_eq_zero_iff hρ hB]
  constructor
  · intro h n
    have h1 := (realPlaneWave_eq_zero_iff hk _).mp fun t x =>
      (hasDerivAt_doubleAdiabaticResidual hρ hB t x n).unique (h t x n)
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro h t x n
    have h1 := hasDerivAt_doubleAdiabaticResidual (𝓕 := 𝓕) (pPar := pPar) (pPerp := pPerp)
      (ρ₁ := ρ₁) (qPar := qPar) (qPerp := qPerp) (v := v) (b := b) (kx := kx) (kz := kz) (ω := ω)
      hρ hB t x n
    rwa [h n, mul_zero, realPlaneWave_zero] at h1

end Linearization

end Plasma
