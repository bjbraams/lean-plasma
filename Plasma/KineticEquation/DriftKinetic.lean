/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Mathematics.Calculus.Divergence
public import Plasma.ParticleMotion.GuidingCenterLiouville
import ForMathlib.MixedPartials
import ForMathlib.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The drift-kinetic equation

The kinetic equation for guiding centers, averaged over the gyrophase.

## i. Overview

The distribution of the particles of one species depends on the time, the position `x` of the
guiding center, the parallel velocity `u`, the magnetic moment `μ` and the gyrophase `θ`. The volume
element is proportional to `B*∥ dx du dμ dθ`. Let `F` be the distribution function. The number of
particles obeys a conservation law with the rates of change of the five coordinates. The rates of
change of `x` and `u` are those of the reduced guiding-center equations plus remainders, and the
rate of change of `μ` is a remainder.

The average of the conservation law over the gyrophase contains no derivative with respect to `θ`,
because `F` is periodic. It is the equation
`∂(B*∥ f)/∂t + ∇ ⬝ (B*∥ f V) + ∂(B*∥ f a)/∂u = ⟨Q⟩ - R`
for the averaged distribution `f = ⟨F⟩`, with the velocity `V` and the parallel acceleration `a` of
the reduced equations and the averaged source `⟨Q⟩`. The term `R` is the divergence of the averages
of `F` times the remainders. If the remainders are at most `ε`, these fluxes are at most `ε ⟨|F|⟩`.
The guiding-center ordering takes `ε` small, and the drift-kinetic equation omits `R`.

Liouville's theorem for guiding centers gives the equivalent form
`B*∥ (∂f/∂t + V ⬝ ∇f + a ∂f/∂u) = ⟨Q⟩`.

Collisions are represented by the friction and diffusion
`∇ᵥ ⬝ (ν v f + κ ∇ᵥ f)` in velocity space at a fixed position. For a distribution that does not
depend on the gyrophase this operator is transformed to the variables `u` and `μ`, where it is
`∂(ν u f + κ ∂f/∂u)/∂u + ∂(2 μ (ν f + κ (m / B) ∂f/∂μ))/∂μ`.

The size of the remainders is a hypothesis here. The difference between the position of a particle
and its guiding center is neglected in the collision operator. No estimate is given for the
difference between solutions of the averaged and the truncated equations.

## ii. Key results

- `Plasma.gyrophaseAverage` : The average over the gyrophase.
- `Plasma.Species.driftKineticOperator` : The left side of the drift-kinetic equation.
- `Plasma.Species.driftKineticOperator_gyrophaseAverage` : The averaged conservation law with the
  terms that the truncation omits.
- `Plasma.norm_gyrophaseAverage_smul_le` : The size of the omitted fluxes.
- `Plasma.Species.driftKineticOperator_eq_advective` : The advective form.
- `Plasma.Species.IsDriftKineticSolution` : The drift-kinetic equation with sources and collisions.
- `Plasma.Species.divergence_fokkerPlanck` : The collision operator in the variables `u` and
  `μ`.

## iii. Table of contents

- A. The average over the gyrophase
- B. The drift-kinetic operator
- C. The average of the conservation law
- D. The advective form
- E. The collision operator
- F. The drift-kinetic equation

## iv. References

* A. J. Brizard and T. S. Hahm, Foundations of nonlinear gyrokinetic theory.
  [ref: brizard_hahm_2007]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory Set

/-!

## A. The average over the gyrophase

-/

/-- The average `(1 / 2π) ∫ f(θ) dθ` over the gyrophase. -/
noncomputable def gyrophaseAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : E := (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f θ

/-- The average of a constant. -/
lemma gyrophaseAverage_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) : gyrophaseAverage (fun _ => c) = c := by
  have h := Real.pi_pos.ne'
  rw [gyrophaseAverage, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- The average of a sum. -/
lemma gyrophaseAverage_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) :
    gyrophaseAverage (fun θ => f θ + g θ) = gyrophaseAverage f + gyrophaseAverage g := by
  rw [gyrophaseAverage, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), smul_add]
  rfl

/-- A factor that does not depend on the gyrophase can be taken out of the average. -/
lemma gyrophaseAverage_const_mul (c : ℝ) (f : ℝ → ℝ) :
    gyrophaseAverage (fun θ => c * f θ) = c * gyrophaseAverage f := by
  rw [gyrophaseAverage, gyrophaseAverage, intervalIntegral.integral_const_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- A constant vector can be taken out of the average. -/
lemma gyrophaseAverage_smul_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → ℝ) (c : E) :
    gyrophaseAverage (fun θ => f θ • c) = gyrophaseAverage f • c := by
  rw [gyrophaseAverage, gyrophaseAverage, intervalIntegral.integral_smul_const, smul_eq_mul,
    smul_smul]

/-- The average of the flux `f (S + D r)`, where `S` and `D` do not depend on the gyrophase. -/
lemma gyrophaseAverage_smul_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ} {r : ℝ → E} (hf : Continuous f) (hr : Continuous r) (S : E)
    (D : ℝ) : gyrophaseAverage (fun θ => f θ • (S + D • r θ)) =
      gyrophaseAverage f • S + D • gyrophaseAverage fun θ => f θ • r θ := by
  have h : (fun θ => f θ • (S + D • r θ)) = fun θ => f θ • S + D • (f θ • r θ) := by
    funext θ
    rw [smul_add, smul_comm (f θ)]
  rw [h, gyrophaseAverage_add (hf.fun_smul continuous_const) ((hf.fun_smul hr).fun_const_smul D),
    gyrophaseAverage_smul_const]
  congr 1
  rw [gyrophaseAverage, intervalIntegral.integral_smul, smul_comm]
  rfl

/-- The average of a derivative of a periodic function vanishes. -/
lemma gyrophaseAverage_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) : gyrophaseAverage (deriv f) = 0 := by
  rw [gyrophaseAverage, intervalIntegral.integral_deriv_eq_sub
    (fun θ _ => hf.differentiable one_ne_zero θ)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]
  have h := hp 0
  rw [zero_add] at h
  rw [h, sub_self, smul_zero]

/-- The average of the product of `F` and a remainder of size at most `ε` is at most `ε` times the
average of `|F|`. -/
lemma norm_gyrophaseAverage_smul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {r : ℝ → E} {ε : ℝ} (hF : Continuous F) (hr : ∀ θ, ‖r θ‖ ≤ ε) :
    ‖gyrophaseAverage fun θ => F θ • r θ‖ ≤ ε * gyrophaseAverage fun θ => |F θ| := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← gyrophaseAverage_const_mul, gyrophaseAverage, gyrophaseAverage, norm_smul,
    Real.norm_of_nonneg (by positivity), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.norm_integral_le_of_norm_le hpi (.of_forall fun θ _ => ?_)
    ((continuous_const.mul hF.abs).intervalIntegrable _ _)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hr θ) (abs_nonneg _)

/-- The average over the gyrophase commutes with derivatives in the other variables. -/
private lemma fderiv_gyrophaseAverage {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {f : M → ℝ → ℝ} (hf : ContDiff ℝ 1 ↿f) (p w : M) :
    fderiv ℝ (fun p => gyrophaseAverage (f p)) p w =
      gyrophaseAverage fun θ => fderiv ℝ (fun p => f p θ) p w := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h := hasFDerivAt_setIntegral_of_contDiff (μ := volume) hf
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) p
  have hs (θ : ℝ) : fderiv ℝ (fun p => f p θ) p =
      (fderiv ℝ ↿f (p, θ)).comp (ContinuousLinearMap.inl ℝ M ℝ) :=
    (HasFDerivAt.comp (f := fun p => (p, θ)) p
      (hf.differentiable one_ne_zero (p, θ)).hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const θ p))).fderiv
  have hfun : (fun p => gyrophaseAverage (f p)) = fun p =>
      (2 * Real.pi)⁻¹ • ∫ θ in Icc 0 (2 * Real.pi), ↿f (p, θ) := by
    funext p
    rw [gyrophaseAverage, intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc]
    rfl
  rw [hfun, (h.fun_const_smul (2 * Real.pi)⁻¹).fderiv, _root_.smul_apply,
    ContinuousLinearMap.integral_apply, gyrophaseAverage, intervalIntegral.integral_of_le hpi,
    ← integral_Icc_eq_integral_Ioc]
  · simp only [hs]
  · refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_comp continuous_const

/-- The average of a continuously differentiable function over the gyrophase is a continuously
differentiable function of the other variables. -/
private lemma contDiff_gyrophaseAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Time → Space → ℝ → ℝ → ℝ → E} (hG : ContDiff ℝ 1 ↿G) :
    ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
      gyrophaseAverage (G p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (ContDiff.parametric_intervalIntegral (n := 1)
    (f := fun q : (Time × Space × ℝ × ℝ) × ℝ => G q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hG.comp (by fun_prop : ContDiff ℝ 1 fun q : (Time × Space × ℝ × ℝ) × ℝ =>
      (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)))).const_smul _

/-- The derivative in the other variables is a continuous function of the gyrophase. -/
private lemma continuous_fderiv_gyrophase {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : M → ℝ → ℝ} (hf : ContDiff ℝ 1 ↿f) (p w : M) :
    Continuous fun θ => fderiv ℝ (fun p => f p θ) p w := by
  have hs (θ : ℝ) : fderiv ℝ (fun p => f p θ) p =
      (fderiv ℝ ↿f (p, θ)).comp (ContinuousLinearMap.inl ℝ M ℝ) :=
    (HasFDerivAt.comp (f := fun p => (p, θ)) p
      (hf.differentiable one_ne_zero (p, θ)).hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const θ p))).fderiv
  simp only [hs]
  exact (((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_comp
    continuous_const).clm_apply continuous_const

/-- The average commutes with the divergence in space. -/
private lemma div_gyrophaseAverage {f : Space → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 1 ↿f) (x : Space) :
    (∇ ⬝ fun x => gyrophaseAverage (f x)) x =
      gyrophaseAverage fun θ => (∇ ⬝ fun x => f x θ) x := by
  have hfi (i : Fin 3) : ContDiff ℝ 1 ↿(fun (x : Space) (θ : ℝ) => f x θ i) :=
    contDiff_euclidean.mp hf i
  have hc (x : Space) : Continuous (f x) :=
    hf.continuous.comp (by fun_prop : Continuous fun θ : ℝ => (x, θ))
  have hcomp (i : Fin 3) : (fun x => gyrophaseAverage (f x) i) = fun x =>
      gyrophaseAverage fun θ => f x θ i := by
    funext x
    rw [gyrophaseAverage, gyrophaseAverage, PiLp.smul_apply]
    congr 1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      ((hc x).intervalIntegrable _ _)).symm
  have hci (i : Fin 3) : Continuous fun θ => ∂[i] (fun x => f x θ i) x :=
    continuous_fderiv_gyrophase (hfi i) x _
  simp only [Space.div, Fin.sum_univ_three]
  rw [gyrophaseAverage_add ((hci 0).fun_add (hci 1)) (hci 2), gyrophaseAverage_add (hci 0) (hci 1),
    hcomp, hcomp, hcomp]
  simp only [Space.deriv_eq]
  rw [fderiv_gyrophaseAverage (hfi 0), fderiv_gyrophaseAverage (hfi 1),
    fderiv_gyrophaseAverage (hfi 2)]

/-- The divergence of a continuously differentiable field is a continuous function of the
gyrophase. -/
private lemma continuous_div_gyrophase {f : Space → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 1 ↿f) (x : Space) : Continuous fun θ => (∇ ⬝ fun x => f x θ) x := by
  simp only [Space.div]
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_fderiv_gyrophase (f := fun x θ => f x θ i) (contDiff_euclidean.mp hf i) x _

/-- The average of a conservation law over the gyrophase. The flux `Gθ` in the direction of the
gyrophase is periodic and does not contribute. -/
private lemma gyrophaseAverage_conservation {G₀ GU GM Gθ Q : Time → Space → ℝ → ℝ → ℝ → ℝ}
    {GX : Time → Space → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h₀ : ContDiff ℝ 1 ↿G₀)
    (hX : ContDiff ℝ 1 ↿GX) (hU : ContDiff ℝ 1 ↿GU) (hM : ContDiff ℝ 1 ↿GM)
    (hθ : ContDiff ℝ 1 ↿Gθ) {t : Time} {x : Space} {u μ : ℝ}
    (hper : Function.Periodic (Gθ t x u μ) (2 * Real.pi))
    (h : ∀ θ, ∂ₜ (fun t => G₀ t x u μ θ) t + (∇ ⬝ fun x => GX t x u μ θ) x +
      _root_.deriv (fun u => GU t x u μ θ) u + _root_.deriv (fun μ => GM t x u μ θ) μ +
        _root_.deriv (Gθ t x u μ) θ = Q t x u μ θ) :
    ∂ₜ (fun t => gyrophaseAverage (G₀ t x u μ)) t +
        (∇ ⬝ fun x => gyrophaseAverage (GX t x u μ)) x +
        _root_.deriv (fun u => gyrophaseAverage (GU t x u μ)) u +
        _root_.deriv (fun μ => gyrophaseAverage (GM t x u μ)) μ =
      gyrophaseAverage (Q t x u μ) := by
  have h1 : ContDiff ℝ 1 ↿(fun (t : Time) (θ : ℝ) => G₀ t x u μ θ) :=
    h₀.comp (by fun_prop : ContDiff ℝ 1 fun p : Time × ℝ => (p.1, x, u, μ, p.2))
  have h2 : ContDiff ℝ 1 ↿(fun (x : Space) (θ : ℝ) => GX t x u μ θ) :=
    hX.comp (by fun_prop : ContDiff ℝ 1 fun p : Space × ℝ => (t, p.1, u, μ, p.2))
  have h3 : ContDiff ℝ 1 ↿(fun (u : ℝ) (θ : ℝ) => GU t x u μ θ) :=
    hU.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (t, x, p.1, μ, p.2))
  have h4 : ContDiff ℝ 1 ↿(fun (μ : ℝ) (θ : ℝ) => GM t x u μ θ) :=
    hM.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (t, x, u, p.1, p.2))
  have h5 : ContDiff ℝ 1 (Gθ t x u μ) :=
    hθ.comp (by fun_prop : ContDiff ℝ 1 fun θ : ℝ => (t, x, u, μ, θ))
  have c1 := continuous_fderiv_gyrophase h1 t 1
  have c2 := continuous_div_gyrophase h2 x
  have c3 := continuous_fderiv_gyrophase h3 u 1
  have c4 := continuous_fderiv_gyrophase h4 μ 1
  have h7 : (fun θ => fderiv ℝ (Gθ t x u μ) θ 1) = _root_.deriv (Gθ t x u μ) :=
    funext fun θ => fderiv_apply_one_eq_deriv
  have c5 : Continuous fun θ => fderiv ℝ (Gθ t x u μ) θ 1 := by
    rw [h7]
    exact h5.continuous_deriv le_rfl
  have hsum := congrArg gyrophaseAverage (funext h)
  simp only [Time.deriv_eq, ← fderiv_apply_one_eq_deriv] at hsum ⊢
  rw [gyrophaseAverage_add (((c1.fun_add c2).fun_add c3).fun_add c4) c5,
    gyrophaseAverage_add ((c1.fun_add c2).fun_add c3) c4,
    gyrophaseAverage_add (c1.fun_add c2) c3, gyrophaseAverage_add c1 c2] at hsum
  have h6 := gyrophaseAverage_deriv_eq_zero h5 hper
  rw [h7, h6, add_zero] at hsum
  rw [← hsum, fderiv_gyrophaseAverage h1, div_gyrophaseAverage h2, fderiv_gyrophaseAverage h3,
    fderiv_gyrophaseAverage h4]

/-!

## B. The drift-kinetic operator

-/

namespace Species

variable (s : Species) (φ : Time → Space → ℝ) (A b : Time → Space → EuclideanSpace ℝ (Fin 3))
  (B : Time → Space → ℝ)

/-- The left side `∂(B*∥ f)/∂t + ∇ ⬝ (B*∥ f V) + ∂(B*∥ f a)/∂u` of the conservative drift-kinetic
equation for a distribution `f(t, x, u, μ)`. The products `B*∥ V` and `B*∥ a` are the fluxes of
volume of the reduced guiding-center equations. -/
noncomputable def driftKineticOperator (f : Time → Space → ℝ → ℝ → ℝ) (t : Time) (x : Space)
    (u μ : ℝ) : ℝ :=
  ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u * f t x u μ) t +
    (∇ ⬝ fun x => f t x u μ • s.guidingCenterSpaceFlux φ A b B μ t x u) x +
      _root_.deriv (fun u => f t x u μ * s.guidingCenterVelocityFlux φ A b B μ t x u) u

variable {s φ A b B}

/-- The spatial derivatives of a field with continuous second derivatives are continuously
differentiable in time and space. -/
private lemma contDiff_space_deriv {g : Time → Space → ℝ} (hg : ContDiff ℝ 2 ↿g) (i : Fin 3) :
    ContDiff ℝ 1 fun p : Time × Space => ∂[i] (g p.1) p.2 := by
  have h : (fun p : Time × Space => ∂[i] (g p.1) p.2) =
      fun p => fderiv ℝ ↿g p (0, Space.basis i) := by
    funext p
    exact fderiv_space_eq_fderiv_curry g p.1 p.2 _ (hg.differentiable two_ne_zero)
  rw [h]
  exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The time derivative of a field with continuous second derivatives is continuously differentiable
in time and space. -/
private lemma contDiff_time_deriv {g : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ 2 ↿g) :
    ContDiff ℝ 1 fun p : Time × Space => ∂ₜ (fun t => g t p.2) p.1 := by
  have h : (fun p : Time × Space => ∂ₜ (fun t => g t p.2) p.1) =
      fun p => fderiv ℝ ↿g p (1, 0) := by
    funext p
    exact fderiv_time_eq_fderiv_curry g p.1 1 p.2 (hg.differentiable two_ne_zero)
  rw [h]
  exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The curl of a field with continuous second derivatives is continuously differentiable in time
and space. -/
private lemma contDiff_curl {g : Time → Space → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ 2 ↿g) :
    ContDiff ℝ 1 fun p : Time × Space => (∇ ⨯ g p.1) p.2 := by
  have h (i j : Fin 3) := contDiff_space_deriv (g := fun t x => g t x j)
    (contDiff_euclidean.mp hg j) i
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

/-- The cross product of continuously differentiable functions is continuously differentiable. -/
private lemma contDiff_cross {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f g : M → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun p => f p ⨯ₑ₃ g p := by
  have hfi := contDiff_euclidean.mp hf
  have hgi := contDiff_euclidean.mp hg
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, cross_apply_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simp only [Fin.mk_one, cross_apply_one]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simp only [Fin.reduceFinMk, cross_apply_two]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-- The modified fields are continuously differentiable functions of the time, the position, the
parallel velocity and the magnetic moment. -/
private lemma contDiff_modifiedFields (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) :
    (ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => s.modifiedMagneticField A b p.1 p.2.1 p.2.2.1) ∧
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
        s.modifiedElectricField φ A b B p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hp : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have hgrad {g : Time → Space → ℝ} (hg : ContDiff ℝ 2 ↿g) :
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => ∇ (g p.1) p.2.1 := by
    refine contDiff_euclidean.mpr fun i => ?_
    simp only [grad_apply]
    exact (contDiff_space_deriv hg i).comp hp
  constructor
  · exact ((contDiff_curl hA).comp hp).add ((by fun_prop :
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => s.mass * p.2.2.1 / s.charge).smul
        ((contDiff_curl hb).comp hp))
  · exact (((hgrad hφ).neg.sub ((contDiff_time_deriv hA).comp hp)).sub ((by fun_prop :
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => p.2.2.2 / s.charge).smul (hgrad hB))).sub
        ((by fun_prop : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
          s.mass * p.2.2.1 / s.charge).smul ((contDiff_time_deriv hb).comp hp))

/-- The density and the fluxes of volume are continuously differentiable. -/
private lemma contDiff_volumeFluxes (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) :
    (ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
        s.guidingCenterVolumeDensity A b p.1 p.2.1 p.2.2.1) ∧
      (ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
        s.guidingCenterSpaceFlux φ A b B p.2.2.2 p.1 p.2.1 p.2.2.1) ∧
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
        s.guidingCenterVelocityFlux φ A b B p.2.2.2 p.1 p.2.1 p.2.2.1 := by
  obtain ⟨h1, h2⟩ := contDiff_modifiedFields (s := s) hφ hA hb hB
  have h3 : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => b p.1 p.2.1 :=
    (hb.of_le (by norm_num)).comp (by fun_prop :
      ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => (p.1, p.2.1))
  exact ⟨h3.inner ℝ h1, ((by fun_prop : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ =>
    p.2.2.1).smul h1).add (contDiff_cross h2 h3), contDiff_const.mul (h2.inner ℝ h1)⟩

/-!

## C. The average of the conservation law

-/

/-- The drift-kinetic operator and the divergence of the additional fluxes `B*∥ gX` and `B*∥ gU` add
up to the divergence of the total flux. -/
private lemma driftKineticOperator_add_divergence (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) {f gU : Time → Space → ℝ → ℝ → ℝ}
    {gX : Time → Space → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hgX : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => gX p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hgU : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ => gU p.1 p.2.1 p.2.2.1 p.2.2.2)
    (t : Time) (x : Space) (u μ : ℝ) :
    s.driftKineticOperator φ A b B f t x u μ +
        ((∇ ⬝ fun x => s.guidingCenterVolumeDensity A b t x u • gX t x u μ) x +
          _root_.deriv (fun u => s.guidingCenterVolumeDensity A b t x u * gU t x u μ) u) =
      ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u * f t x u μ) t +
        (∇ ⬝ fun x => f t x u μ • s.guidingCenterSpaceFlux φ A b B μ t x u +
          s.guidingCenterVolumeDensity A b t x u • gX t x u μ) x +
        _root_.deriv (fun u => f t x u μ * s.guidingCenterVelocityFlux φ A b B μ t x u +
          s.guidingCenterVolumeDensity A b t x u * gU t x u μ) u := by
  obtain ⟨hD, hSX, hSU⟩ := contDiff_volumeFluxes (s := s) hφ hA hb hB
  have hsx : ContDiff ℝ 1 fun x : Space => (t, x, u, μ) := by fun_prop
  have hsu : ContDiff ℝ 1 fun u : ℝ => (t, x, u, μ) := by fun_prop
  have d1 : Differentiable ℝ fun x => f t x u μ • s.guidingCenterSpaceFlux φ A b B μ t x u :=
    ((hf.smul hSX).comp hsx).differentiable one_ne_zero
  have d2 : Differentiable ℝ fun x => s.guidingCenterVolumeDensity A b t x u • gX t x u μ :=
    ((hD.smul hgX).comp hsx).differentiable one_ne_zero
  have d3 : Differentiable ℝ fun u => f t x u μ * s.guidingCenterVelocityFlux φ A b B μ t x u :=
    ((hf.mul hSU).comp hsu).differentiable one_ne_zero
  have d4 : Differentiable ℝ fun u => s.guidingCenterVolumeDensity A b t x u * gU t x u μ :=
    ((hD.mul hgU).comp hsu).differentiable one_ne_zero
  have hdiv : (∇ ⬝ fun x => f t x u μ • s.guidingCenterSpaceFlux φ A b B μ t x u +
      s.guidingCenterVolumeDensity A b t x u • gX t x u μ) x = _ := congrFun (div_add _ _ d1 d2) x
  rw [driftKineticOperator, hdiv, Pi.add_apply, deriv_fun_add (d3 u) (d4 u)]
  ring

/-- The average over the gyrophase of the conservation law for particles. The distribution `F` and
the source `Q` depend on the time, the position, the parallel velocity, the magnetic moment and the
gyrophase. The rates of change of the position and the parallel velocity are those of the reduced
guiding-center equations plus the remainders `rX` and `rU`. The rates of change of the magnetic
moment and the gyrophase are `rM` and `ω`. The average of `F` satisfies the drift-kinetic equation
with the average source, up to the divergence of the averages of `F` times the remainders. -/
lemma driftKineticOperator_gyrophaseAverage (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) {F rU rM ω Q : Time → Space → ℝ → ℝ → ℝ → ℝ}
    {rX : Time → Space → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ 1 ↿F)
    (hrX : ContDiff ℝ 1 ↿rX) (hrU : ContDiff ℝ 1 ↿rU) (hrM : ContDiff ℝ 1 ↿rM)
    (hω : ContDiff ℝ 1 ↿ω) {t : Time} {x : Space} {u μ : ℝ}
    (hFper : Function.Periodic (F t x u μ) (2 * Real.pi))
    (hωper : Function.Periodic (ω t x u μ) (2 * Real.pi))
    (h : ∀ θ, ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u * F t x u μ θ) t +
      (∇ ⬝ fun x => F t x u μ θ • (s.guidingCenterSpaceFlux φ A b B μ t x u +
        s.guidingCenterVolumeDensity A b t x u • rX t x u μ θ)) x +
      _root_.deriv (fun u => F t x u μ θ * (s.guidingCenterVelocityFlux φ A b B μ t x u +
        s.guidingCenterVolumeDensity A b t x u * rU t x u μ θ)) u +
      _root_.deriv (fun μ => F t x u μ θ *
        (s.guidingCenterVolumeDensity A b t x u * rM t x u μ θ)) μ +
      _root_.deriv (fun θ => F t x u μ θ *
        (s.guidingCenterVolumeDensity A b t x u * ω t x u μ θ)) θ =
      s.guidingCenterVolumeDensity A b t x u * Q t x u μ θ) :
    s.driftKineticOperator φ A b B (fun t x u μ => gyrophaseAverage (F t x u μ)) t x u μ =
      s.guidingCenterVolumeDensity A b t x u * gyrophaseAverage (Q t x u μ) -
        ((∇ ⬝ fun x => s.guidingCenterVolumeDensity A b t x u •
            gyrophaseAverage fun θ => F t x u μ θ • rX t x u μ θ) x +
          _root_.deriv (fun u => s.guidingCenterVolumeDensity A b t x u *
            gyrophaseAverage fun θ => F t x u μ θ • rU t x u μ θ) u +
          _root_.deriv (fun μ => s.guidingCenterVolumeDensity A b t x u *
            gyrophaseAverage fun θ => F t x u μ θ • rM t x u μ θ) μ) := by
  obtain ⟨hD, hSX, hSU⟩ := contDiff_volumeFluxes (s := s) hφ hA hb hB
  have hp : ContDiff ℝ 1 fun p : Time × Space × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.1, p.2.2.2.1) := by
    fun_prop
  have hD' := hD.comp hp
  have hSX' := hSX.comp hp
  have hSU' := hSU.comp hp
  have hav := gyrophaseAverage_conservation
    (G₀ := fun t x u μ θ => s.guidingCenterVolumeDensity A b t x u * F t x u μ θ)
    (GX := fun t x u μ θ => F t x u μ θ • (s.guidingCenterSpaceFlux φ A b B μ t x u +
        s.guidingCenterVolumeDensity A b t x u • rX t x u μ θ))
    (GU := fun t x u μ θ => F t x u μ θ * (s.guidingCenterVelocityFlux φ A b B μ t x u +
        s.guidingCenterVolumeDensity A b t x u * rU t x u μ θ))
    (GM := fun t x u μ θ => F t x u μ θ *
        (s.guidingCenterVolumeDensity A b t x u * rM t x u μ θ))
    (Gθ := fun t x u μ θ => F t x u μ θ *
        (s.guidingCenterVolumeDensity A b t x u * ω t x u μ θ))
    (Q := fun t x u μ θ => s.guidingCenterVolumeDensity A b t x u * Q t x u μ θ)
    (hD'.mul hF) (hF.smul (hSX'.add (hD'.smul hrX))) (hF.mul (hSU'.add (hD'.mul hrU)))
    (hF.mul (hD'.mul hrM)) (hF.mul (hD'.mul hω)) (t := t) (x := x) (u := u) (μ := μ)
    (fun θ => by simp only [hFper θ, hωper θ]) h
  -- The averages of the fluxes.
  have hline (t : Time) (x : Space) (u μ : ℝ) :
      ContDiff ℝ 1 fun θ : ℝ => (t, x, u, μ, θ) := by fun_prop
  have hFc (t : Time) (x : Space) (u μ : ℝ) : Continuous (F t x u μ) :=
    (hF.comp (hline t x u μ)).continuous
  have e1 (x : Space) := gyrophaseAverage_smul_add_smul (r := rX t x u μ) (hFc t x u μ)
    (hrX.comp (hline t x u μ)).continuous (s.guidingCenterSpaceFlux φ A b B μ t x u)
    (s.guidingCenterVolumeDensity A b t x u)
  have e2 (u : ℝ) := gyrophaseAverage_smul_add_smul (r := rU t x u μ) (hFc t x u μ)
    (hrU.comp (hline t x u μ)).continuous (s.guidingCenterVelocityFlux φ A b B μ t x u)
    (s.guidingCenterVolumeDensity A b t x u)
  have e3 (μ : ℝ) := gyrophaseAverage_smul_add_smul (r := rM t x u μ) (hFc t x u μ)
    (hrM.comp (hline t x u μ)).continuous 0 (s.guidingCenterVolumeDensity A b t x u)
  simp only [smul_eq_mul, zero_add, mul_zero] at e2 e3
  have hop := driftKineticOperator_add_divergence (s := s) hφ hA hb hB
    (f := fun t x u μ => gyrophaseAverage (F t x u μ))
    (gX := fun t x u μ => gyrophaseAverage fun θ => F t x u μ θ • rX t x u μ θ)
    (gU := fun t x u μ => gyrophaseAverage fun θ => F t x u μ θ • rU t x u μ θ)
    (contDiff_gyrophaseAverage hF)
    (contDiff_gyrophaseAverage (G := fun t x u μ θ => F t x u μ θ • rX t x u μ θ) (hF.smul hrX))
    (contDiff_gyrophaseAverage (G := fun t x u μ θ => F t x u μ θ • rU t x u μ θ) (hF.smul hrU))
    t x u μ
  simp only [gyrophaseAverage_const_mul, e1, e2, e3] at hav
  simp only [smul_eq_mul] at hop ⊢
  linear_combination hop + hav

/-!

## D. The advective form

-/

/-- The drift-kinetic operator is the product of the density of volume and the rate of change of the
distribution along the reduced motion. This is a consequence of Liouville's theorem. -/
lemma driftKineticOperator_eq_advective (hq : s.charge ≠ 0) (hφ : ContDiff ℝ 2 ↿φ)
    (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B)
    {f : Time → Space → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 ↿f) (t : Time) (x : Space) (u μ : ℝ) :
    s.driftKineticOperator φ A b B f t x u μ =
      s.guidingCenterVolumeDensity A b t x u * ∂ₜ (fun t => f t x u μ) t +
        ⟪∇ (fun x => f t x u μ) x, s.guidingCenterSpaceFlux φ A b B μ t x u⟫_ℝ +
          s.guidingCenterVelocityFlux φ A b B μ t x u * _root_.deriv (fun u => f t x u μ) u := by
  obtain ⟨hD, hSX, hSU⟩ := contDiff_volumeFluxes (s := s) hφ hA hb hB
  have hst : ContDiff ℝ 1 fun t : Time => (t, x, u, μ) := by fun_prop
  have hsx : ContDiff ℝ 1 fun x : Space => (t, x, u, μ) := by fun_prop
  have hsu : ContDiff ℝ 1 fun u : ℝ => (t, x, u, μ) := by fun_prop
  have d1 : Differentiable ℝ fun t => s.guidingCenterVolumeDensity A b t x u :=
    (hD.comp hst).differentiable one_ne_zero
  have d2 : Differentiable ℝ fun t => f t x u μ := (hf.comp hst).differentiable one_ne_zero
  have d3 : Differentiable ℝ fun x => f t x u μ := (hf.comp hsx).differentiable one_ne_zero
  have d4 : Differentiable ℝ fun x => s.guidingCenterSpaceFlux φ A b B μ t x u :=
    (hSX.comp hsx).differentiable one_ne_zero
  have d5 : Differentiable ℝ fun u => f t x u μ := (hf.comp hsu).differentiable one_ne_zero
  have d6 : Differentiable ℝ fun u => s.guidingCenterVelocityFlux φ A b B μ t x u :=
    (hSU.comp hsu).differentiable one_ne_zero
  have h1 : ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u * f t x u μ) t =
      s.guidingCenterVolumeDensity A b t x u * ∂ₜ (fun t => f t x u μ) t +
        f t x u μ * ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul (d1 t) (d2 t)]
    rfl
  have h2 := guidingCenter_liouville hq hφ hA hb hB t x u μ
  rw [driftKineticOperator, h1, Space.div_fun_smul _ _ d3 d4, deriv_fun_mul (d5 u) (d6 u)]
  linear_combination f t x u μ * h2

end Species

/-!

## E. The collision operator

-/

/-- The divergence of a vector field in velocity space as a sum of partial derivatives. -/
lemma divergence_eq_sum_single (Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    divergence ℝ Γ v = ∑ i, fderiv ℝ Γ v (EuclideanSpace.single i 1) i := by
  rw [divergence_eq_sum_fderiv' (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp

namespace Species

variable (s : Species)

/-- The magnetic moment `m |v - (v ⬝ b) b|² / (2 B)` of a particle with velocity `v` in a field of
strength `B` and direction `b`. -/
noncomputable def velocityMoment (b : EuclideanSpace ℝ (Fin 3)) (B : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := s.mass * ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 / (2 * B)

/-- The collision operator `∂(ν u g + κ ∂g/∂u)/∂u + ∂(2 μ (ν g + κ (m / B) ∂g/∂μ))/∂μ` with the
friction coefficient `ν` and the diffusion coefficient `κ` for a distribution `g(u, μ)`. -/
noncomputable def driftKineticCollisions (B ν κ : ℝ) (g : ℝ → ℝ → ℝ) (u μ : ℝ) : ℝ :=
  _root_.deriv (fun u => ν * u * g u μ + κ * _root_.deriv (fun u => g u μ) u) u +
    _root_.deriv (fun μ => 2 * μ * (ν * g u μ + κ * (s.mass / B) * _root_.deriv (g u) μ)) μ

variable {s} {b : EuclideanSpace ℝ (Fin 3)} {B : ℝ}

/-- The derivative of the magnetic moment with respect to the velocity. -/
private lemma hasFDerivAt_velocityMoment (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (s.velocityMoment b B) ((s.mass / B) • innerSL ℝ (v - ⟪v, b⟫_ℝ • b)) v := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hu : HasFDerivAt (fun v => ⟪v, b⟫_ℝ) (innerSL ℝ b) v := by
    have h := (innerSL ℝ b).hasFDerivAt (x := v)
    refine h.congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact real_inner_comm _ _
  have hw : HasFDerivAt (fun v => v - ⟪v, b⟫_ℝ • b)
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ b).smulRight b) v :=
    (hasFDerivAt_id v).fun_sub (hu.smul_const b)
  have h := (hw.norm_sq.const_mul (s.mass / (2 * B)))
  have hfun : s.velocityMoment b B = fun v => s.mass / (2 * B) * ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 := by
    funext v
    rw [velocityMoment]
    ring
  rw [hfun]
  refine h.congr_fderiv ?_
  ext y
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
    real_inner_comm b, nsmul_eq_mul]
  push_cast
  by_cases hB : B = 0
  · simp [hB]
  · field_simp
    ring

/-- The derivative of a function of the parallel velocity and the magnetic moment. -/
private lemma hasFDerivAt_comp_velocityMoment (hb : ‖b‖ = 1) {g : ℝ → ℝ → ℝ}
    (hg : Differentiable ℝ ↿g) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v => g ⟪v, b⟫_ℝ (s.velocityMoment b B v))
      (_root_.deriv (fun u => g u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ • innerSL ℝ b +
        (_root_.deriv (g ⟪v, b⟫_ℝ) (s.velocityMoment b B v) * (s.mass / B)) •
          innerSL ℝ (v - ⟪v, b⟫_ℝ • b)) v := by
  have hu : HasFDerivAt (fun v => ⟪v, b⟫_ℝ) (innerSL ℝ b) v := by
    refine ((innerSL ℝ b).hasFDerivAt (x := v)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact real_inner_comm _ _
  have hd := (hg (⟪v, b⟫_ℝ, s.velocityMoment b B v)).hasFDerivAt
  have h1 : _root_.deriv (fun u => g u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ =
      fderiv ℝ ↿g (⟪v, b⟫_ℝ, s.velocityMoment b B v) (1, 0) :=
    (hd.comp_hasDerivAt (f := fun u => (u, s.velocityMoment b B v)) _
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have h2 : _root_.deriv (g ⟪v, b⟫_ℝ) (s.velocityMoment b B v) =
      fderiv ℝ ↿g (⟪v, b⟫_ℝ, s.velocityMoment b B v) (0, 1) :=
    (hd.comp_hasDerivAt (f := fun μ => (⟪v, b⟫_ℝ, μ)) _
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  refine (hd.comp (f := fun v => (⟪v, b⟫_ℝ, s.velocityMoment b B v)) v
    (hu.prodMk (hasFDerivAt_velocityMoment hb v))).congr_fderiv ?_
  ext y
  have hsplit (p q : ℝ) : ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) := by ext <;> simp
  rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    hsplit (innerSL ℝ b y), map_add, map_smul, map_smul]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The divergence in velocity space of a flux with the parallel component `p(u, μ)` and the
perpendicular component `c(u, μ)` times the perpendicular velocity. In the variables `u` and `μ` it
is `∂p/∂u + ∂(2 μ c)/∂μ`. -/
lemma divergence_gyrotropic (hb : ‖b‖ = 1) (hB : B ≠ 0) {p c : ℝ → ℝ → ℝ}
    (hp : Differentiable ℝ ↿p) (hc : Differentiable ℝ ↿c) (v : EuclideanSpace ℝ (Fin 3)) :
    divergence ℝ (fun v => p ⟪v, b⟫_ℝ (s.velocityMoment b B v) • b +
      c ⟪v, b⟫_ℝ (s.velocityMoment b B v) • (v - ⟪v, b⟫_ℝ • b)) v =
        _root_.deriv (fun u => p u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ +
          _root_.deriv (fun μ => 2 * μ * c ⟪v, b⟫_ℝ μ) (s.velocityMoment b B v) := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hu : HasFDerivAt (fun v => ⟪v, b⟫_ℝ) (innerSL ℝ b) v := by
    refine ((innerSL ℝ b).hasFDerivAt (x := v)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact real_inner_comm _ _
  have hw : HasFDerivAt (fun v => v - ⟪v, b⟫_ℝ • b)
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ b).smulRight b) v :=
    (hasFDerivAt_id v).fun_sub (hu.smul_const b)
  have hcd : DifferentiableAt ℝ (c ⟪v, b⟫_ℝ) (s.velocityMoment b B v) :=
    (hc.comp (by fun_prop : Differentiable ℝ fun μ : ℝ => (⟪v, b⟫_ℝ, μ))) _
  have hΓ := ((hasFDerivAt_comp_velocityMoment (s := s) (B := B) hb hp v).smul_const b).fun_add
    ((hasFDerivAt_comp_velocityMoment (s := s) (B := B) hb hc v).fun_smul hw)
  have hder : _root_.deriv (fun μ => 2 * μ * c ⟪v, b⟫_ℝ μ) (s.velocityMoment b B v) =
      2 * c ⟪v, b⟫_ℝ (s.velocityMoment b B v) +
        2 * s.velocityMoment b B v * _root_.deriv (c ⟪v, b⟫_ℝ) (s.velocityMoment b B v) := by
    have h1 := (((hasDerivAt_id (s.velocityMoment b B v)).const_mul 2).fun_mul hcd.hasDerivAt)
    simpa using h1.deriv
  have hM : s.velocityMoment b B v * 2 = s.mass / B * ‖v - ⟪v, b⟫_ℝ • b‖ ^ 2 := by
    rw [velocityMoment]
    field_simp
  rw [divergence_eq_sum_single, hΓ.fderiv, hder]
  set w := v - ⟪v, b⟫_ℝ • b with hwdef
  have hwb : ⟪w, b⟫_ℝ = 0 := by
    rw [hwdef, inner_sub_left, real_inner_smul_left, hbb]
    ring
  rw [← real_inner_self_eq_norm_sq] at hM
  rw [inner_eq_three] at hbb hwb hM
  simp only [Fin.sum_univ_three, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, PiLp.single_apply]
  norm_num
  set P := _root_.deriv (fun u => p u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ
  set P' := _root_.deriv (p ⟪v, b⟫_ℝ) (s.velocityMoment b B v)
  set C := _root_.deriv (fun u => c u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ
  set C' := _root_.deriv (c ⟪v, b⟫_ℝ) (s.velocityMoment b B v)
  linear_combination (P - c ⟪v, b⟫_ℝ (s.velocityMoment b B v)) * hbb +
    (P' * (s.mass / B) + C) * hwb - C' * hM

/-- Friction and diffusion in velocity space for a distribution that depends on the parallel
velocity and the magnetic moment. The operator `∇ᵥ ⬝ (ν v f + κ ∇ᵥ f)` is transformed to the
variables `u` and `μ`. -/
lemma divergence_fokkerPlanck (hb : ‖b‖ = 1) (hB : B ≠ 0) (ν κ : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 2 ↿g) (v : EuclideanSpace ℝ (Fin 3)) :
    divergence ℝ (fun v => (ν * g ⟪v, b⟫_ℝ (s.velocityMoment b B v)) • v +
      κ • gradient (fun v => g ⟪v, b⟫_ℝ (s.velocityMoment b B v)) v) v =
        s.driftKineticCollisions B ν κ g ⟪v, b⟫_ℝ (s.velocityMoment b B v) := by
  have hgd := hg.differentiable two_ne_zero
  have hu : Differentiable ℝ ↿(fun u μ => _root_.deriv (fun u => g u μ) u) :=
    (contDiff_deriv_fst (n := 1) (f := g) hg).differentiable one_ne_zero
  have hμ : Differentiable ℝ ↿(fun u μ => _root_.deriv (g u) μ) :=
    (contDiff_deriv_snd (n := 1) (f := g) hg).differentiable one_ne_zero
  have hgrad (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun v => g ⟪v, b⟫_ℝ (s.velocityMoment b B v)) v =
        _root_.deriv (fun u => g u (s.velocityMoment b B v)) ⟪v, b⟫_ℝ • b +
          (_root_.deriv (g ⟪v, b⟫_ℝ) (s.velocityMoment b B v) * (s.mass / B)) •
            (v - ⟪v, b⟫_ℝ • b) := by
    refine ext_inner_right ℝ fun y => ?_
    rw [inner_gradient_left, (hasFDerivAt_comp_velocityMoment hb hgd v).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
  have h := divergence_gyrotropic (s := s) hb hB
    (p := fun u μ => ν * u * g u μ + κ * _root_.deriv (fun u => g u μ) u)
    (c := fun u μ => ν * g u μ + κ * (s.mass / B) * _root_.deriv (g u) μ)
    (((differentiable_fst.const_mul ν).mul hgd).add (hu.const_mul κ))
    ((hgd.const_mul ν).add (hμ.const_mul (κ * (s.mass / B)))) v
  rw [driftKineticCollisions, ← h]
  congr 1
  funext v
  rw [hgrad]
  module

/-!

## F. The drift-kinetic equation

-/

/-- The conservative drift-kinetic equation for a distribution `f(t, x, u, μ)` with the source `S`
and collisions with the friction coefficient `ν(t, x)` and the diffusion coefficient `κ(t, x)`. The
collision operator is multiplied by the field strength, which is the density of volume to leading
order. The collision term is then a divergence in the variables `u` and `μ`, as required by the
conservation of particles. -/
def IsDriftKineticSolution (s : Species) (φ : Time → Space → ℝ)
    (A b : Time → Space → EuclideanSpace ℝ (Fin 3)) (B ν κ : Time → Space → ℝ)
    (S f : Time → Space → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x u μ, 0 < μ → s.driftKineticOperator φ A b B f t x u μ =
    s.guidingCenterVolumeDensity A b t x u * S t x u μ +
      B t x * s.driftKineticCollisions (B t x) (ν t x) (κ t x) (f t x) u μ

/-- The advective form of the drift-kinetic equation. -/
lemma isDriftKineticSolution_iff {φ : Time → Space → ℝ}
    {A b : Time → Space → EuclideanSpace ℝ (Fin 3)} {B ν κ : Time → Space → ℝ}
    (hq : s.charge ≠ 0) (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b)
    (hB : ContDiff ℝ 2 ↿B) {S f : Time → Space → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 ↿f) :
    s.IsDriftKineticSolution φ A b B ν κ S f ↔ ∀ t x u μ, 0 < μ →
      s.guidingCenterVolumeDensity A b t x u * ∂ₜ (fun t => f t x u μ) t +
        ⟪∇ (fun x => f t x u μ) x, s.guidingCenterSpaceFlux φ A b B μ t x u⟫_ℝ +
          s.guidingCenterVelocityFlux φ A b B μ t x u * _root_.deriv (fun u => f t x u μ) u =
      s.guidingCenterVolumeDensity A b t x u * S t x u μ +
        B t x * s.driftKineticCollisions (B t x) (ν t x) (κ t x) (f t x) u μ := by
  simp only [IsDriftKineticSolution, driftKineticOperator_eq_advective hq hφ hA hb hB hf]

end Species

end Plasma
