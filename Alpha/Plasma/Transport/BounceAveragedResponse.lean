/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Transport.TrappedFraction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The bounce-averaged kinetic equation with pitch-angle scattering

The distribution function at low collision frequency on one magnetic surface.

## i. Overview

In the banana regime the particles complete their orbits on a magnetic surface many times between
collisions. At constant speed the distribution function to first order in the gyroradius is then

`f₁ = K ξ / B + σ g(λ)`, with `ξ = σ √(1 - λ B)`,

where `ξ` is the cosine of the pitch angle, `σ` its sign and `λ = (1 - ξ²) / B` the invariant of the
motion. The first term is proportional to the gradients of the plasma. The function `g` does not
vary on the magnetic surface. It is zero for trapped particles, `λ B_max ≥ 1`, because these have
equal densities for the two signs.

For passing particles `g` follows from the average of the kinetic equation over the surface with the
weight `B / ξ`, which removes the derivative along the magnetic field,

`⟨(B / ξ) C(f₁)⟩ + S = 0`.

Here `C` is the operator of pitch-angle scattering with the deflection frequency `ν`, and `S` is the
average of sources proportional to `ξ`, such as the force of an electric field. The equation has one
solution that is regular at `λ = 0` and continuous at the boundary of the trapped region,

`g(λ) = -(1/2) (K - S / ν) ∫_λ^(1/B_max) ds / ⟨√(1 - s B)⟩`.

The moments with the weight `ξ` then contain the effective fraction `f_t` of trapped particles. With
`k = K - S / ν` they are

`⟨B ∫ ξ f₁ dξ⟩ = (2/3) (K - (1 - f_t) k)` and
`⟨B⁻¹ ∫ ξ f₁ dξ⟩ = (2/3) (K ⟨B⁻²⟩ - (1 - f_t) k / ⟨B²⟩)`.

## ii. Key results

- `Plasma.pitchAngleOperator` : The collision operator in the variable `λ`.
- `Plasma.pitchAngleOperator_eq` : The relation to the variable `ξ`.
- `Plasma.IsBounceAveragedSolution` : The averaged equation.
- `Plasma.IsSurfaceFieldStrength.isBounceAveragedSolution_iff` : Its unique solution.
- `Plasma.integral_mul_pitchAngleScattering` : The friction of pitch-angle scattering.
- `Plasma.IsSurfaceFieldStrength.average_mul_pitchMoment`,
  `Plasma.IsSurfaceFieldStrength.average_pitchMoment_div` : The moments of the solution.

## iii. Table of contents

- A. Pitch-angle scattering
- B. The average of the parallel velocity
- C. The averaged equation and its solution
- D. Moments of the distribution function

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, on transport in the
  banana regime. [ref: helander_sigmar_2002]
* F. L. Hinton and R. D. Hazeltine, Theory of plasma transport in toroidal confinement systems.
  [ref: hinton_hazeltine_1976]
-/

@[expose] public section

namespace Plasma

open Filter MeasureTheory Set Topology

/-!

## A. Pitch-angle scattering

-/

/-- The operator `(ν / 2) ∂/∂ξ (1 - ξ²) ∂/∂ξ` of pitch-angle scattering with the deflection
frequency `ν`, in the variable `λ = (1 - ξ²) / b` at a point with the field strength `b`, for
`ξ > 0`. -/
noncomputable def pitchAngleOperator (ν b : ℝ) (h : ℝ → ℝ) (l : ℝ) : ℝ :=
  ν * (2 * √(1 - l * b) / b) * deriv (fun l => l * √(1 - l * b) * deriv h l) l

/-- The operator of pitch-angle scattering in the cosine `ξ` of the pitch angle and in the variable
`λ = (1 - ξ²) / b`. -/
lemma pitchAngleOperator_eq {ν b ξ : ℝ} {h : ℝ → ℝ} (hb : 0 < b) (h0 : 0 < ξ)
    (hh : ∀ᶠ l in 𝓝 ((1 - ξ ^ 2) / b), DifferentiableAt ℝ h l)
    (hh' : DifferentiableAt ℝ (deriv h) ((1 - ξ ^ 2) / b)) :
    ν / 2 * deriv (fun ξ => (1 - ξ ^ 2) * deriv (fun ξ => h ((1 - ξ ^ 2) / b)) ξ) ξ =
      pitchAngleOperator ν b h ((1 - ξ ^ 2) / b) := by
  have hl (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => (1 - ξ ^ 2) / b) (-(2 * ξ) / b) ξ := by
    have h2 := ((hasDerivAt_pow 2 ξ).const_sub 1).div_const b
    simpa using h2
  have hsq {ξ : ℝ} (hξ : 0 < ξ) : √(1 - (1 - ξ ^ 2) / b * b) = ξ := by
    rw [div_mul_cancel₀ _ hb.ne', sub_sub_cancel, Real.sqrt_sq hξ.le]
  have hflux : (fun ξ => (1 - ξ ^ 2) * deriv (fun ξ => h ((1 - ξ ^ 2) / b)) ξ) =ᶠ[𝓝 ξ]
      fun ξ => -2 * ((1 - ξ ^ 2) / b * √(1 - (1 - ξ ^ 2) / b * b) *
        deriv h ((1 - ξ ^ 2) / b)) := by
    filter_upwards [(hl ξ).continuousAt.eventually hh, lt_mem_nhds h0] with x hx hx0
    have h2 : HasDerivAt (fun ξ => h ((1 - ξ ^ 2) / b)) _ x := hx.hasDerivAt.comp x (hl x)
    rw [h2.deriv, hsq hx0]
    ring
  have hpos : 0 < 1 - (1 - ξ ^ 2) / b * b := by
    rw [div_mul_cancel₀ _ hb.ne', sub_sub_cancel]
    positivity
  have hs : DifferentiableAt ℝ (fun l : ℝ => 1 - l * b) ((1 - ξ ^ 2) / b) := by fun_prop
  have hP : DifferentiableAt ℝ (fun l => l * √(1 - l * b) * deriv h l) ((1 - ξ ^ 2) / b) :=
    (differentiableAt_id.mul (hs.sqrt hpos.ne')).mul hh'
  have h3 : HasDerivAt (fun ξ : ℝ => -2 * ((1 - ξ ^ 2) / b * √(1 - (1 - ξ ^ 2) / b * b) *
      deriv h ((1 - ξ ^ 2) / b))) _ ξ := (hP.hasDerivAt.comp ξ (hl ξ)).const_mul (-2)
  rw [hflux.deriv_eq, h3.deriv, pitchAngleOperator, hsq h0]
  ring

/-!

## B. The average of the parallel velocity

-/

/-- The field strength `B` is a measurable function on the magnetic surface. It has the positive
lower bound `Bmin`, and `Bmax` is its least upper bound. Particles with `λ Bmax ≥ 1` are trapped. -/
structure IsSurfaceFieldStrength {α : Type*} [MeasurableSpace α] (B : α → ℝ) (Bmin Bmax : ℝ) :
    Prop where
  /-- The field strength is measurable. -/
  measurable : Measurable B
  /-- The lower bound is positive. -/
  pos : 0 < Bmin
  /-- The field strength is at least `Bmin`. -/
  lower : ∀ x, Bmin ≤ B x
  /-- The least upper bound of the field strength is `Bmax`. -/
  isLUB : IsLUB (range B) Bmax

/-- Passing particles have `1 - λ B > 0` everywhere. -/
lemma passing_pos {l Bmax : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : 0 < 1 - l * Bmax := by
  have hB : 0 < Bmax := one_div_pos.mp (hl.1.trans hl.2)
  have := (lt_div_iff₀ hB).mp hl.2
  linarith

variable {α : Type*} [MeasurableSpace α] {σ : Measure α} [IsProbabilityMeasure σ] {B : α → ℝ}
  {Bmin Bmax : ℝ}

namespace IsSurfaceFieldStrength

/-- The field strength is at most `Bmax`. -/
lemma upper (h : IsSurfaceFieldStrength B Bmin Bmax) (x : α) : B x ≤ Bmax :=
  h.isLUB.1 (mem_range_self x)

/-- The field strength is positive. -/
lemma field_pos (h : IsSurfaceFieldStrength B Bmin Bmax) (x : α) : 0 < B x :=
  h.pos.trans_le (h.lower x)

include σ in
/-- The upper bound of the field strength is positive. -/
lemma max_pos (h : IsSurfaceFieldStrength B Bmin Bmax) : 0 < Bmax := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure σ
  exact (h.field_pos (Classical.arbitrary α)).trans_le (h.upper _)

/-- Bounded functions of the field strength have an average. -/
lemma integrable_of_le (f : α → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f σ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

variable (h : IsSurfaceFieldStrength B Bmin Bmax)
include h

/-- A lower bound for `1 - λ B`. -/
lemma one_sub_le {l : ℝ} (hl : 0 ≤ l) (x : α) : 1 - l * Bmax ≤ 1 - l * B x := by
  linarith [mul_le_mul_of_nonneg_left (h.upper x) hl]

/-- The parallel velocity has an average. -/
lemma integrable_sqrt {l : ℝ} (hl : 0 ≤ l) : Integrable (fun x => √(1 - l * B x)) σ := by
  refine integrable_of_le _ (by have := h.measurable; fun_prop) (C := 1) fun x => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [mul_nonneg hl (h.field_pos x).le]

/-- The average of the parallel velocity is at least `√(1 - λ B_max)`. -/
lemma sqrt_le_average {l : ℝ} (hl : 0 ≤ l) : √(1 - l * Bmax) ≤ ∫ x, √(1 - l * B x) ∂σ := by
  have h1 := integral_mono (μ := σ) (integrable_const _) (h.integrable_sqrt hl)
    fun x => Real.sqrt_le_sqrt (h.one_sub_le hl x)
  simpa using h1

/-- The average of the parallel velocity is at most one. -/
lemma average_le_one {l : ℝ} (hl : 0 ≤ l) : ∫ x, √(1 - l * B x) ∂σ ≤ 1 := by
  have h1 := integral_mono (μ := σ) (h.integrable_sqrt hl) (integrable_const 1) fun x =>
    Real.sqrt_le_one.mpr (by linarith [mul_nonneg hl (h.field_pos x).le])
  simpa using h1

/-- The average of the parallel velocity of passing particles is positive. -/
lemma average_pos {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : 0 < ∫ x, √(1 - l * B x) ∂σ :=
  (Real.sqrt_pos.mpr (passing_pos hl)).trans_le (h.sqrt_le_average hl.1.le)

/-- The reciprocal of the parallel velocity of passing particles has an average. -/
lemma integrable_div_sqrt {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    Integrable (fun x => B x / (2 * √(1 - l * B x))) σ := by
  have hκ := Real.sqrt_pos.mpr (passing_pos hl)
  refine integrable_of_le _ (by have := h.measurable; fun_prop)
    (C := Bmax / (2 * √(1 - l * Bmax))) fun x => ?_
  have h1 := Real.sqrt_le_sqrt (h.one_sub_le hl.1.le x)
  have h2 := h.field_pos x
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div₀ (h2.le.trans (h.upper x)) (h.upper x) (by positivity) (by linarith)

/-- The derivative of the average of the parallel velocity in the variable `λ`. -/
lemma hasDerivAt_average {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    HasDerivAt (fun l => ∫ x, √(1 - l * B x) ∂σ) (-∫ x, B x / (2 * √(1 - l * B x)) ∂σ) l := by
  obtain ⟨l₂, hl2, hl3⟩ := exists_between hl.2
  have hl₂ : l₂ ∈ Ioo 0 (1 / Bmax) := ⟨hl.1.trans hl2, hl3⟩
  have hκ := Real.sqrt_pos.mpr (passing_pos hl₂)
  have hB : 0 < Bmax := one_div_pos.mp (hl.1.trans hl.2)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun l x => -(B x / (2 * √(1 - l * B x))))
    (bound := fun _ => Bmax / (2 * √(1 - l₂ * Bmax)))
    (Ioo_mem_nhds hl.1 hl2) (Eventually.of_forall fun l' => ?_) (h.integrable_sqrt hl.1.le)
    (h.integrable_div_sqrt hl).aestronglyMeasurable.neg (Eventually.of_forall fun x l' hl' => ?_)
    (integrable_const _) (Eventually.of_forall fun x l' hl' => ?_)).2
  · have := h.measurable
    exact (by fun_prop : Measurable fun x => √(1 - l' * B x)).aestronglyMeasurable
  · have h0 := h.field_pos x
    have h1 : √(1 - l₂ * Bmax) ≤ √(1 - l' * B x) := by
      refine Real.sqrt_le_sqrt ?_
      have h2 := h.one_sub_le hl'.1.le x
      nlinarith [hl'.2]
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact div_le_div₀ hB.le (h.upper x) (by positivity) (by linarith)
  · have h2 : 0 < 1 - l' * B x :=
      (passing_pos ⟨hl'.1, hl'.2.trans hl3⟩).trans_le (h.one_sub_le hl'.1.le x)
    have h3 : HasDerivAt (fun l => 1 - l * B x) (-(1 * B x)) l' :=
      ((hasDerivAt_id l').mul_const (B x)).const_sub 1
    refine (h3.sqrt h2.ne').congr_deriv ?_
    ring

/-- The reciprocal of the average parallel velocity is integrable up to the boundary of the trapped
region. -/
lemma intervalIntegrable_inv_average :
    IntervalIntegrable (fun l => (∫ x, √(1 - l * B x) ∂σ)⁻¹) volume 0 (1 / Bmax) := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le]
  have h1 : IntervalIntegrable (fun l : ℝ => (1 - l * Bmax) ^ (-(1 / 2) : ℝ)) volume 0
      (1 / Bmax) := by
    have h2 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h3 := (h2.comp_mul_right (c := Bmax)).comp_sub_left (1 / Bmax)
    simp only [zero_div, sub_zero, sub_self] at h3
    refine h3.symm.congr_ae (Eventually.of_forall fun l => ?_)
    dsimp only
    congr 1
    field_simp
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le] at h1
  refine Integrable.mono' h1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun l hl => ?_) measurableSet_Ioo
    exact ((h.hasDerivAt_average hl).continuousAt.inv₀ (h.average_pos hl).ne').continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h2 := passing_pos hl
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (h.average_pos hl).le), Real.rpow_neg h2.le,
      ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr h2) (h.sqrt_le_average hl.1.le)

end IsSurfaceFieldStrength

/-!

## C. The averaged equation and its solution

-/

variable {ν K S k : ℝ} {g : ℝ → ℝ}

/-- The part `g(λ)` of the distribution function of passing particles with `ξ > 0` satisfies the
averaged kinetic equation `⟨(B / ξ) C(K ξ / B + g)⟩ + S = 0`. It is regular for particles that move
along the magnetic field, `λ → 0`, and it vanishes at the boundary of the trapped region,
`λ → 1 / B_max`. -/
structure IsBounceAveragedSolution (σ : Measure α) (B : α → ℝ) (Bmax ν K S : ℝ) (g : ℝ → ℝ) :
    Prop where
  /-- The function `g` is differentiable for the passing particles. -/
  differentiableAt : ∀ l ∈ Ioo 0 (1 / Bmax), DifferentiableAt ℝ g l
  /-- The derivative of `g` is differentiable for the passing particles. -/
  differentiableAt_deriv : ∀ l ∈ Ioo 0 (1 / Bmax), DifferentiableAt ℝ (deriv g) l
  /-- The averaged kinetic equation `⟨(B / ξ) C(K ξ / B + g)⟩ + S = 0`. -/
  average : ∀ l ∈ Ioo 0 (1 / Bmax), ∫ x, B x / √(1 - l * B x) *
    pitchAngleOperator ν (B x) (fun l => K * √(1 - l * B x) / B x + g l) l ∂σ + S = 0
  /-- The flux `λ g'(λ)` in the pitch-angle variable vanishes as `λ → 0`. -/
  regular : Tendsto (fun l => l * deriv g l) (𝓝[>] 0) (𝓝 0)
  /-- The function `g` tends to zero at the boundary `λ = 1 / B_max` of the trapped region. -/
  boundary : Tendsto g (𝓝[<] (1 / Bmax)) (𝓝 0)

/-- The function `-(k / 2) ∫_λ^(1/B_max) ds / ⟨√(1 - s B)⟩` of the passing particles, continued by
zero to the trapped particles. -/
noncomputable def passingResponse (σ : Measure α) (B : α → ℝ) (Bmax k l : ℝ) : ℝ :=
  -(k / 2) * ∫ s in min l (1 / Bmax)..1 / Bmax, (∫ x, √(1 - s * B x) ∂σ)⁻¹

omit [IsProbabilityMeasure σ] in
/-- The response vanishes for trapped particles. -/
lemma passingResponse_of_le {l : ℝ} (hl : 1 / Bmax ≤ l) : passingResponse σ B Bmax k l = 0 := by
  rw [passingResponse, min_eq_right hl, intervalIntegral.integral_same, mul_zero]

namespace IsSurfaceFieldStrength

variable (h : IsSurfaceFieldStrength B Bmin Bmax)
include h

/-- The response is continuous for `λ ≥ 0`. -/
lemma continuousOn_passingResponse (k : ℝ) :
    ContinuousOn (passingResponse σ B Bmax k) (Ici 0) := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  have h1 : ContinuousOn (fun l => ∫ s in l..1 / Bmax, (∫ x, √(1 - s * B x) ∂σ)⁻¹)
      (Icc 0 (1 / Bmax)) := by
    have h2 := (h.intervalIntegrable_inv_average (σ := σ))
    have h3 := intervalIntegral.continuousOn_primitive_interval_left
      (a := 0) (b := 1 / Bmax) (μ := volume) (f := fun s => (∫ x, √(1 - s * B x) ∂σ)⁻¹)
      (by rw [uIcc_of_le hc.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hc.le).mp h2)
    rwa [uIcc_of_le hc.le] at h3
  refine continuousOn_const.mul (h1.comp (by fun_prop) fun l hl => ?_)
  exact ⟨le_min hl hc.le, min_le_right _ _⟩

/-- The derivative of the response of passing particles. -/
lemma hasDerivAt_passingResponse (k : ℝ) {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    HasDerivAt (passingResponse σ B Bmax k) (k / 2 * (∫ x, √(1 - l * B x) ∂σ)⁻¹) l := by
  have h1 := h.intervalIntegrable_inv_average (σ := σ)
  have hcont {s : ℝ} (hs : s ∈ Ioo 0 (1 / Bmax)) :
      ContinuousAt (fun l => (∫ x, √(1 - l * B x) ∂σ)⁻¹) s :=
    (h.hasDerivAt_average hs).continuousAt.inv₀ (h.average_pos hs).ne'
  have hsub : uIcc l (1 / Bmax) ⊆ uIcc 0 (1 / Bmax) := by
    rw [uIcc_of_le hl.2.le, uIcc_of_le (hl.1.trans hl.2).le]
    exact Icc_subset_Icc_left hl.1.le
  have hmeas : StronglyMeasurableAtFilter (fun l => (∫ x, √(1 - l * B x) ∂σ)⁻¹) (𝓝 l) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (fun s hs => (hcont hs).continuousWithinAt) l hl
  have h2 := (intervalIntegral.integral_hasDerivAt_left (h1.mono_set hsub) hmeas
    (hcont hl)).const_mul (-(k / 2))
  have he : passingResponse σ B Bmax k =ᶠ[𝓝 l]
      fun l => -(k / 2) * ∫ s in l..1 / Bmax, (∫ x, √(1 - s * B x) ∂σ)⁻¹ := by
    filter_upwards [lt_mem_nhds hl.1, gt_mem_nhds hl.2] with s _ hs
    rw [passingResponse, min_eq_left hs.le]
  refine (h2.congr_of_eventuallyEq he).congr_deriv ?_
  ring

/-- The average of the collision operator with the weight `B / ξ` is a derivative in the variable
`λ`. -/
lemma average_pitchAngleOperator (ν K : ℝ) {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax))
    (hg : ∀ᶠ l in 𝓝 l, DifferentiableAt ℝ g l) (hg' : DifferentiableAt ℝ (deriv g) l) :
    HasDerivAt (fun l => l * (∫ x, √(1 - l * B x) ∂σ) * deriv g l)
      ((∫ x, √(1 - l * B x) ∂σ) * (deriv g l + l * deriv (deriv g) l) -
        l * deriv g l * ∫ x, B x / (2 * √(1 - l * B x)) ∂σ) l ∧
    ∫ x, B x / √(1 - l * B x) *
      pitchAngleOperator ν (B x) (fun l => K * √(1 - l * B x) / B x + g l) l ∂σ =
        2 * ν * ((∫ x, √(1 - l * B x) ∂σ) * (deriv g l + l * deriv (deriv g) l) -
          l * deriv g l * (∫ x, B x / (2 * √(1 - l * B x)) ∂σ) - K / 2) := by
  refine ⟨(((hasDerivAt_id l).fun_mul (h.hasDerivAt_average hl)).fun_mul hg'.hasDerivAt).congr_deriv
    (by simp only [id]; ring), ?_⟩
  have hpos (x : α) : 0 < 1 - l * B x := (passing_pos hl).trans_le (h.one_sub_le hl.1.le x)
  have hpt (x : α) : B x / √(1 - l * B x) *
      pitchAngleOperator ν (B x) (fun l => K * √(1 - l * B x) / B x + g l) l =
        2 * ν * (√(1 - l * B x) * (deriv g l + l * deriv (deriv g) l) -
          B x / (2 * √(1 - l * B x)) * (l * deriv g l) - K / 2) := by
    have hBx := h.field_pos x
    have hsq (s : ℝ) (hs : 0 < 1 - s * B x) :
        HasDerivAt (fun l => √(1 - l * B x)) (-(B x / (2 * √(1 - s * B x)))) s := by
      have h3 : HasDerivAt (fun l => 1 - l * B x) (-(1 * B x)) s :=
        ((hasDerivAt_id s).mul_const (B x)).const_sub 1
      refine (h3.sqrt hs.ne').congr_deriv ?_
      ring
    have hnear : ∀ᶠ s in 𝓝 l, 0 < 1 - s * B x :=
      (by fun_prop : Continuous fun s => 1 - s * B x).continuousAt.eventually_const_lt (hpos x)
    have hflux : (fun s => s * √(1 - s * B x) *
        deriv (fun l => K * √(1 - l * B x) / B x + g l) s) =ᶠ[𝓝 l]
          fun s => s * √(1 - s * B x) * deriv g s - K / 2 * s := by
      filter_upwards [hg, hnear] with s hs hs0
      have h4 := ((((hsq s hs0).const_mul K).div_const (B x)).fun_add hs.hasDerivAt).deriv
      have h5 := Real.sqrt_pos.mpr hs0
      rw [h4]
      field_simp
      ring
    have h6 := (((hasDerivAt_id l).fun_mul (hsq l (hpos x))).fun_mul hg'.hasDerivAt).fun_sub
      ((hasDerivAt_id l).const_mul (K / 2))
    have h7 := Real.sqrt_pos.mpr (hpos x)
    simp only [id] at h6
    rw [pitchAngleOperator, hflux.deriv_eq, h6.deriv]
    generalize √(1 - l * B x) = r at h7 ⊢
    field_simp
    ring
  simp only [hpt]
  have i1 := (h.integrable_sqrt (σ := σ) hl.1.le).mul_const (deriv g l + l * deriv (deriv g) l)
  have i2 := (h.integrable_div_sqrt (σ := σ) hl).mul_const (l * deriv g l)
  rw [integral_const_mul, integral_sub (by exact i1.sub i2) (integrable_const _),
    integral_sub i1 i2, integral_mul_const, integral_mul_const, integral_const, probReal_univ,
    one_smul]
  ring

/-- The response tends to zero at the boundary of the trapped region. -/
lemma tendsto_passingResponse (k : ℝ) :
    Tendsto (passingResponse σ B Bmax k) (𝓝[<] (1 / Bmax)) (𝓝 0) := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  have h1 := (h.continuousOn_passingResponse (σ := σ) k (1 / Bmax) hc.le).tendsto
  rw [passingResponse_of_le le_rfl] at h1
  refine h1.mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsLT hc]
  exact nhdsWithin_mono _ fun l hl => hl.1.le

omit h [IsProbabilityMeasure σ] [MeasurableSpace α] in
/-- A function with derivative zero on an open interval that has a limit along a filter which
contains the interval is equal to this limit on the interval. -/
private lemma eq_of_hasDerivAt_zero_of_tendsto {f : ℝ → ℝ} {a b c l : ℝ} {F : Filter ℝ} [F.NeBot]
    (hf : ∀ l ∈ Ioo a b, HasDerivAt f 0 l) (hF : Ioo a b ∈ F) (hlim : Tendsto f F (𝓝 c))
    (hl : l ∈ Ioo a b) : f l = c := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [hF] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun l hl => (hf l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (hf l hl).deriv) hl hs

/-- The averaged kinetic equation is a total derivative in the variable `λ`. -/
private lemma hasDerivAt_averagedFlux (hν : ν ≠ 0) (hs : IsBounceAveragedSolution σ B Bmax ν K S g)
    {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    HasDerivAt (fun l => l * (∫ x, √(1 - l * B x) ∂σ) * deriv g l - (K - S / ν) / 2 * l) 0 l := by
  obtain ⟨h1, h2⟩ := h.average_pitchAngleOperator (σ := σ) ν K hl
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hl) hs.differentiableAt)
    (hs.differentiableAt_deriv l hl)
  have h3 := hs.average l hl
  rw [h2] at h3
  refine (h1.fun_sub ((hasDerivAt_id l).const_mul ((K - S / ν) / 2))).congr_deriv ?_
  field_simp
  field_simp at h3
  linarith

/-- The derivative of a solution of the averaged kinetic equation. The constant of integration is
zero, since the solution is regular at `λ = 0`. -/
private lemma deriv_eq_of_isBounceAveragedSolution (hν : ν ≠ 0)
    (hs : IsBounceAveragedSolution σ B Bmax ν K S g) {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) :
    deriv g l = (K - S / ν) / 2 * (∫ x, √(1 - l * B x) ∂σ)⁻¹ := by
  set M : ℝ → ℝ := fun l => ∫ x, √(1 - l * B x) ∂σ
  set k : ℝ := K - S / ν
  have hlim : Tendsto (fun s => s * M s * deriv g s - k / 2 * s) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s => s * deriv g s * M s) (𝓝[>] 0) (𝓝 0) := by
      have h3 := hs.regular.norm
      rw [norm_zero] at h3
      refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun s hs' => ?_) h3
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun x => Real.sqrt_nonneg _)]
      exact h.average_le_one (le_of_lt hs')
    have h3 : Tendsto (fun s : ℝ => k / 2 * s) (𝓝[>] 0) (𝓝 0) := by
      have hc' : Continuous fun s : ℝ => k / 2 * s := by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := h2.sub h3
    rw [sub_zero] at h4
    refine h4.congr fun s => ?_
    ring
  have h1 : l * M l * deriv g l - k / 2 * l = 0 :=
    eq_of_hasDerivAt_zero_of_tendsto (f := fun s => s * M s * deriv g s - k / 2 * s)
      (fun l hl => h.hasDerivAt_averagedFlux hν hs hl) (Ioo_mem_nhdsGT (hl.1.trans hl.2)) hlim hl
  have h2 : M l ≠ 0 := (h.average_pos hl).ne'
  have h3 : l * (M l * deriv g l - k / 2) = 0 := by linarith
  have h4 := (mul_eq_zero.mp h3).resolve_left hl.1.ne'
  have h5 : deriv g l = k / 2 * (M l)⁻¹ := by
    field_simp
    linarith
  exact h5

/-- The function `λ / ⟨√(1 - λ B)⟩` tends to zero for particles that move along the magnetic
field. -/
private lemma tendsto_mul_inv_average :
    Tendsto (fun l => l * (∫ x, √(1 - l * B x) ∂σ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  set M : ℝ → ℝ := fun l => ∫ x, √(1 - l * B x) ∂σ
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  have hl0 : (1 / Bmax) / 2 ∈ Ioo 0 (1 / Bmax) := ⟨by positivity, by linarith⟩
  have hm0 := h.average_pos (σ := σ) hl0
  have h1 : Tendsto (fun l : ℝ => l * (M (1 / Bmax / 2))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous fun l : ℝ => l * (M (1 / Bmax / 2))⁻¹ := by fun_prop
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT hl0.1] with l hl
  have h2 : M (1 / Bmax / 2) ≤ M l := by
    refine integral_mono (h.integrable_sqrt hl0.1.le) (h.integrable_sqrt hl.1.le) fun x => ?_
    refine Real.sqrt_le_sqrt ?_
    linarith [mul_le_mul_of_nonneg_right hl.2.le (h.field_pos x).le]
  rw [norm_mul, Real.norm_of_nonneg hl.1.le, norm_inv, Real.norm_of_nonneg (hm0.trans_le h2).le]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm0 h2) hl.1.le

/-- The response of the passing particles satisfies the averaged kinetic equation. -/
private lemma isBounceAveragedSolution_of_eq (hν : ν ≠ 0)
    (hs : ∀ l ∈ Ioo 0 (1 / Bmax), g l = passingResponse σ B Bmax (K - S / ν) l) :
    IsBounceAveragedSolution σ B Bmax ν K S g := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  set M : ℝ → ℝ := fun l => ∫ x, √(1 - l * B x) ∂σ
  set k : ℝ := K - S / ν with hk
  have hmem {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : ∀ᶠ s in 𝓝 l, s ∈ Ioo 0 (1 / Bmax) :=
    isOpen_Ioo.mem_nhds hl
  have hgd {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : HasDerivAt g (k / 2 * (M l)⁻¹) l :=
    (h.hasDerivAt_passingResponse (σ := σ) k hl).congr_of_eventuallyEq ((hmem hl).mono hs)
  have hM0 {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : M l ≠ 0 := (h.average_pos hl).ne'
  have hgde {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : deriv g =ᶠ[𝓝 l] fun l => k / 2 * (M l)⁻¹ :=
    (hmem hl).mono fun s hs' => (hgd hs').deriv
  have hdd {l : ℝ} (hl : l ∈ Ioo 0 (1 / Bmax)) : DifferentiableAt ℝ (deriv g) l :=
    (((h.hasDerivAt_average (σ := σ) hl).differentiableAt.inv (hM0 hl)).const_mul
      (k / 2)).congr_of_eventuallyEq (hgde hl)
  refine ⟨fun l hl => (hgd hl).differentiableAt, fun l hl => hdd hl, fun l hl => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.average_pitchAngleOperator (σ := σ) ν K hl
      ((hmem hl).mono fun s hs' => (hgd hs').differentiableAt) (hdd hl)
    rw [h2]
    have h3 : (fun l => l * M l * deriv g l) =ᶠ[𝓝 l] fun l => k / 2 * l := by
      filter_upwards [hmem hl] with s hs'
      rw [(hgd hs').deriv]
      have := hM0 hs'
      field_simp
    have h4 := h1.unique (((hasDerivAt_id l).const_mul (k / 2)).congr_of_eventuallyEq h3)
    rw [h4, hk]
    field_simp
    ring
  · have h1 := (h.tendsto_mul_inv_average (σ := σ)).const_mul (k / 2)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with l hl
    rw [(hgd hl).deriv]
    ring
  · refine (h.tendsto_passingResponse (σ := σ) k).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hc] with s hs'
    exact (hs s hs').symm

/-- The averaged kinetic equation has exactly one solution for the passing particles. -/
lemma isBounceAveragedSolution_iff (hν : ν ≠ 0) :
    IsBounceAveragedSolution σ B Bmax ν K S g ↔
      ∀ l ∈ Ioo 0 (1 / Bmax), g l = passingResponse σ B Bmax (K - S / ν) l := by
  refine ⟨fun hs l hl => ?_, h.isBounceAveragedSolution_of_eq hν⟩
  -- The difference from the explicit solution is constant and vanishes at the boundary.
  have hdiff (l : ℝ) (hl : l ∈ Ioo 0 (1 / Bmax)) :
      HasDerivAt (fun l => g l - passingResponse σ B Bmax (K - S / ν) l) 0 l := by
    refine ((hs.differentiableAt l hl).hasDerivAt.fun_sub
      (h.hasDerivAt_passingResponse (σ := σ) _ hl)).congr_deriv ?_
    rw [h.deriv_eq_of_isBounceAveragedSolution hν hs hl, sub_self]
  have h1 := hs.boundary.sub (h.tendsto_passingResponse (σ := σ) (K - S / ν))
  rw [sub_zero] at h1
  exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_of_tendsto
    (f := fun l => g l - passingResponse σ B Bmax (K - S / ν) l) hdiff
    (Ioo_mem_nhdsLT (hl.1.trans hl.2)) h1 hl)

/-!

## D. Moments of the distribution function

-/

/-- The integral of the response over the variable `λ`. -/
lemma integral_passingResponse (k : ℝ) : ∫ l in (0 : ℝ)..1 / Bmax, passingResponse σ B Bmax k l =
    -(k / 2) * ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ := by
  have hB : 0 < Bmax := h.max_pos (σ := σ)
  have hc : 0 < 1 / Bmax := by positivity
  have hcont : ContinuousOn (passingResponse σ B Bmax k) (Icc 0 (1 / Bmax)) :=
    (h.continuousOn_passingResponse k).mono Icc_subset_Ici_self
  have i1 : IntervalIntegrable (passingResponse σ B Bmax k) volume 0 (1 / Bmax) :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hc.le])
  have i2 : IntervalIntegrable (fun l => k / 2 * (l / ∫ x, √(1 - l * B x) ∂σ)) volume 0
      (1 / Bmax) := by
    simp only [div_eq_mul_inv _ (∫ x, _ ∂σ)]
    exact ((h.intervalIntegrable_inv_average (σ := σ)).continuousOn_mul
      continuousOn_id).const_mul _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le
    (f := fun l => l * passingResponse σ B Bmax k l) (continuousOn_id.mul hcont)
    (fun l hl => ((hasDerivAt_id l).fun_mul (h.hasDerivAt_passingResponse (σ := σ) k hl)))
    ((i1.add i2).congr_ae (Eventually.of_forall fun l => by
      simp only [id]
      ring))
  rw [passingResponse_of_le le_rfl, mul_zero, zero_mul, sub_zero] at h1
  have h2 : ∫ l in (0 : ℝ)..1 / Bmax, (1 * passingResponse σ B Bmax k l +
      id l * (k / 2 * (∫ x, √(1 - l * B x) ∂σ)⁻¹)) =
        ∫ l in (0 : ℝ)..1 / Bmax, (passingResponse σ B Bmax k l +
          k / 2 * (l / ∫ x, √(1 - l * B x) ∂σ)) := by
    congr 1
    funext l
    simp only [id]
    ring
  rw [h2, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at h1
  linarith

end IsSurfaceFieldStrength

/-- The distribution function `K ξ / b + σ g(λ)` as a function of the cosine `ξ` of the pitch angle
at a point with the field strength `b`, with the sign `σ` of `ξ` and the response `g` for the
constant `k`. -/
noncomputable def bananaDistribution (σ : Measure α) (B : α → ℝ) (Bmax K k b ξ : ℝ) : ℝ :=
  K * ξ / b + SignType.sign ξ * passingResponse σ B Bmax k ((1 - ξ ^ 2) / b)

/-- The moment `∫ ξ f₁ dξ` of the distribution function at a point with the field strength `b`. -/
noncomputable def pitchMoment (σ : Measure α) (B : α → ℝ) (Bmax K k b : ℝ) : ℝ :=
  ∫ ξ in (-1 : ℝ)..1, ξ * bananaDistribution σ B Bmax K k b ξ

namespace IsSurfaceFieldStrength

variable (h : IsSurfaceFieldStrength B Bmin Bmax)
include h

/-- The response has the same integral over all values `λ ≤ 1 / b` as over the passing particles. -/
private lemma integral_passingResponse_one_div (k : ℝ) {b : ℝ} (hb : 0 < b) (hbm : b ≤ Bmax) :
    ∫ l in (0 : ℝ)..1 / b, passingResponse σ B Bmax k l =
      ∫ l in (0 : ℝ)..1 / Bmax, passingResponse σ B Bmax k l := by
  have hB : 0 < Bmax := hb.trans_le hbm
  have hle : 1 / Bmax ≤ 1 / b := one_div_le_one_div_of_le hb hbm
  have hc : 0 < 1 / Bmax := by positivity
  have i3 {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
      IntervalIntegrable (passingResponse σ B Bmax k) volume a c :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hac]
      exact (h.continuousOn_passingResponse k).mono fun l hl => ha.trans hl.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i3 le_rfl hc.le) (i3 hc.le hle)]
  have h1 : ∫ l in (1 / Bmax)..1 / b, passingResponse σ B Bmax k l = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1 / Bmax) (b := 1 / b) (μ := volume)]
    refine intervalIntegral.integral_congr fun l hl => ?_
    rw [uIcc_of_le hle] at hl
    exact passingResponse_of_le hl.1
  rw [h1, add_zero]

omit h [IsProbabilityMeasure σ] [MeasurableSpace α] in
/-- The change of the variable from the cosine `ξ` of the pitch angle to `λ = (1 - ξ²) / b` in an
integral over `0 ≤ ξ ≤ 1`. -/
private lemma integral_comp_one_sub_sq_div {P : ℝ → ℝ} (hP : ContinuousOn P (Ici 0)) {b : ℝ}
    (hb : 0 < b) :
    ∫ ξ in (0 : ℝ)..1, ξ * P ((1 - ξ ^ 2) / b) = b / 2 * ∫ l in (0 : ℝ)..1 / b, P l := by
  have h1 := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := 1)
    (f := fun ξ : ℝ => (1 - ξ ^ 2) / b) (f' := fun ξ => -(2 * ξ) / b) (g := P)
    (by fun_prop) (fun ξ _ => by
      have h2 := ((hasDerivAt_pow 2 ξ).const_sub 1).div_const b
      simpa using h2.hasDerivWithinAt) (by fun_prop) (hP.mono (by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [uIcc_of_le zero_le_one] at hξ
      exact div_nonneg (by nlinarith [hξ.1, hξ.2]) hb.le))
  simp only [Function.comp_apply, one_pow, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at h1
  rw [intervalIntegral.integral_symm 0 (1 / b)] at h1
  rw [← neg_eq_iff_eq_neg.mpr h1, mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  field_simp

omit h [IsProbabilityMeasure σ] [MeasurableSpace α] in
/-- The integral of an even continuous function over `[-1, 1]` is twice the integral over
`[0, 1]`. -/
private lemma integral_neg_one_one_of_even {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hfe : ∀ ξ, f (-ξ) = f ξ) : ∫ ξ in (-1 : ℝ)..1, f ξ = 2 * ∫ ξ in (0 : ℝ)..1, f ξ := by
  have i1 : IntervalIntegrable f volume (-1) 0 := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (by norm_num)]
    exact hf.mono (Icc_subset_Icc_right zero_le_one))
  have i2 : IntervalIntegrable f volume 0 1 := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le zero_le_one]
    exact hf.mono (Icc_subset_Icc_left (by norm_num)))
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  simp only [hfe, neg_zero] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, ← h1]
  ring

/-- The moment `∫ ξ f₁ dξ` in terms of an integral over the passing particles. -/
lemma pitchMoment_eq (K k : ℝ) {b : ℝ} (hb : 0 < b) (hbm : b ≤ Bmax) :
    pitchMoment σ B Bmax K k b = 2 / 3 * (K / b) -
      b * (k / 2) * ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ := by
  set P := passingResponse σ B Bmax k with hP
  have hPc : ContinuousOn P (Ici 0) := h.continuousOn_passingResponse k
  -- The integrand is even.
  let f (ξ : ℝ) : ℝ := K / b * ξ ^ 2 + |ξ| * P ((1 - ξ ^ 2) / b)
  have hf (ξ : ℝ) : ξ * bananaDistribution σ B Bmax K k b ξ = f ξ := by
    have h1 : ξ * (SignType.sign ξ : ℝ) = |ξ| := by rw [mul_comm, sign_mul_self]
    simp only [bananaDistribution, f, ← hP]
    rw [mul_add, ← mul_assoc ξ (SignType.sign ξ : ℝ), h1]
    ring
  have hPc' : ContinuousOn (fun ξ : ℝ => P ((1 - ξ ^ 2) / b)) (Icc (-1) 1) :=
    hPc.comp (by fun_prop) fun ξ hξ => div_nonneg (by nlinarith [hξ.1, hξ.2]) hb.le
  have hfc : ContinuousOn f (Icc (-1) 1) :=
    (by fun_prop : Continuous fun ξ : ℝ => K / b * ξ ^ 2).continuousOn.add
      (continuous_abs.continuousOn.mul hPc')
  have hpos : ∫ ξ in (0 : ℝ)..1, f ξ = K / b * (1 / 3) + b / 2 * ∫ l in (0 : ℝ)..1 / Bmax, P l := by
    have h1 : ∫ ξ in (0 : ℝ)..1, f ξ =
        ∫ ξ in (0 : ℝ)..1, (K / b * ξ ^ 2 + ξ * P ((1 - ξ ^ 2) / b)) := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le zero_le_one] at hξ
      simp only [f]
      rw [abs_of_nonneg hξ.1]
    have hsub1 : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
    rw [h1, intervalIntegral.integral_add ((by fun_prop : Continuous fun ξ : ℝ =>
        K / b * ξ ^ 2).intervalIntegrable _ _) (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le zero_le_one]
          exact continuousOn_id.mul (hPc'.mono hsub1))),
      intervalIntegral.integral_const_mul, integral_comp_one_sub_sq_div hPc hb,
      h.integral_passingResponse_one_div k hb hbm, ← hP, integral_pow]
    norm_num
  rw [pitchMoment, intervalIntegral.integral_congr fun ξ _ => hf ξ,
    integral_neg_one_one_of_even hfc fun ξ => by simp only [f, abs_neg, neg_sq], hpos,
    h.integral_passingResponse]
  ring

/-- Powers of the field strength have an average. -/
lemma integrable_sq : Integrable (fun x => B x ^ 2) σ := by
  refine integrable_of_le _ (by have := h.measurable; fun_prop) (C := Bmax ^ 2) fun x => ?_
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (h.field_pos x).le (h.upper x) 2

/-- Inverse powers of the field strength have an average. -/
lemma integrable_inv_sq : Integrable (fun x => (B x ^ 2)⁻¹) σ := by
  refine integrable_of_le _ (by have := h.measurable; fun_prop) (C := (Bmin ^ 2)⁻¹) fun x => ?_
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (pow_pos h.pos 2) (pow_le_pow_left₀ h.pos.le (h.lower x) 2)

/-- The average of the squared field strength is positive. -/
lemma average_sq_pos : 0 < ∫ x, B x ^ 2 ∂σ := by
  have h1 := integral_mono (μ := σ) (integrable_const (Bmin ^ 2)) h.integrable_sq
    fun x => pow_le_pow_left₀ h.pos.le (h.lower x) 2
  simp only [integral_const, probReal_univ, one_smul] at h1
  exact (pow_pos h.pos 2).trans_le h1

/-- The surface average of `B ∫ ξ f₁ dξ` in terms of the effective fraction of trapped
particles. -/
lemma average_mul_pitchMoment (K k : ℝ) :
    ∫ x, B x * pitchMoment σ B Bmax K k (B x) ∂σ =
      2 / 3 * (K - (1 - effectiveTrappedFraction σ B Bmax) * k) := by
  rw [effectiveTrappedFraction]
  set Q : ℝ := ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ with hQ
  have he (x : α) : B x * pitchMoment σ B Bmax K k (B x) = 2 / 3 * K -
      B x ^ 2 * (k / 2 * Q) := by
    have := (h.field_pos x).ne'
    rw [h.pitchMoment_eq K k (h.field_pos x) (h.upper x), ← hQ]
    field_simp
  simp only [he]
  rw [integral_sub (integrable_const _) (h.integrable_sq.mul_const _),
    integral_mul_const (k / 2 * Q),
    integral_const, probReal_univ, one_smul]
  ring

/-- The surface average of `B⁻¹ ∫ ξ f₁ dξ` in terms of the effective fraction of trapped
particles. -/
lemma average_pitchMoment_div (K k : ℝ) :
    ∫ x, pitchMoment σ B Bmax K k (B x) / B x ∂σ =
      2 / 3 * (K * (∫ x, (B x ^ 2)⁻¹ ∂σ) -
        (1 - effectiveTrappedFraction σ B Bmax) * k / ∫ x, B x ^ 2 ∂σ) := by
  rw [effectiveTrappedFraction]
  set Q : ℝ := ∫ l in (0 : ℝ)..1 / Bmax, l / ∫ x, √(1 - l * B x) ∂σ with hQ
  have he (x : α) : pitchMoment σ B Bmax K k (B x) / B x = 2 / 3 * K * (B x ^ 2)⁻¹ -
      k / 2 * Q := by
    have := (h.field_pos x).ne'
    rw [h.pitchMoment_eq K k (h.field_pos x) (h.upper x), ← hQ]
    field_simp
  have h2 := (h.average_sq_pos (σ := σ)).ne'
  simp only [he]
  rw [integral_sub (h.integrable_inv_sq.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  field_simp
  ring

end IsSurfaceFieldStrength

/-- The moment `∫ ξ f₁ dξ` of the distribution function `K ξ / b + σ g(λ)` at a point with the field
strength `b`, where `g` is a function for the passing particles, `λ B_max < 1`, and trapped
particles do not have the second term. -/
noncomputable def passingMoment (Bmax K b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ ξ in (-1 : ℝ)..1, ξ * (K * ξ / b + SignType.sign ξ *
    (if (1 - ξ ^ 2) / b < 1 / Bmax then g ((1 - ξ ^ 2) / b) else 0))

/-- The moment of a solution of the averaged equation. -/
lemma IsBounceAveragedSolution.passingMoment_eq (h : IsSurfaceFieldStrength B Bmin Bmax)
    (hν : ν ≠ 0) (hg : IsBounceAveragedSolution σ B Bmax ν K S g) {b : ℝ} (hb : 0 < b) :
    passingMoment Bmax K b g = pitchMoment σ B Bmax K (K - S / ν) b := by
  have hs := (h.isBounceAveragedSolution_iff hν).mp hg
  rw [passingMoment, pitchMoment]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ ξ : ℝ, ξ ≠ 1 := by simp [ae_iff]
  filter_upwards [h1] with ξ hξ1 hξ
  rw [uIoc_of_le (by norm_num)] at hξ
  have h2 : 0 < (1 - ξ ^ 2) / b := by
    have h3 : ξ < 1 := lt_of_le_of_ne hξ.2 hξ1
    exact div_pos (by nlinarith [hξ.1]) hb
  rw [bananaDistribution]
  split_ifs with h3
  · rw [hs _ ⟨h2, h3⟩]
  · rw [passingResponse_of_le (not_lt.mp h3)]

/-- The friction of pitch-angle scattering. The operator `(ν / 2) ∂/∂ξ (1 - ξ²) ∂/∂ξ` changes the
moment `∫ ξ f dξ` at the rate `-ν`. -/
lemma integral_mul_pitchAngleScattering (ν : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ ξ in (-1 : ℝ)..1, ξ * (ν / 2 * deriv (fun ξ => (1 - ξ ^ 2) * deriv f ξ) ξ) =
      -ν * ∫ ξ in (-1 : ℝ)..1, ξ * f ξ := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hd (ξ : ℝ) : HasDerivAt f (deriv f ξ) ξ :=
    (hf.differentiable two_ne_zero ξ).hasDerivAt
  have hP : ContDiff ℝ 1 fun ξ => (1 - ξ ^ 2) * deriv f ξ := by fun_prop
  have hPd (ξ : ℝ) := (hP.differentiable one_ne_zero ξ).hasDerivAt
  have hP' : Continuous (deriv fun ξ => (1 - ξ ^ 2) * deriv f ξ) := hP.continuous_deriv le_rfl
  have hsq (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => (1 - ξ ^ 2) / 2) (-ξ) ξ := by
    have h1 := ((hasDerivAt_pow 2 ξ).const_sub 1).div_const 2
    refine h1.congr_deriv ?_
    norm_num
    ring
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := fun ξ => ξ) (u' := fun _ => 1) (fun ξ _ => hasDerivAt_id ξ) (fun ξ _ => hPd ξ)
    (continuous_const.intervalIntegrable _ _) (hP'.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := fun ξ => (1 - ξ ^ 2) / 2) (u' := fun ξ => -ξ) (fun ξ _ => hsq ξ) (fun ξ _ => hd ξ)
    ((by fun_prop : Continuous fun ξ : ℝ => -ξ).intervalIntegrable _ _)
    (hf1.continuous.intervalIntegrable _ _)
  have h3 : ∫ ξ in (-1 : ℝ)..1, ξ * (ν / 2 * deriv (fun ξ => (1 - ξ ^ 2) * deriv f ξ) ξ) =
      ν / 2 * ∫ ξ in (-1 : ℝ)..1, ξ * deriv (fun ξ => (1 - ξ ^ 2) * deriv f ξ) ξ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext ξ
    ring
  have h4 : ∫ ξ in (-1 : ℝ)..1, 1 * ((1 - ξ ^ 2) * deriv f ξ) =
      2 * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) / 2 * deriv f ξ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext ξ
    ring
  have h5 : ∫ ξ in (-1 : ℝ)..1, -ξ * f ξ = -∫ ξ in (-1 : ℝ)..1, ξ * f ξ := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext ξ
    ring
  rw [h3, h1, h4, h2, h5]
  ring

end Plasma
