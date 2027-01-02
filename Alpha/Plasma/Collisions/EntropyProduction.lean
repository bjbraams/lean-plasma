/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.LandauOperator
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.Prod
/-!

# Entropy production by Coulomb collisions

Coulomb collisions between two species do not decrease the entropy.

## i. Overview

The weak form of the Landau operator for two species, tested with functions `h_a` and `h_b`, is
symmetric in the two particles. If the distribution functions `f_a` and `f_b` are positive, then
`∫ h_a C_ab dv + ∫ h_b C_ba dv = -κ ∬ f_a(v) f_b(v') (D h) ⬝ U(v - v') (D log f) dv dv'`,
where `D h = ∇h_a(v) / m_a - ∇h_b(v') / m_b` and `U` is the Landau tensor. The test function
`1 + log f` gives the rate of change of `∫ f log f dv`. Since `U` is positive semidefinite, this
rate is not positive, and the entropy of the two species does not decrease.

The identities need convergence of the integrals. This holds for admissible distribution functions,
which are positive and continuously differentiable, decay faster than any power of the speed, and
have a logarithmic gradient of at most polynomial growth. Maxwellians are admissible.

For functions that have zeros the weighted derivative `f ∇log f = ∇f` is used in the flux. At a zero
of a nonnegative function its gradient vanishes, so that the flux vanishes as well.

The last section justifies the differentiation of `∫ f log f dv` with respect to time when the
derivative of the integrand has an integrable bound.

## ii. Key results

- `Plasma.collisionDifference` : The difference `∇h_a(v) / m_a - ∇h_b(v') / m_b`.
- `Plasma.landauCollisionRate_add_swap` : The symmetric weak form for two species.
- `Plasma.sum_landauCollisionRate` : The symmetric weak form for any number of species.
- `Plasma.IsAdmissibleDensity` : The class of distribution functions.
- `ClassicalMechanics.ChargedParticle.isAdmissibleDensity_maxwellian` : Maxwellians are admissible.
- `Plasma.entropyProduction_nonneg` : The entropy production is not negative.
- `Plasma.landauCollisionRate_log` : Collisions decrease `∫ f log f dv`.
- `Plasma.hasDerivAt_integral_mul_log` : The derivative of `∫ f log f dv` with respect to time.

## iii. Table of contents

- A. The symmetric weak form
- B. Admissible distribution functions
- C. The entropy production
- D. Differentiation with respect to time

## iv. References

* C. Villani, A review of mathematical topics in collisional kinetic theory.
  [ref: villani_2002]
* L. Landau, Kinetic equation for the Coulomb effect. [ref: landau_1936]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Filter Topology

variable (a b : ChargedParticle) (κ : ℝ) {fa fb : EuclideanSpace ℝ (Fin 3) → ℝ}

/-!

## A. The symmetric weak form

-/

/-- The difference of the gradients per unit mass of `ha` at `v` and of `hb` at `v'`. -/
noncomputable def collisionDifference (ha hb : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v v' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / a.mass) • gradient ha v - (1 / b.mass) • gradient hb v'

/-- The difference changes sign when the particles are interchanged. -/
lemma collisionDifference_swap (ha hb : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v v' : EuclideanSpace ℝ (Fin 3)) :
    collisionDifference b a hb ha v' v = -collisionDifference a b ha hb v v' := by
  rw [collisionDifference, collisionDifference, neg_sub]

/-- The gradient of the logarithm of a function. -/
lemma gradient_log {f : EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f v) (h0 : f v ≠ 0) :
    gradient (fun v => Real.log (f v)) v = (f v)⁻¹ • gradient f v := by
  rw [gradient, fderiv.log hf h0, map_smulₛₗ]
  rfl

/-- For distribution functions without zeros the flux contains the difference of the logarithmic
gradients. -/
lemma landauFlux_eq_smul {v v' : EuclideanSpace ℝ (Fin 3)} (ha : DifferentiableAt ℝ fa v)
    (hb : DifferentiableAt ℝ fb v') (ha0 : fa v ≠ 0) (hb0 : fb v' ≠ 0) :
    landauFlux a b fa fb v v' = (fa v * fb v') • landauTensor (v - v')
      (collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) v v') := by
  rw [landauFlux, collisionDifference, gradient_log ha ha0, gradient_log hb hb0, ← map_smul]
  congr 1
  rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-- If a nonnegative distribution function vanishes at the velocity of one particle, then the flux
vanishes. -/
lemma landauFlux_eq_zero (hfa : ∀ v, 0 ≤ fa v) {v : EuclideanSpace ℝ (Fin 3)} (h0 : fa v = 0)
    (v' : EuclideanSpace ℝ (Fin 3)) : landauFlux a b fa fb v v' = 0 := by
  have hmin : IsLocalMin fa v := Eventually.of_forall fun w => h0.trans_le (hfa w)
  have hg : gradient fa v = 0 := by
    rw [gradient, hmin.fderiv_eq_zero, map_zero]
  rw [landauFlux, hg, h0, smul_zero, zero_div, zero_smul, sub_zero, map_zero]

/-- The weak form for two species with the test functions `ha` and `hb`. It holds for distribution
functions with or without zeros. -/
lemma landauCollisionRate_add_swap {ha hb : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪(1 / a.mass) • gradient ha p.1, landauFlux a b fa fb p.1 p.2⟫_ℝ)
    (h₂ : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪(1 / b.mass) • gradient hb p.2, landauFlux a b fa fb p.1 p.2⟫_ℝ) :
    landauCollisionRate a b κ fa fb ha + landauCollisionRate b a κ fb fa hb =
      -κ * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ⟪collisionDifference a b ha hb p.1 p.2, landauFlux a b fa fb p.1 p.2⟫_ℝ := by
  have hs : ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      ⟪(1 / b.mass) • gradient hb p.1, landauFlux b a fb fa p.1 p.2⟫_ℝ =
      -∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ⟪(1 / b.mass) • gradient hb p.2, landauFlux a b fa fb p.1 p.2⟫_ℝ := by
    refine (integral_prod_swap (μ := volume) (ν := volume) _).symm.trans ?_
    simp only [Prod.fst_swap, Prod.snd_swap, landauFlux_swap a b fa fb, inner_neg_right,
      integral_neg]
    rfl
  rw [landauCollisionRate, landauCollisionRate, hs]
  simp only [collisionDifference, inner_sub_left]
  rw [integral_sub h₁ h₂]
  ring

/-- The weak form for a finite family of species with symmetric coefficients `κ a b`. The total rate
is half the sum over all ordered pairs. -/
lemma sum_landauCollisionRate {ι : Type*} [Fintype ι] (s : ι → ChargedParticle) {κ : ι → ι → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) {f h : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : ∀ a b, Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪(1 / (s a).mass) • gradient (h a) p.1, landauFlux (s a) (s b) (f a) (f b) p.1 p.2⟫_ℝ)
    (h₂ : ∀ a b, Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪(1 / (s b).mass) • gradient (h b) p.2, landauFlux (s a) (s b) (f a) (f b) p.1 p.2⟫_ℝ) :
    ∑ a, ∑ b, landauCollisionRate (s a) (s b) (κ a b) (f a) (f b) (h a) =
      -(1 / 2) * ∑ a, ∑ b, κ a b *
        ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          ⟪collisionDifference (s a) (s b) (h a) (h b) p.1 p.2,
            landauFlux (s a) (s b) (f a) (f b) p.1 p.2⟫_ℝ := by
  set r := fun a b => landauCollisionRate (s a) (s b) (κ a b) (f a) (f b) (h a) with hr
  have hsum : ∑ a, ∑ b, (r a b + r b a) = 2 * ∑ a, ∑ b, r a b := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => r b a)]
    ring
  have hpair (a b : ι) := landauCollisionRate_add_swap (s a) (s b) (κ a b) (h₁ a b) (h₂ a b)
  have h3 : ∑ a, ∑ b, (r a b + r b a) = ∑ a, ∑ b, -κ a b *
      ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ⟪collisionDifference (s a) (s b) (h a) (h b) p.1 p.2,
          landauFlux (s a) (s b) (f a) (f b) p.1 p.2⟫_ℝ :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [← hpair a b]
      simp only [hr, hκ b a]
  simp only [neg_mul, Finset.sum_neg_distrib] at h3
  rw [hsum] at h3
  linarith

/-!

## B. Admissible distribution functions

-/

/-- A positive and continuously differentiable distribution function that decays faster than any
power of the speed, with a logarithmic gradient of at most polynomial growth. -/
structure IsAdmissibleDensity (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The distribution function is positive. -/
  pos : ∀ v, 0 < f v
  /-- The distribution function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 f
  /-- The distribution function decays faster than any power of the speed. -/
  decay : ∀ k : ℕ, ∃ C : ℝ, ∀ v, (1 + ‖v‖) ^ k * f v ≤ C
  /-- The logarithmic gradient has at most polynomial growth. -/
  growth : ∃ (k : ℕ) (C : ℝ), ∀ v, ‖gradient (fun v => Real.log (f v)) v‖ ≤ C * (1 + ‖v‖) ^ k

/-- The logarithm of an admissible distribution function is continuously differentiable. -/
lemma IsAdmissibleDensity.contDiff_log {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsAdmissibleDensity f) : ContDiff ℝ 1 fun v => Real.log (f v) :=
  hf.contDiff.log fun v => (hf.pos v).ne'

/-- The kernel that bounds the integrands of the weak form is integrable. -/
private lemma integrable_bracket_kernel :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖p.1‖) ^ (-(4 : ℝ)) * (1 + ‖p.2‖) ^ (-(4 : ℝ)) * ‖p.1 - p.2‖⁻¹ := by
  set w : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => (1 + ‖v‖) ^ (-(4 : ℝ)) with hw
  have hwi : Integrable w := integrable_one_add_norm (by simp; norm_num)
  have hw0 (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ w v := by positivity
  have hw1 (v : EuclideanSpace ℝ (Fin 3)) : w v ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) (by norm_num)
  set k : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.ball 0 1).indicator fun g => ‖g‖⁻¹ with hk
  have hki : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_norm_inv (by simp) volume 1)
  have hk0 (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ k v :=
    Set.indicator_nonneg (fun _ _ => by positivity) v
  have hshear : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      w p.1 * k (p.1 - p.2) := by
    have hmp := measurePreserving_prod_sub (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    refine (hmp.integrable_comp_of_integrable (hwi.mul_prod hki)).congr
      (Eventually.of_forall fun p => ?_)
    have hsym : k (p.2 - p.1) = k (p.1 - p.2) := by
      simp only [hk, Set.indicator, Metric.mem_ball, dist_zero_right, norm_sub_rev p.2 p.1]
    simp only [Function.comp_apply, hsym]
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        w p.1 * w p.2 * ‖p.1 - p.2‖⁻¹) (volume.prod volume) := by
    have h1 : Measurable w := by fun_prop
    exact (((h1.comp measurable_fst).mul (h1.comp measurable_snd)).mul
      (measurable_fst.sub measurable_snd).norm.inv).aestronglyMeasurable
  refine ((hwi.mul_prod hwi).add hshear).mono' hmeas (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  by_cases hp : p.1 - p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  · have h1 : k (p.1 - p.2) = ‖p.1 - p.2‖⁻¹ := Set.indicator_of_mem hp _
    rw [h1]
    have h2 : w p.1 * w p.2 * ‖p.1 - p.2‖⁻¹ ≤ w p.1 * ‖p.1 - p.2‖⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw0 _) (hw1 _)) (by positivity)
    linarith [mul_nonneg (hw0 p.1) (hw0 p.2)]
  · have h1 : ‖p.1 - p.2‖⁻¹ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hp
      exact inv_le_one_of_one_le₀ hp
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw0 p.1) (hw0 p.2))
    linarith [mul_nonneg (hw0 p.1) (hk0 (p.1 - p.2))]

/-- The difference of the logarithmic gradients has at most polynomial growth. -/
private lemma norm_collisionDifference_log_le {ka kb : ℕ} {Ca Cb : ℝ}
    (hCa : ∀ v, ‖gradient (fun v => Real.log (fa v)) v‖ ≤ Ca * (1 + ‖v‖) ^ ka)
    (hCb : ∀ v, ‖gradient (fun v => Real.log (fb v)) v‖ ≤ Cb * (1 + ‖v‖) ^ kb)
    (v v' : EuclideanSpace ℝ (Fin 3)) :
    ‖collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) v v'‖ ≤
      (Ca / a.mass + Cb / b.mass) * ((1 + ‖v‖) ^ (ka + kb) * (1 + ‖v'‖) ^ (ka + kb)) := by
  have hone (v : EuclideanSpace ℝ (Fin 3)) : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hCa0 : 0 ≤ Ca := by simpa using (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := by simpa using (norm_nonneg _).trans (hCb 0)
  have hma := a.mass_pos
  have hmb := b.mass_pos
  have h1 : (1 + ‖v‖) ^ ka ≤ (1 + ‖v‖) ^ (ka + kb) * (1 + ‖v'‖) ^ (ka + kb) :=
    (pow_le_pow_right₀ (hone _) (Nat.le_add_right _ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hone _)))
  have h2 : (1 + ‖v'‖) ^ kb ≤ (1 + ‖v‖) ^ (ka + kb) * (1 + ‖v'‖) ^ (ka + kb) :=
    (pow_le_pow_right₀ (hone _) (Nat.le_add_left _ _)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hone _)))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
    (by positivity), add_mul]
  refine add_le_add ?_ ?_
  · rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    gcongr
    exact (hCa _).trans (by gcongr)
  · rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    gcongr
    exact (hCb _).trans (by gcongr)

/-- For distribution functions whose logarithmic gradients have at most polynomial growth, the flux
is bounded by the kernel `1 / |v - v'|`, the distribution functions and a power of the speeds. -/
private lemma norm_landauFlux_le (ha : IsAdmissibleDensity fa) (hb : IsAdmissibleDensity fb)
    {m : ℕ} {D : ℝ} {v v' : EuclideanSpace ℝ (Fin 3)}
    (hD : ‖collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) v v'‖ ≤
      D * ((1 + ‖v‖) ^ m * (1 + ‖v'‖) ^ m)) :
    ‖landauFlux a b fa fb v v'‖ ≤ D * ‖v - v'‖⁻¹ *
      (((1 + ‖v‖) ^ m * fa v) * ((1 + ‖v'‖) ^ m * fb v')) := by
  have hpa := ha.pos v
  have hpb := hb.pos v'
  rw [landauFlux_eq_smul a b (ha.contDiff.differentiable one_ne_zero _)
    (hb.contDiff.differentiable one_ne_zero _) hpa.ne' hpb.ne', norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hU := (landauTensor (v - v')).le_of_opNorm_le (norm_landauTensor_le (v - v'))
    (collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) v v')
  calc _ ≤ fa v * fb v' * (‖v - v'‖⁻¹ * (D * ((1 + ‖v‖) ^ m * (1 + ‖v'‖) ^ m))) := by
        gcongr
        exact hU.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    _ = _ := by ring

/-- The flux is a measurable function of the two velocities. -/
private lemma measurable_landauFlux (hfa : ContDiff ℝ 1 fa) (hfb : ContDiff ℝ 1 fb) :
    Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      landauFlux a b fa fb p.1 p.2 := by
  have h1 := (hfa.continuous_gradient one_ne_zero).measurable
  have h2 := (hfb.continuous_gradient one_ne_zero).measurable
  have h3 := hfa.continuous.measurable
  have h4 := hfb.continuous.measurable
  simp only [landauFlux, landauTensor_apply]
  fun_prop

/-- A bound with the power `k + m + 4` of the speed is an integrable bound with the power
`k + m`. -/
private lemma one_add_norm_pow_mul_le {f : EuclideanSpace ℝ (Fin 3) → ℝ} {M : ℝ} {k m : ℕ}
    (hM : ∀ v, (1 + ‖v‖) ^ (k + m + 4) * f v ≤ M) (v : EuclideanSpace ℝ (Fin 3)) :
    (1 + ‖v‖) ^ k * (1 + ‖v‖) ^ m * f v ≤ M * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
  have h0 : 0 < 1 + ‖v‖ := by positivity
  have h4 : (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg h0.le]
    norm_cast
  rw [h4, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (hM v)
  rw [pow_add, pow_add]
  ring

/-- The integrand of the weak form is integrable for admissible distribution functions and a factor
of at most polynomial growth. -/
lemma integrable_inner_landauFlux (ha : IsAdmissibleDensity fa) (hb : IsAdmissibleDensity fb)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hx : Measurable x) {C : ℝ} {k : ℕ}
    (hxC : ∀ p, ‖x p‖ ≤ C * ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k)) :
    Integrable fun p => ⟪x p, landauFlux a b fa fb p.1 p.2⟫_ℝ := by
  obtain ⟨ka, Ca, hCa⟩ := ha.growth
  obtain ⟨kb, Cb, hCb⟩ := hb.growth
  set m := ka + kb
  set D := Ca / a.mass + Cb / b.mass
  have hdiff (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ‖collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) p.1 p.2‖ ≤
        D * ((1 + ‖p.1‖) ^ m * (1 + ‖p.2‖) ^ m) :=
    norm_collisionDifference_log_le a b hCa hCb p.1 p.2
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hxC 0)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hdiff 0)
  obtain ⟨Ma, hMa⟩ := ha.decay (k + m + 4)
  obtain ⟨Mb, hMb⟩ := hb.decay (k + m + 4)
  refine (integrable_bracket_kernel.const_mul (C * D * (Ma * Mb))).mono'
    (Measurable.inner (𝕜 := ℝ) hx (measurable_landauFlux a b ha.contDiff
      hb.contDiff)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  have hpa := ha.pos p.1
  have hpb := hb.pos p.2
  have hMa0 := (by positivity : 0 ≤ (1 + ‖p.1‖) ^ k * (1 + ‖p.1‖) ^ m * fa p.1).trans
    (one_add_norm_pow_mul_le hMa _)
  calc ‖x p‖ * ‖landauFlux a b fa fb p.1 p.2‖
      ≤ C * ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k) * (D * ‖p.1 - p.2‖⁻¹ *
          (((1 + ‖p.1‖) ^ m * fa p.1) * ((1 + ‖p.2‖) ^ m * fb p.2))) :=
        mul_le_mul (hxC p) (norm_landauFlux_le a b ha hb (hdiff p)) (norm_nonneg _)
          (by positivity)
    _ = C * D * ‖p.1 - p.2‖⁻¹ * (((1 + ‖p.1‖) ^ k * (1 + ‖p.1‖) ^ m * fa p.1) *
          ((1 + ‖p.2‖) ^ k * (1 + ‖p.2‖) ^ m * fb p.2)) := by ring
    _ ≤ C * D * ‖p.1 - p.2‖⁻¹ * ((Ma * (1 + ‖p.1‖) ^ (-(4 : ℝ))) *
          (Mb * (1 + ‖p.2‖) ^ (-(4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (one_add_norm_pow_mul_le hMa _)
          (one_add_norm_pow_mul_le hMb _) (by positivity) hMa0) (by positivity)
    _ = C * D * (Ma * Mb) * ((1 + ‖p.1‖) ^ (-(4 : ℝ)) * (1 + ‖p.2‖) ^ (-(4 : ℝ)) *
          ‖p.1 - p.2‖⁻¹) := by ring

/-- The logarithmic gradient of a Maxwellian is a linear function of the velocity. -/
lemma _root_.ClassicalMechanics.ChargedParticle.gradient_log_maxwellian (s : ChargedParticle)
    (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) {n : ℝ} (hn : 0 < n) (u v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v => Real.log (maxwellian s.mass kB T n u v)) v =
      (-(s.mass / (kB * T))) • (v - u) := by
  have hv := thermalSpeed_pos s.mass_pos kB T hT
  have hlog : (fun v => Real.log (maxwellian s.mass kB T n u v)) = fun v => Real.log
      (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3) -
        ‖v - u‖ ^ 2 / thermalSpeed s.mass kB T ^ 2 := by
    funext v
    rw [maxwellian, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      ← sub_eq_add_neg]
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  rw [hlog]
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v - u‖ ^ 2)
      (2 • (innerSL ℝ (v - u))) v := by
    have h2 := (hasStrictFDerivAt_norm_sq (v - u)).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const u)
    exact h2
  refine ((h1.mul_const (thermalSpeed s.mass kB T ^ 2)⁻¹).const_sub
    (Real.log (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3))).congr_fderiv ?_
  ext w
  have hk := kB.val_pos
  have hm := s.mass_pos
  simp only [thermalSpeed_sq s.mass_pos kB T, neg_apply, smul_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- A Gaussian function decays faster than any power, with an explicit bound. -/
private lemma one_add_pow_mul_exp_neg_sq_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (k : ℕ) :
    (1 + s) ^ k * Real.exp (-(s ^ 2 / a ^ 2)) ≤ Real.exp (a ^ 2 / 4 + 1) * k.factorial := by
  have h1 : (1 + s) ^ k ≤ k.factorial * Real.exp (1 + s) := by
    have := Real.pow_div_factorial_le_exp (1 + s) (by positivity) k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : Real.exp (1 + s) * Real.exp (-(s ^ 2 / a ^ 2)) ≤ Real.exp (a ^ 2 / 4 + 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (s / a - a / 2) ^ 2 = s ^ 2 / a ^ 2 - s + a ^ 2 / 4 := by
      field_simp
      ring
    linarith [sq_nonneg (s / a - a / 2)]
  calc (1 + s) ^ k * Real.exp (-(s ^ 2 / a ^ 2))
      ≤ k.factorial * Real.exp (1 + s) * Real.exp (-(s ^ 2 / a ^ 2)) := by gcongr
    _ = (Real.exp (1 + s) * Real.exp (-(s ^ 2 / a ^ 2))) * k.factorial := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- A Maxwellian with positive density and temperature is admissible. -/
lemma _root_.ClassicalMechanics.ChargedParticle.isAdmissibleDensity_maxwellian
    (s : ChargedParticle) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) {n : ℝ} (hn : 0 < n) (u : EuclideanSpace ℝ (Fin 3)) :
    IsAdmissibleDensity (maxwellian s.mass kB T n u) where
  pos v := by
    have hv := thermalSpeed_pos s.mass_pos kB T hT
    rw [maxwellian]
    positivity
  contDiff := by
    have h : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) => ‖v - u‖ ^ 2 :=
      (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact contDiff_const.mul (h.div_const _).neg.exp
  decay k := by
    set a := thermalSpeed s.mass kB T with ha
    have hv : 0 < a := thermalSpeed_pos s.mass_pos kB T hT
    refine ⟨(1 + ‖u‖) ^ k * (n / (√Real.pi * a) ^ 3 * (Real.exp (a ^ 2 / 4 + 1) * k.factorial)),
      fun v => ?_⟩
    have h1 : 1 + ‖v‖ ≤ (1 + ‖u‖) * (1 + ‖v - u‖) := by
      have := norm_add_le (v - u) u
      rw [sub_add_cancel] at this
      nlinarith [norm_nonneg u, norm_nonneg (v - u)]
    rw [maxwellian, ← ha]
    calc (1 + ‖v‖) ^ k * (n / (√Real.pi * a) ^ 3 * Real.exp (-(‖v - u‖ ^ 2 / a ^ 2)))
        ≤ ((1 + ‖u‖) * (1 + ‖v - u‖)) ^ k *
            (n / (√Real.pi * a) ^ 3 * Real.exp (-(‖v - u‖ ^ 2 / a ^ 2))) := by gcongr
      _ = (1 + ‖u‖) ^ k * (n / (√Real.pi * a) ^ 3 *
            ((1 + ‖v - u‖) ^ k * Real.exp (-(‖v - u‖ ^ 2 / a ^ 2)))) := by
          rw [mul_pow]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (one_add_pow_mul_exp_neg_sq_le hv (norm_nonneg _) k) (by positivity)) (by positivity)
  growth := by
    have hk := kB.val_pos
    have hm := s.mass_pos
    refine ⟨1, s.mass / (kB * T) * (1 + ‖u‖), fun v => ?_⟩
    rw [s.gradient_log_maxwellian kB hT hn, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity), pow_one, mul_assoc]
    gcongr
    nlinarith [norm_sub_le v u, norm_nonneg u, norm_nonneg v]

/-!

## C. The entropy production

-/

/-- The rate at which collisions of species `a` with species `b` produce entropy in the two species
together, in units of the Boltzmann constant. -/
noncomputable def entropyProduction (fa fb : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  κ * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), fa p.1 * fb p.2 *
    ⟪collisionDifference a b (fun v => Real.log (fa v)) (fun v => Real.log (fb v)) p.1 p.2,
      landauTensor (p.1 - p.2) (collisionDifference a b (fun v => Real.log (fa v))
        (fun v => Real.log (fb v)) p.1 p.2)⟫_ℝ

/-- The entropy production is not negative. -/
lemma entropyProduction_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ha : ∀ v, 0 ≤ fa v) (hb : ∀ v, 0 ≤ fb v) :
    0 ≤ entropyProduction a b κ fa fb :=
  mul_nonneg hκ (integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (ha _) (hb _)) (inner_landauTensor_nonneg _ _))

/-- The gradient of `1 + log f` is that of `log f`. -/
private lemma gradient_one_add_log (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    gradient (fun v => 1 + Real.log (f v)) = gradient fun v => Real.log (f v) := by
  funext v
  rw [gradient, gradient, fderiv_const_add]

/-- Tested with the logarithms of the admissible distribution functions, the Landau operator gives
minus the entropy production. Collisions therefore decrease the sum of the integrals of
`f log f`. -/
lemma landauCollisionRate_log (ha : IsAdmissibleDensity fa) (hb : IsAdmissibleDensity fb) :
    landauCollisionRate a b κ fa fb (fun v => 1 + Real.log (fa v)) +
      landauCollisionRate b a κ fb fa (fun v => 1 + Real.log (fb v)) =
        -entropyProduction a b κ fa fb := by
  obtain ⟨ka, Ca, hCa⟩ := ha.growth
  obtain ⟨kb, Cb, hCb⟩ := hb.growth
  have hone (v : EuclideanSpace ℝ (Fin 3)) : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hga := (ha.contDiff_log.continuous_gradient one_ne_zero).measurable
  have hgb := (hb.contDiff_log.continuous_gradient one_ne_zero).measurable
  have hma := a.mass_pos
  have hmb := b.mass_pos
  have hbound {C : ℝ} {k : ℕ} (m : ℝ) (hm : 0 < m) {x : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
      (hr : 1 ≤ r) (hs : 1 ≤ s) (h : ‖x‖ ≤ C * r ^ k) :
      ‖(1 / m) • x‖ ≤ C / m * (r ^ k * s ^ k) := by
    have hC : 0 ≤ C * r ^ k := (norm_nonneg _).trans h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    gcongr
    calc ‖x‖ ≤ C * r ^ k := h
      _ ≤ C * r ^ k * s ^ k := le_mul_of_one_le_right hC (one_le_pow₀ hs)
      _ = C * (r ^ k * s ^ k) := by ring
  rw [landauCollisionRate_add_swap a b κ, entropyProduction, ← neg_mul]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [landauFlux_eq_smul a b (ha.contDiff.differentiable one_ne_zero _)
      (hb.contDiff.differentiable one_ne_zero _) (ha.pos _).ne' (hb.pos _).ne',
      real_inner_smul_right]
    simp only [collisionDifference, gradient_one_add_log]
  · refine integrable_inner_landauFlux a b ha hb (C := Ca / a.mass) (k := ka) ?_ fun p => ?_
    · rw [gradient_one_add_log]
      fun_prop
    · rw [gradient_one_add_log]
      exact hbound _ hma (hone _) (hone _) (hCa _)
  · refine integrable_inner_landauFlux a b ha hb (C := Cb / b.mass) (k := kb) ?_ fun p => ?_
    · rw [gradient_one_add_log]
      fun_prop
    · rw [gradient_one_add_log, mul_comm ((1 + ‖p.1‖) ^ kb)]
      exact hbound _ hmb (hone _) (hone _) (hCb _)

/-!

## D. Differentiation with respect to time

-/

/-- The derivative of the integral of `f log f` with respect to time. The derivative of the
integrand is `(1 + log f) ∂f/∂t`, and it is assumed to have an integrable bound near the time
`t₀`. -/
lemma hasDerivAt_integral_mul_log {f f' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t₀) {bound : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hpos : ∀ t v, 0 < f t v) (hf : ∀ t, Measurable (f t)) (hf' : Measurable (f' t₀))
    (hderiv : ∀ v, ∀ t ∈ s, HasDerivAt (fun t => f t v) (f' t v) t)
    (h0 : Integrable fun v => f t₀ v * Real.log (f t₀ v)) (hb : Integrable bound)
    (hle : ∀ v, ∀ t ∈ s, |(1 + Real.log (f t v)) * f' t v| ≤ bound v) :
    HasDerivAt (fun t => ∫ v, f t v * Real.log (f t v))
      (∫ v, (1 + Real.log (f t₀ v)) * f' t₀ v) t₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t v => (1 + Real.log (f t v)) * f' t v) hs
    (Eventually.of_forall fun t => ?_) h0 ?_ (Eventually.of_forall hle) hb
    (Eventually.of_forall fun v t ht => ?_)).2
  · exact ((hf t).mul (hf t).log).aestronglyMeasurable
  · exact ((measurable_const.add (hf t₀).log).mul hf').aestronglyMeasurable
  · have h := (hderiv v t ht).mul ((hderiv v t ht).log (hpos t v).ne')
    refine h.congr_deriv ?_
    have := (hpos t v).ne'
    field_simp
    ring

end Plasma
