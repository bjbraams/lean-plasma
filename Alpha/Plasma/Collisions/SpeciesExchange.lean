/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.MaxwellianPotentials
import Alpha.Plasma.Collisions.EntropyProduction
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
/-!

# Exchange of momentum and energy between two species

The friction force and the heat exchange between two species by Coulomb collisions.

## i. Overview

Collisions transfer momentum and thermal energy between two species with distribution functions
`f_a` and `f_b`. The rate at which species `a` gains momentum is
`2 κ (1 / m_a + 1 / m_b) ∫ f_a ∇H_b dv`,
where `H_b` is the Rosenbluth potential of `f_b`. This gives the slowing down of fast particles.

For two Maxwellians with mean velocities `u_a` and `u_b` the rate is proportional to the gradient at
`u_a` of the potential of a Maxwellian with mean velocity `u_b` whose squared thermal speed is the
sum `a² = v_a² + v_b²`. With `x = |u_a - u_b| / a` and the Chandrasekhar function `G` the force is
`-4 κ n_a n_b (1 / m_a + 1 / m_b) G(x) / a²`
times the unit vector along `u_a - u_b`. It vanishes for equal mean velocities.

For equal mean velocities species `a` gains thermal energy at the rate
`8 κ n_a n_b (k_B T_b - k_B T_a) / (√π m_a m_b a³)`.
The exchange of energy stops when the temperatures are equal.

## ii. Key results

- `Plasma.integral_mul_rosenbluthH_comm` : The symmetry of the potential energy integral.
- `Plasma.landauCollisionRate_momentum_eq` : The exchange of momentum.
- `Plasma.integral_thermalGaussian_mul_gradient` : The averaged friction for two Maxwellians.
- `ClassicalMechanics.ChargedParticle.momentumExchange_maxwellian` : The force between two
  Maxwellian species.
- `ClassicalMechanics.ChargedParticle.energyExchange_maxwellian` : The equilibration of
  temperatures.

## iii. Table of contents

- A. Growth of the potentials
- B. The exchange of momentum
- C. The averaged friction for Maxwellians
- D. Momentum and energy exchange between Maxwellians

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 33 and 34, for the
  equilibration of the temperatures of two species. [ref: beresnyak_2023]
-/

@[expose] public section

open KineticTheory KineticTheory.VelocityDistribution
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open InnerProductSpace MeasureTheory Laplacian LineDeriv SchwartzMap Filter Topology

namespace Plasma

/-!

## A. Growth of the potentials

-/

/-- The potential of a Schwartz function has at most polynomial growth. -/
private lemma exists_integral_inv_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : 𝓢(EuclideanSpace ℝ (Fin 3), F)) :
    ∃ C, ∀ v : EuclideanSpace ℝ (Fin 3), ∫ v', ‖v - v'‖⁻¹ * ‖g v'‖ ≤ C * (1 + ‖v‖) ^ 5 := by
  obtain ⟨C, hC, hb⟩ := g.exists_norm_comp_sub_le 5
  have hK := integrable_weight_mul_inv_norm (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  refine ⟨C * ∫ w : EuclideanSpace ℝ (Fin 3), ((1 + ‖w‖) ^ 5)⁻¹ * ‖w‖⁻¹, fun v => ?_⟩
  rw [← integral_sub_left_eq_self _ volume v, mul_right_comm, ← integral_const_mul]
  refine integral_mono ?_ (hK.const_mul _) fun w => ?_
  · refine (integrable_kernel_smul hK g v).norm.congr (Eventually.of_forall fun w => ?_)
    simp [norm_smul]
  · simp only [sub_sub_cancel]
    calc ‖w‖⁻¹ * ‖g (v - w)‖ ≤ ‖w‖⁻¹ * (C * (1 + ‖v‖) ^ 5 * ((1 + ‖w‖) ^ 5)⁻¹) := by
          gcongr
          exact hb v w
      _ = _ := by ring

/-- A Schwartz function decays faster than the inverse of a power of the speed. -/
private lemma exists_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : 𝓢(EuclideanSpace ℝ (Fin 3), F)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ v, ‖g v‖ ≤ C * ((1 + ‖v‖) ^ k)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := g.exists_norm_comp_sub_le k
  exact ⟨C, hC, fun v => by simpa using hb 0 (-v)⟩

/-- The function `(1 + |v|)⁻⁴` is integrable. -/
private lemma integrable_inv_pow_four :
    Integrable fun v : EuclideanSpace ℝ (Fin 3) => ((1 + ‖v‖) ^ 4)⁻¹ := by
  have h : Integrable fun v : EuclideanSpace ℝ (Fin 3) => (1 + ‖v‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]

/-- The potential is integrable with a weight. -/
private lemma integrable_weight_mul_rosenbluthH (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    Integrable fun v : EuclideanSpace ℝ (Fin 3) => ((1 + ‖v‖) ^ 9)⁻¹ * rosenbluthH g v := by
  obtain ⟨C, hC⟩ := exists_integral_inv_norm_le g
  refine (integrable_inv_pow_four.const_mul C).mono'
    ((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
      ((1 + ‖v‖) ^ 9)⁻¹).aestronglyMeasurable.mul
        (differentiable_rosenbluthH g).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖rosenbluthH g v‖ ≤ C * (1 + ‖v‖) ^ 5 := by
    refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) (hC v))
    simp [norm_mul]
  calc ((1 + ‖v‖) ^ 9)⁻¹ * ‖rosenbluthH g v‖ ≤ ((1 + ‖v‖) ^ 9)⁻¹ * (C * (1 + ‖v‖) ^ 5) := by gcongr
    _ = C * ((1 + ‖v‖) ^ 4)⁻¹ := by field_simp

/-- The product of a Schwartz function and a potential is integrable. -/
lemma integrable_mul_rosenbluthH (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    Integrable fun v => f v * rosenbluthH g v := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le f 9
  refine ((integrable_weight_mul_rosenbluthH g).norm.const_mul C).mono'
    (f.continuous.mul (differentiable_rosenbluthH g).continuous).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖v‖) ^ 9)⁻¹), ← mul_assoc]
  gcongr
  exact hb v

/-- The product of two Schwartz functions and the inverse of the relative speed is integrable over
two velocities. -/
lemma integrable_prod_inv_norm {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (f : 𝓢(EuclideanSpace ℝ (Fin 3), F₁))
    (g : 𝓢(EuclideanSpace ℝ (Fin 3), F₂)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ‖f p.1‖ * (‖p.1 - p.2‖⁻¹ * ‖g p.2‖)) (volume.prod volume) := by
  have hf := f.continuous.norm.measurable
  have hg := g.continuous.norm.measurable
  have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ‖f p.1‖ * (‖p.1 - p.2‖⁻¹ * ‖g p.2‖)) (volume.prod volume) := by
    exact ((hf.comp measurable_fst).mul ((by fun_prop : Measurable
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => ‖p.1 - p.2‖⁻¹).mul
        (hg.comp measurable_snd))).aestronglyMeasurable
  obtain ⟨Cg, hCg⟩ := exists_integral_inv_norm_le g
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_le f 9
  rw [integrable_prod_iff hm]
  constructor
  · refine Eventually.of_forall fun v => ?_
    refine ((integrable_inv_norm_smul g v).norm.const_mul ‖f v‖).congr
      (Eventually.of_forall fun v' => ?_)
    simp [norm_smul]
  · refine (integrable_inv_pow_four.const_mul (Cf * Cg)).mono' hm.norm.integral_prod_right'
      (Eventually.of_forall fun v => ?_)
    have h1 : ∫ v', ‖‖f v‖ * (‖v - v'‖⁻¹ * ‖g v'‖)‖ = ‖f v‖ * ∫ v', ‖v - v'‖⁻¹ * ‖g v'‖ := by
      rw [← integral_const_mul]
      simp
    have h2 : 0 ≤ ∫ v', ‖v - v'‖⁻¹ * ‖g v'‖ := integral_nonneg fun v' => by positivity
    rw [h1, Real.norm_of_nonneg (by positivity)]
    calc ‖f v‖ * ∫ v', ‖v - v'‖⁻¹ * ‖g v'‖
        ≤ (Cf * ((1 + ‖v‖) ^ 9)⁻¹) * (Cg * (1 + ‖v‖) ^ 5) := by
          gcongr
          · exact hCf v
          · exact hCg v
      _ = _ := by field_simp

/-- The integral of a distribution function with the potential of another one is symmetric. -/
lemma integral_mul_rosenbluthH_comm (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    ∫ v, f v * rosenbluthH g v = ∫ v, g v * rosenbluthH f v := by
  have hint : Integrable (Function.uncurry fun v v' => f v * (‖v - v'‖⁻¹ * g v'))
      (volume.prod volume) := by
    have hf := f.continuous
    have hg := g.continuous
    refine (integrable_prod_inv_norm f g).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    · simp [Function.uncurry]
  simp only [rosenbluthH, ← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
  simp only [norm_sub_rev v v']
  ring

/-- The directional derivative of a potential is the potential of the derivative. -/
lemma fderiv_rosenbluthH (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (v e : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rosenbluthH f) v e = rosenbluthH (∂_{e} f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) v := by
  rw [rosenbluthH_eq, rosenbluthH_eq, fderiv_kernelIntegral (integrable_weight_mul_inv_norm
    (by simp))]

/-- Integration by parts in the integral of a distribution function with a potential. -/
lemma integral_lineDeriv_mul_rosenbluthH (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (e : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, (∂_{e} f) v * rosenbluthH g v =
      -∫ v, f v * rosenbluthH (∂_{e} g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) v := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (f := rosenbluthH g) (g := f) (v := e)
    ((integrable_mul_rosenbluthH f (∂_{e} g)).congr (Eventually.of_forall fun v => by
      simp only [fderiv_rosenbluthH, mul_comm]))
    ((integrable_mul_rosenbluthH (∂_{e} f) g).congr (Eventually.of_forall fun v => by
      simp only [lineDerivOp_apply_eq_fderiv, mul_comm]))
    ((integrable_mul_rosenbluthH f g).congr (Eventually.of_forall fun v => mul_comm _ _))
    (fun v _ => differentiable_rosenbluthH g v) (fun v _ => f.differentiableAt)
  simp only [fderiv_rosenbluthH, ← lineDerivOp_apply_eq_fderiv] at h
  simp only [mul_comm ((∂_{e} f) _), mul_comm (f _)]
  exact h

/-!

## B. The exchange of momentum

-/

/-- The integral over two velocities of one term of the flux. -/
private lemma integral_prod_landauTensor (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (e : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      f p.1 * ⟪e, landauTensor (p.1 - p.2) (gradient g p.2)⟫_ℝ) (volume.prod volume) ∧
    ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 * ⟪e, landauTensor (p.1 - p.2) (gradient g p.2)⟫_ℝ ∂(volume.prod volume) =
        2 * ∫ v, f v * rosenbluthH (∂_{e} g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) v := by
  have hgrad : Continuous (gradient g) := (g.smooth 1).continuous_gradient one_ne_zero
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      f p.1 * ⟪e, landauTensor (p.1 - p.2) (gradient g p.2)⟫_ℝ) (volume.prod volume) := by
    refine ((integrable_prod_inv_norm f (fderivCLM ℝ _ ℝ g)).const_mul ‖e‖).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · have h1 := hgrad.measurable
      have h2 := f.continuous.measurable
      refine Measurable.aestronglyMeasurable ?_
      simp only [landauTensor_apply]
      fun_prop
    · have h1 : ‖gradient g p.2‖ = ‖fderivCLM ℝ _ ℝ g p.2‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map, fderivCLM_apply]
      have h2 : ‖⟪e, landauTensor (p.1 - p.2) (gradient g p.2)⟫_ℝ‖ ≤
          ‖e‖ * (‖p.1 - p.2‖⁻¹ * ‖fderivCLM ℝ _ ℝ g p.2‖) := by
        refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        rw [← h1]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        exact norm_landauTensor_le _
      rw [norm_mul]
      calc ‖f p.1‖ * ‖⟪e, landauTensor (p.1 - p.2) (gradient g p.2)⟫_ℝ‖
          ≤ ‖f p.1‖ * (‖e‖ * (‖p.1 - p.2‖⁻¹ * ‖fderivCLM ℝ _ ℝ g p.2‖)) := by gcongr
        _ = _ := by ring
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  obtain ⟨h1, h2⟩ := integral_landauTensor_gradient g v
  simp only
  rw [integral_const_mul, integral_inner (𝕜 := ℝ) h1 e, h2, real_inner_smul_right, real_inner_comm,
    gradient, InnerProductSpace.toDual_symm_apply, fderiv_rosenbluthH]
  ring

/-- The rate at which species `a` gains momentum in the direction `e` by collisions with
species `b`. -/
lemma landauCollisionRate_momentum_eq (a b : ChargedParticle) (κ : ℝ)
    (fa fb : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (e : EuclideanSpace ℝ (Fin 3)) :
    landauCollisionRate a b κ fa fb (fun v => a.mass * ⟪e, v⟫_ℝ) =
      2 * κ * (1 / a.mass + 1 / b.mass) * ∫ v, fa v * ⟪e, gradient (rosenbluthH fb) v⟫_ℝ := by
  have hgrad (v : EuclideanSpace ℝ (Fin 3)) :
      (1 / a.mass) • gradient (fun v : EuclideanSpace ℝ (Fin 3) => a.mass * ⟪e, v⟫_ℝ) v = e := by
    have h1 : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 3) => a.mass * ⟪e, v⟫_ℝ)
        (a.mass • e) v := by
      refine hasGradientAt_iff_hasFDerivAt.mpr ?_
      refine ((innerSL ℝ e).hasFDerivAt.const_mul a.mass).congr_fderiv ?_
      ext w
      simp
    rw [h1.gradient, smul_smul, one_div, inv_mul_cancel₀ a.mass_ne_zero, one_smul]
  obtain ⟨h1, h2⟩ := integral_prod_landauTensor fa fb e
  obtain ⟨h3, h4⟩ := integral_prod_landauTensor fb fa e
  have h5 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      fb p.swap.1 * ⟪e, landauTensor (p.swap.1 - p.swap.2) (gradient fa p.swap.2)⟫_ℝ)
        (volume.prod volume) := h3.swap
  have h6 := integral_prod_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      fb p.1 * ⟪e, landauTensor (p.1 - p.2) (gradient fa p.2)⟫_ℝ
  have hflux (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ⟪e, landauFlux a b fa fb p.1 p.2⟫_ℝ =
        1 / a.mass * (fb p.swap.1 * ⟪e, landauTensor (p.swap.1 - p.swap.2)
          (gradient fa p.swap.2)⟫_ℝ) -
          1 / b.mass * (fa p.1 * ⟪e, landauTensor (p.1 - p.2) (gradient fb p.2)⟫_ℝ) := by
    rw [landauFlux, map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, Prod.fst_swap, Prod.snd_swap, ← landauTensor_neg (p.2 - p.1), neg_sub]
    ring
  have hH (v : EuclideanSpace ℝ (Fin 3)) : ⟪e, gradient (rosenbluthH fb) v⟫_ℝ =
      rosenbluthH (∂_{e} fb : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) v := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, fderiv_rosenbluthH]
  rw [landauCollisionRate, Measure.volume_eq_prod]
  simp only [hgrad, hflux, hH]
  rw [integral_sub (h5.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, h6,
    h2, h4, integral_mul_rosenbluthH_comm fb (∂_{e} fa), integral_lineDeriv_mul_rosenbluthH]
  ring

/-!

## C. The averaged friction for Maxwellians

-/

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

/-- The thermal speed `√(a² + b²)` of the distribution of the relative velocity is positive. -/
lemma sqrt_add_sq_pos (ha : 0 < a) (b : ℝ) : 0 < √(a ^ 2 + b ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- The overlap integral of two Maxwellians is a Maxwellian function of the difference of their mean
velocities. -/
lemma integral_thermalGaussian_mul (n₁ n₂ : ℝ) (x u w : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, thermalGaussian ha n₁ x v * thermalGaussian hb n₂ u (v - w) =
      n₁ * thermalGaussian (sqrt_add_sq_pos ha b) n₂ u (x - w) := by
  rw [← integral_sub_left_eq_self _ volume x]
  have h1 (y : EuclideanSpace ℝ (Fin 3)) :
      thermalGaussian ha n₁ x (x - y) * thermalGaussian hb n₂ u (x - y - w) =
        n₁ / (√Real.pi * a) ^ 3 * (n₂ / (√Real.pi * b) ^ 3) *
          (Real.exp (-(a⁻¹ ^ 2 * ‖y‖ ^ 2)) * Real.exp (-((b ^ 2)⁻¹ * ‖x - w - u - y‖ ^ 2))) := by
    have h2 : x - y - x = -y := by abel
    have h3 : x - y - w - u = x - w - u - y := by abel
    rw [thermalGaussian_apply, thermalGaussian_apply, h2, h3, norm_neg, div_eq_inv_mul (‖y‖ ^ 2),
      div_eq_inv_mul (‖x - w - u - y‖ ^ 2), inv_pow]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_exp_mul_exp (by positivity), thermalGaussian_apply]
  set c := √(a ^ 2 + b ^ 2) with hc
  have hc0 : 0 < c := sqrt_add_sq_pos ha b
  have hc2 : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : √(a⁻¹ ^ 2 + (b ^ 2)⁻¹) = c / (a * b) := by
    rw [show a⁻¹ ^ 2 + (b ^ 2)⁻¹ = (c / (a * b)) ^ 2 by rw [div_pow, hc2]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h5 : a⁻¹ ^ 2 * (b ^ 2)⁻¹ / (a⁻¹ ^ 2 + (b ^ 2)⁻¹) * ‖x - w - u‖ ^ 2 =
      ‖x - w - u‖ ^ 2 / c ^ 2 := by
    rw [hc2]
    field_simp
    ring
  rw [h4, h5]
  field_simp

/-- The integral of a Maxwellian with the potential of another one is the potential of a Maxwellian
with the sum of the squared thermal speeds. -/
lemma integral_thermalGaussian_mul_rosenbluthH (n₁ n₂ : ℝ) (x u : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, thermalGaussian ha n₁ x v * rosenbluthH (thermalGaussian hb n₂ u) v =
      n₁ * rosenbluthH (thermalGaussian (sqrt_add_sq_pos ha b) n₂ u) x := by
  set f := thermalGaussian ha n₁ x with hf
  set g := thermalGaussian hb n₂ u with hg
  have hint : Integrable (Function.uncurry fun v w => f v * (‖w‖⁻¹ * g (v - w)))
      (volume.prod volume) := by
    obtain ⟨Cf, hCf, hbf⟩ := exists_norm_le f 9
    obtain ⟨Cg, hCg, hbg⟩ := g.exists_norm_comp_sub_le 5
    have hK := integrable_weight_mul_inv_norm (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    have hfc := f.continuous
    have hgc := g.continuous
    refine ((integrable_inv_pow_four.mul_prod hK).const_mul (Cf * Cg)).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_inv, norm_norm]
      calc ‖f p.1‖ * (‖p.2‖⁻¹ * ‖g (p.1 - p.2)‖)
          ≤ Cf * ((1 + ‖p.1‖) ^ 9)⁻¹ *
            (‖p.2‖⁻¹ * (Cg * (1 + ‖p.1‖) ^ 5 * ((1 + ‖p.2‖) ^ 5)⁻¹)) := by
              gcongr
              · exact hbf p.1
              · exact hbg p.1 p.2
        _ = _ := by field_simp
  rw [rosenbluthH_eq, rosenbluthH_eq]
  simp only [kernelIntegral, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : f v * (‖w‖⁻¹ * g (v - w)) =
      ‖w‖⁻¹ * (f v * g (v - w)) := by
    ring
  simp only [h1]
  rw [integral_const_mul, hf, hg, integral_thermalGaussian_mul]
  ring

/-- The integral of a Maxwellian with the gradient of the potential of another one. -/
lemma integral_thermalGaussian_mul_gradient (n₁ n₂ : ℝ) (x u e : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, thermalGaussian ha n₁ x v * ⟪e, gradient (rosenbluthH (thermalGaussian hb n₂ u)) v⟫_ℝ =
      n₁ * ⟪e, gradient (rosenbluthH (thermalGaussian (sqrt_add_sq_pos ha b) n₂ u)) x⟫_ℝ := by
  set g := thermalGaussian hb n₂ u with hg
  set φ := thermalGaussian ha n₁ 0 with hφ
  have hφx (x v : EuclideanSpace ℝ (Fin 3)) : thermalGaussian ha n₁ x v = φ (x - v) := by
    rw [hφ, thermalGaussian_apply, thermalGaussian_apply, sub_zero, norm_sub_rev]
  have hK := integrable_weight_mul_rosenbluthH g
  have hK' : Integrable fun v : EuclideanSpace ℝ (Fin 3) =>
      ((1 + ‖v‖) ^ 9)⁻¹ * fderiv ℝ (rosenbluthH g) v e := by
    simpa only [fderiv_rosenbluthH] using integrable_weight_mul_rosenbluthH (∂_{e} g)
  have hP : kernelIntegral volume (rosenbluthH g) φ = fun x =>
      n₁ * rosenbluthH (thermalGaussian (sqrt_add_sq_pos ha b) n₂ u) x := by
    funext x
    rw [← integral_thermalGaussian_mul_rosenbluthH ha hb, kernelIntegral]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hφx, smul_eq_mul, ← hg]
    ring
  have h1 := fderiv_kernelIntegral hK φ x e
  rw [kernelIntegral_lineDerivOp hK (differentiable_rosenbluthH g) hK', hP,
    fderiv_const_mul (differentiable_rosenbluthH _ x)] at h1
  have hin (h : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
      ⟪e, gradient h v⟫_ℝ = fderiv ℝ h v e := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [hin, hφx]
  rw [_root_.smul_apply, smul_eq_mul] at h1
  rw [h1, kernelIntegral]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  ring

/-- The gradient of the potential of a Maxwellian, with the value zero at the mean velocity. -/
lemma gradient_rosenbluthH_thermalGaussian (n : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    gradient (rosenbluthH (thermalGaussian ha n u)) v =
      (-(2 * n * chandrasekhar (‖v - u‖ / a) / (a ^ 2 * ‖v - u‖))) • (v - u) := by
  rcases eq_or_ne v u with rfl | hv
  · rw [gradient_rosenbluthH_thermalGaussian_self, sub_self, smul_zero]
  · exact (hasGradientAt_rosenbluthH_thermalGaussian ha n u hv).gradient

/-!

## D. Momentum and energy exchange between Maxwellians

-/

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (a b : ChargedParticle) (kB : BoltzmannConstant) {Ta Tb : Temperature}

/-- The rate at which the Maxwellian species `a` gains momentum in the direction `e` by collisions
with the Maxwellian species `b`. The force is opposite to the difference of the mean velocities. -/
lemma momentumExchange_maxwellian (hTa : 0 < (Ta : ℝ)) (hTb : 0 < (Tb : ℝ)) (κ na nb : ℝ)
    (ua ub e : EuclideanSpace ℝ (Fin 3)) {c : ℝ}
    (hc : c = √(thermalSpeed a.mass kB Ta ^ 2 + thermalSpeed b.mass kB Tb ^ 2)) :
    landauCollisionRate a b κ (maxwellian a.mass kB Ta na ua) (maxwellian b.mass kB Tb nb ub)
        (fun v => a.mass * ⟪e, v⟫_ℝ) =
      -(4 * κ * na * nb * (1 / a.mass + 1 / b.mass) * chandrasekhar (‖ua - ub‖ / c) /
        (c ^ 2 * ‖ua - ub‖)) * ⟪e, ua - ub⟫_ℝ := by
  rw [maxwellian_eq_thermalGaussian _ _ a kB hTa, maxwellian_eq_thermalGaussian _ _ b kB hTb,
    landauCollisionRate_momentum_eq, integral_thermalGaussian_mul_gradient,
    gradient_rosenbluthH_thermalGaussian, ← hc, real_inner_smul_right]
  ring

/-- Maxwellians with the same mean velocity exchange no momentum. -/
lemma momentumExchange_maxwellian_self (hTa : 0 < (Ta : ℝ)) (hTb : 0 < (Tb : ℝ)) (κ na nb : ℝ)
    (u e : EuclideanSpace ℝ (Fin 3)) :
    landauCollisionRate a b κ (maxwellian a.mass kB Ta na u) (maxwellian b.mass kB Tb nb u)
      (fun v => a.mass * ⟪e, v⟫_ℝ) = 0 := by
  rw [momentumExchange_maxwellian a b kB hTa hTb κ na nb u u e rfl, sub_self, inner_zero_right,
    mul_zero]

/-- The gradient of the energy `m |v - u|² / 2` divided by the mass is `v - u`. -/
private lemma inv_mass_smul_gradient_energy (a : ChargedParticle) (u v : EuclideanSpace ℝ (Fin 3)) :
    (1 / a.mass) • gradient (fun v : EuclideanSpace ℝ (Fin 3) => a.mass * ‖v - u‖ ^ 2 / 2) v =
      v - u := by
  have hma := a.mass_ne_zero
  have h1 : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 3) => a.mass * ‖v - u‖ ^ 2 / 2)
      (a.mass • (v - u)) v := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have h2 := (((hasFDerivAt_id v).sub_const u).norm_sq.const_mul (a.mass / 2))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
    · simp only [id]
      ring
    · ext w
      simp only [id_eq, map_sub, ContinuousLinearMap.comp_id, smul_apply, sub_apply,
        coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, map_smul,
        toDual_apply_apply]
      ring
  rw [h1.gradient, smul_smul, one_div, inv_mul_cancel₀ hma, one_smul]

/-- The flux that enters the exchange of energy between two Maxwellians is integrable. -/
private lemma integrable_inner_landauFlux_maxwellian (hTa : 0 < (Ta : ℝ)) (hTb : 0 < (Tb : ℝ))
    {na nb : ℝ} (hna : 0 < na) (hnb : 0 < nb) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪p.1 - u, landauFlux a b (maxwellian a.mass kB Ta na u) (maxwellian b.mass kB Tb nb u)
        p.1 p.2⟫_ℝ := by
  refine integrable_inner_landauFlux a b (a.isAdmissibleDensity_maxwellian kB hTa hna u)
    (b.isAdmissibleDensity_maxwellian kB hTb hnb u) (by fun_prop) (C := 1 + ‖u‖) (k := 1)
      fun p => ?_
  rw [pow_one, pow_one]
  have h1 := norm_nonneg p.1
  have h2 := norm_nonneg p.2
  have h3 := norm_nonneg u
  calc ‖p.1 - u‖ ≤ ‖p.1‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ (1 + ‖u‖) * (1 + ‖p.1‖) := by nlinarith
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by linarith)

/-- The component along `v - u` of the flux between two Maxwellians, integrated over the velocities
of species `b`, in terms of the gradient of the potential. -/
private lemma inner_sub_flux_thermalGaussian {va vb : ℝ} (hva0 : 0 < va) (hvb0 : 0 < vb)
    {na : ℝ} (hna : 0 < na) (nb : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v - u, (1 / a.mass) • velocityDiffusionTensor (thermalGaussian hvb0 nb u) v
          (gradient (thermalGaussian hva0 na u) v) -
        (2 * thermalGaussian hva0 na u v / b.mass) •
          gradient (rosenbluthH (thermalGaussian hvb0 nb u)) v⟫_ℝ =
      (va ^ 2 / b.mass - vb ^ 2 / a.mass) * ⟪gradient (thermalGaussian hva0 na u) v,
        gradient (rosenbluthH (thermalGaussian hvb0 nb u)) v⟫_ℝ := by
  have hma := a.mass_ne_zero
  have hmb := b.mass_ne_zero
  set f := thermalGaussian hva0 na u with hf
  set g := thermalGaussian hvb0 nb u with hg
  have h1 : v - u = (-(va ^ 2 / 2 * (f v)⁻¹)) • gradient f v := by
    have hfv : f v ≠ 0 := by
      rw [hf, thermalGaussian_apply]
      positivity
    rw [hf, gradient_thermalGaussian, ← hf, smul_smul,
      show -(va ^ 2 / 2 * (f v)⁻¹) * -(2 / va ^ 2 * f v) = 1 by field_simp, one_smul]
  have h2 : velocityDiffusionTensor g v (gradient f v) =
      (2 / va ^ 2 * f v * vb ^ 2) • gradient (rosenbluthH g) v := by
    rw [hf, gradient_thermalGaussian, ← hf, map_smul, hg,
      velocityDiffusionTensor_thermalGaussian_sub, smul_smul]
    congr 1
    ring
  have h3 : ⟪gradient f v, gradient (rosenbluthH g) v⟫_ℝ =
      -(2 / va ^ 2 * f v) * ⟪v - u, gradient (rosenbluthH g) v⟫_ℝ := by
    rw [hf, gradient_thermalGaussian, ← hf, real_inner_smul_left]
  rw [h2, h3, smul_smul, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  field_simp
  ring

/-- Integration by parts and the Poisson equation `Δ H = -4 π g` for the potential `H` of `g` give
the integral of the product of the gradients of `f` and `H`. -/
private lemma integral_inner_gradient_rosenbluthH (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    ∫ v, ⟪gradient f v, gradient (rosenbluthH g) v⟫_ℝ = 4 * Real.pi * ∫ v, f v * g v := by
  set B := EuclideanSpace.basisFun (Fin 3) ℝ with hB
  have hin (h : EuclideanSpace ℝ (Fin 3) → ℝ) (v e : EuclideanSpace ℝ (Fin 3)) :
      ⟪gradient h v, e⟫_ℝ = fderiv ℝ h v e := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : ⟪gradient f v, gradient (rosenbluthH g) v⟫_ℝ =
      ∑ i, (∂_{B i} f) v * rosenbluthH (∂_{B i} g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) v := by
    rw [← B.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hin, real_inner_comm, hin, fderiv_rosenbluthH, lineDerivOp_apply_eq_fderiv]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_mul_rosenbluthH _ _]
  simp only [integral_lineDeriv_mul_rosenbluthH]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => integrable_mul_rosenbluthH _ _,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h2 := laplacian_rosenbluthH g v
  rw [rosenbluthH_eq, laplacian_kernelIntegral (integrable_weight_mul_inv_norm (by simp)) B] at h2
  simp only [← Finset.mul_sum, rosenbluthH_eq, h2]
  ring

/-- The rate at which the thermal energy of the Maxwellian species `a` increases by collisions with
the Maxwellian species `b` that has the same mean velocity. -/
lemma energyExchange_maxwellian (hTa : 0 < (Ta : ℝ)) (hTb : 0 < (Tb : ℝ)) (κ : ℝ) {na nb : ℝ}
    (hna : 0 < na) (hnb : 0 < nb) (u : EuclideanSpace ℝ (Fin 3)) {c : ℝ}
    (hc : c = √(thermalSpeed a.mass kB Ta ^ 2 + thermalSpeed b.mass kB Tb ^ 2)) :
    landauCollisionRate a b κ (maxwellian a.mass kB Ta na u) (maxwellian b.mass kB Tb nb u)
        (fun v => a.mass * ‖v - u‖ ^ 2 / 2) =
      8 * κ * na * nb * (kB * (Tb : ℝ) - kB * (Ta : ℝ)) /
        (√Real.pi * a.mass * b.mass * c ^ 3) := by
  have hma := a.mass_ne_zero
  have hmb := b.mass_ne_zero
  set va := thermalSpeed a.mass kB Ta with hva
  set vb := thermalSpeed b.mass kB Tb with hvb
  have hva0 : 0 < va := thermalSpeed_pos a.mass_pos kB Ta hTa
  have hvb0 : 0 < vb := thermalSpeed_pos b.mass_pos kB Tb hTb
  have hc0 : 0 < c := hc ▸ sqrt_add_sq_pos hva0 vb
  set f := thermalGaussian hva0 na u with hf
  set g := thermalGaussian hvb0 nb u with hg
  have hfM : maxwellian a.mass kB Ta na u = f := maxwellian_eq_thermalGaussian _ _ a kB hTa
  have hgM : maxwellian b.mass kB Tb nb u = g := maxwellian_eq_thermalGaussian _ _ b kB hTb
  have hgrad := inv_mass_smul_gradient_energy a u
  have hover : ∫ v, f v * g v = na * (nb / (√Real.pi * c) ^ 3) := by
    have h1 := integral_thermalGaussian_mul hva0 hvb0 na nb u u 0
    simp only [sub_zero, ← hc] at h1
    rw [h1, thermalGaussian_apply]
    simp
  have hint := integrable_inner_landauFlux_maxwellian a b kB hTa hTb hna hnb u
  rw [hfM, hgM] at hint ⊢
  rw [landauCollisionRate_eq_integral a b κ g (by simpa only [hgrad] using hint)]
  simp only [hgrad, hf, hg, inner_sub_flux_thermalGaussian a b hva0 hvb0 hna nb u]
  rw [integral_const_mul, integral_inner_gradient_rosenbluthH, ← hf, ← hg, hover]
  have h1 : a.mass * va ^ 2 = 2 * (kB * Ta) := by
    rw [hva, thermalSpeed_sq a.mass_pos]
    field_simp
  have h2 : b.mass * vb ^ 2 = 2 * (kB * Tb) := by
    rw [hvb, thermalSpeed_sq b.mass_pos]
    field_simp
  have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hp0 : √Real.pi ≠ 0 := by positivity
  have h3 : va ^ 2 / b.mass - vb ^ 2 / a.mass =
      2 * (kB * (Ta : ℝ) - kB * (Tb : ℝ)) / (a.mass * b.mass) := by
    field_simp
    linear_combination h1 - h2
  rw [h3]
  nth_rw 1 [← hpi]
  field_simp
  ring

/-- The exchange of thermal energy between Maxwellians with the same mean velocity stops exactly if
the temperatures are equal. -/
lemma energyExchange_maxwellian_eq_zero_iff (hTa : 0 < (Ta : ℝ)) (hTb : 0 < (Tb : ℝ)) {κ : ℝ}
    (hκ : κ ≠ 0) {na nb : ℝ} (hna : 0 < na) (hnb : 0 < nb) (u : EuclideanSpace ℝ (Fin 3)) :
    landauCollisionRate a b κ (maxwellian a.mass kB Ta na u) (maxwellian b.mass kB Tb nb u)
      (fun v => a.mass * ‖v - u‖ ^ 2 / 2) = 0 ↔ Ta = Tb := by
  rw [energyExchange_maxwellian a b kB hTa hTb κ hna hnb u rfl]
  have hma := a.mass_pos
  have hmb := b.mass_pos
  have hc := sqrt_add_sq_pos (thermalSpeed_pos a.mass_pos kB Ta hTa) (thermalSpeed b.mass kB Tb)
  rw [div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, or_iff_right (by positivity),
    sub_eq_zero, mul_right_inj' kB.val_pos.ne']
  exact ⟨fun h => (Temperature.ext (NNReal.coe_injective h)).symm, fun h => by rw [h]⟩

end ClassicalMechanics.ChargedParticle
