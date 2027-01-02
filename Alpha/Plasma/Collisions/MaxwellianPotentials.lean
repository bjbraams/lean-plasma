/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import Alpha.Plasma.Collisions.DreicerField
public import Alpha.Plasma.Collisions.RosenbluthPotentials
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Rosenbluth potentials of a Maxwellian

The two potentials of a Maxwellian in terms of the error function.

## i. Overview

Let `f` be a Maxwellian with density `n`, mean velocity `u` and thermal speed `a`, proportional to
`exp(-|v - u|² / a²)`. Let `x = |v - u| / a`. The potential `H` of `f` is
`H(v) = n erf(x) / |v - u|`, with the value `2 n / (√π a)` at `v = u`.
Its gradient is `-(2 n / a²) G(x)` times the unit vector along `v - u`, where `G` is the
Chandrasekhar function. The tensor of velocity diffusion has the axis `v - u`. Its eigenvalue along
the axis is `2 n G(x) / |v - u|`, and its eigenvalue in the perpendicular plane is
`n (erf x - G(x)) / |v - u|`.

For small `x` both eigenvalues tend to the same value, and the gradient is proportional to the
velocity. For large `x` the parallel eigenvalue decreases like `x⁻³` and the perpendicular
eigenvalue like `x⁻¹`. The friction decreases like `x⁻²`.

The proof represents `1 / |w|` as an integral of the functions `exp(-s² |w|²)` over `s`. The
eigenvalues follow from the gradient of `H`, the symmetry of the tensor and the value `2 H` of its
trace.

## ii. Key results

- `Plasma.thermalGaussian` : The Maxwellian as a Schwartz function.
- `Plasma.rosenbluthH_thermalGaussian` : The potential `H`.
- `Plasma.rosenbluthH_thermalGaussian_self` : The potential at the mean velocity.
- `Plasma.hasGradientAt_rosenbluthH_thermalGaussian` : The gradient of the potential.
- `Plasma.velocityDiffusionTensor_thermalGaussian_parallel`,
  `Plasma.velocityDiffusionTensor_thermalGaussian_perp` : The eigenvalues of the diffusion tensor.
- `Plasma.tendsto_chandrasekhar_div`, `Plasma.tendsto_sq_mul_chandrasekhar` : The limits for small
  and large speed.

## iii. Table of contents

- A. The Maxwellian as a Schwartz function
- B. The potential
- C. The gradient of the potential
- D. The diffusion tensor
- E. Small and large speed

## iv. References

* M. N. Rosenbluth, W. M. MacDonald and D. L. Judd, Fokker-Planck equation for an inverse-square
  force. [ref: rosenbluth_macdonald_judd_1957]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 31, for the relaxation
  rates of a test particle in a Maxwellian background. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Laplacian LineDeriv SchwartzMap Filter Topology
open TauCeti.Real

/-!

## A. The Maxwellian as a Schwartz function

-/

variable {a : ℝ} (ha : 0 < a) (n : ℝ) (u : EuclideanSpace ℝ (Fin 3))

/-- The Maxwellian with density `n`, mean velocity `u` and thermal speed `a` as a Schwartz
function. -/
noncomputable def thermalGaussian : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
  (n / (√Real.pi * a) ^ 3) • compSubConstCLM ℝ u (postcompCLM Complex.reCLM
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3)) (b := ((a ^ 2)⁻¹ : ℝ))
      (by rw [Complex.ofReal_re]; positivity)))

/-- The values of the Maxwellian. -/
lemma thermalGaussian_apply (v : EuclideanSpace ℝ (Fin 3)) :
    thermalGaussian ha n u v = n / (√Real.pi * a) ^ 3 * Real.exp (-(‖v - u‖ ^ 2 / a ^ 2)) := by
  simp only [thermalGaussian, _root_.smul_apply, compSubConstCLM_apply, postcompCLM_apply,
    SchwartzMap.gaussian_apply, smul_eq_mul, Complex.reCLM_apply]
  congr 1
  rw [← Complex.exp_ofReal_re]
  congr 2
  push_cast
  ring

/-- The Maxwellian of a species is a Schwartz function. -/
lemma _root_.ClassicalMechanics.ChargedParticle.maxwellian_eq_thermalGaussian (s : ChargedParticle)
    (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) :
    maxwellian s.mass kB T n u = thermalGaussian (thermalSpeed_pos s.mass_pos kB T hT) n u := by
  funext v
  rw [thermalGaussian_apply, maxwellian]

/-!

## B. The potential

-/

/-- The inverse norm as an integral of Gaussian functions. -/
private lemma integral_exp_neg_sq_mul {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2 * r ^ 2)) = √Real.pi / 2 * r⁻¹ := by
  have h := integral_gaussian_Ioi (r ^ 2)
  rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hr.le] at h
  simp only [neg_mul, mul_comm (r ^ 2)] at h
  rw [h]
  field_simp

/-- The integral over the velocity of the product of two Gaussian functions. -/
lemma integral_exp_mul_exp {b : ℝ} (hb : 0 < b) (s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ∫ w : EuclideanSpace ℝ (Fin 3),
      Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * Real.exp (-(b * ‖c - w‖ ^ 2)) =
        √Real.pi ^ 3 * (√(s ^ 2 + b) ^ 3)⁻¹ * Real.exp (-(s ^ 2 * b / (s ^ 2 + b) * ‖c‖ ^ 2)) := by
  have hp : 0 < s ^ 2 + b := by positivity
  have h1 (w : EuclideanSpace ℝ (Fin 3)) :
      Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * Real.exp (-(b * ‖c - w‖ ^ 2)) =
        Real.exp (-(s ^ 2 + b) * ‖w - (b / (s ^ 2 + b)) • c‖ ^ 2) *
          Real.exp (-(s ^ 2 * b / (s ^ 2 + b) * ‖c‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, real_inner_comm, Real.norm_of_nonneg (by positivity)]
    congr 1
    field_simp
    ring
  simp only [h1]
  rw [integral_mul_const, integral_sub_right_eq_self
    (fun w : EuclideanSpace ℝ (Fin 3) => Real.exp (-(s ^ 2 + b) * ‖w‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hp]
  congr 1
  rw [finrank_euclideanSpace_fin, show (((3 : ℕ) : ℝ) / 2) = (1 / 2) * ((3 : ℕ) : ℝ) by ring,
    Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    Real.sqrt_div Real.pi_nonneg, div_pow, div_eq_mul_inv]

/-- The derivative of `s / √(s² + b)` is `b / (s² + b) ^ (3 / 2)`. -/
private lemma hasDerivAt_div_sqrt_sq_add {b : ℝ} (hb : 0 < b) (s : ℝ) :
    HasDerivAt (fun s => s / √(s ^ 2 + b)) (b * (√(s ^ 2 + b) ^ 3)⁻¹) s := by
  have hp : 0 < √(s ^ 2 + b) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(s ^ 2 + b) ^ 2 = s ^ 2 + b := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun s : ℝ => √(s ^ 2 + b)) (s / √(s ^ 2 + b)) s := by
    convert (((hasDerivAt_pow 2 s).add_const b).sqrt (by positivity)) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  refine ((hasDerivAt_id' s).fun_div h1 hp.ne').congr_deriv ?_
  set t := √(s ^ 2 + b)
  field_simp
  linear_combination hsq

/-- The substitution `t = s / √(1 + s² a²)`. -/
private lemma integral_substitution (ha : 0 < a) (r : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), (√(s ^ 2 + (a ^ 2)⁻¹) ^ 3)⁻¹ *
      Real.exp (-(s ^ 2 * (a ^ 2)⁻¹ / (s ^ 2 + (a ^ 2)⁻¹) * r ^ 2)) =
        a ^ 3 * ∫ t in (0 : ℝ)..a⁻¹, Real.exp (-(t ^ 2 * r ^ 2)) := by
  set b := (a ^ 2)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hp (s : ℝ) : 0 < √(s ^ 2 + b) := Real.sqrt_pos.mpr (by positivity)
  have hsq (s : ℝ) : √(s ^ 2 + b) ^ 2 = s ^ 2 + b := Real.sq_sqrt (by positivity)
  set Φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 * r ^ 2)) with hΦ
  have hc : Continuous fun t : ℝ => Real.exp (-(t ^ 2 * r ^ 2)) := by fun_prop
  have hΦd (x : ℝ) : HasDerivAt Φ (Real.exp (-(x ^ 2 * r ^ 2))) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hψ (s : ℝ) : HasDerivAt (fun s => a⁻¹ * (s / √(s ^ 2 + b)))
      (a⁻¹ * (b * (√(s ^ 2 + b) ^ 3)⁻¹)) s :=
    (hasDerivAt_div_sqrt_sq_add hb0 s).const_mul a⁻¹
  have hd (s : ℝ) : HasDerivAt (fun s => a ^ 3 * Φ (a⁻¹ * (s / √(s ^ 2 + b))))
      ((√(s ^ 2 + b) ^ 3)⁻¹ * Real.exp (-(s ^ 2 * b / (s ^ 2 + b) * r ^ 2))) s := by
    refine (((hΦd _).comp s (hψ s)).const_mul (a ^ 3)).congr_deriv ?_
    have h5 : (a⁻¹ * (s / √(s ^ 2 + b))) ^ 2 = s ^ 2 * b / (s ^ 2 + b) := by
      rw [mul_pow, div_pow, hsq, hb, inv_pow]
      ring
    have h6 : a ^ 3 * (a⁻¹ * b) = 1 := by rw [hb]; field_simp
    rw [h5]
    linear_combination (√(s ^ 2 + b) ^ 3)⁻¹ * Real.exp (-(s ^ 2 * b / (s ^ 2 + b) * r ^ 2)) * h6
  have hlim : Tendsto (fun s => a ^ 3 * Φ (a⁻¹ * (s / √(s ^ 2 + b)))) atTop
      (𝓝 (a ^ 3 * Φ a⁻¹)) := by
    have h1 : Tendsto (fun s : ℝ => (√(1 + b * (s ^ 2)⁻¹))⁻¹) atTop (𝓝 1) := by
      have h2 := ((tendsto_pow_atTop (α := ℝ)
        two_ne_zero).inv_tendsto_atTop.const_mul b).const_add 1
      simpa using (h2.sqrt).inv₀ (by simp)
    have h3 : Tendsto (fun s : ℝ => a⁻¹ * (s / √(s ^ 2 + b))) atTop (𝓝 a⁻¹) := by
      have h4 : Tendsto (fun s : ℝ => s / √(s ^ 2 + b)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with s hs
        have h5 : s ^ 2 + b = s ^ 2 * (1 + b * (s ^ 2)⁻¹) := by field_simp
        rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
        field_simp
      simpa using h4.const_mul a⁻¹
    exact (((hΦd a⁻¹).continuousAt.tendsto.comp h3)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s)
    (fun s _ => mul_nonneg (by have := hp s; positivity) (Real.exp_pos _).le) hlim]
  simp [hΦ]

/-- The potential of a Maxwellian as an integral over a finite interval. -/
private lemma rosenbluthH_eq_intervalIntegral (v : EuclideanSpace ℝ (Fin 3)) :
    rosenbluthH (thermalGaussian ha n u) v =
      n * (2 / √Real.pi) * ∫ t in (0 : ℝ)..a⁻¹, Real.exp (-(t ^ 2 * ‖v - u‖ ^ 2)) := by
  set f := thermalGaussian ha n u with hf
  rw [rosenbluthH_eq, kernelIntegral]
  have hae : ∀ᵐ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  have h1 (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) : ‖w‖⁻¹ • f (v - w) =
      2 / √Real.pi * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * f (v - w) := by
    rw [integral_mul_const, integral_exp_neg_sq_mul (norm_pos_iff.mpr hw), smul_eq_mul]
    field_simp
  rw [integral_congr_ae (hae.mono h1), integral_const_mul]
  have hint : Integrable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 3)) (s : ℝ) =>
      Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * f (v - w)) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have hfc := f.continuous
    rw [integrable_prod_iff (by
      refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop)]
    constructor
    · filter_upwards [hae] with w hw
      have h2 := (integrable_exp_neg_mul_sq (b := ‖w‖ ^ 2)
        (pow_pos (norm_pos_iff.mpr hw) 2)).integrableOn (s := Set.Ioi 0)
      refine (h2.mul_const (f (v - w))).congr (Eventually.of_forall fun s => ?_)
      simp only [Function.uncurry, neg_mul, mul_comm (‖w‖ ^ 2)]
    · have h2 := ((integrable_kernel_smul (integrable_weight_mul_inv_norm (by simp)) f
        v).norm.const_mul (√Real.pi / 2))
      refine h2.congr (hae.mono fun w hw => ?_)
      simp only [Function.uncurry, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [integral_mul_const, integral_exp_neg_sq_mul (norm_pos_iff.mpr hw), norm_smul, norm_inv,
        norm_norm]
      ring
  rw [integral_integral_swap hint]
  have h3 (s : ℝ) : ∫ w, Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * f (v - w) =
      n / a ^ 3 * ((√(s ^ 2 + (a ^ 2)⁻¹) ^ 3)⁻¹ *
        Real.exp (-(s ^ 2 * (a ^ 2)⁻¹ / (s ^ 2 + (a ^ 2)⁻¹) * ‖v - u‖ ^ 2))) := by
    have h4 (w : EuclideanSpace ℝ (Fin 3)) : Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) * f (v - w) =
        n / (√Real.pi * a) ^ 3 * (Real.exp (-(s ^ 2 * ‖w‖ ^ 2)) *
          Real.exp (-((a ^ 2)⁻¹ * ‖v - u - w‖ ^ 2))) := by
      rw [hf, thermalGaussian_apply, sub_right_comm, div_eq_inv_mul (‖v - u - w‖ ^ 2)]
      ring
    simp only [h4]
    rw [integral_const_mul, integral_exp_mul_exp (by positivity)]
    field_simp
  simp only [h3]
  rw [integral_const_mul, integral_substitution ha]
  have h5 (I : ℝ) : 2 / √Real.pi * (n / a ^ 3 * (a ^ 3 * I)) = n * (2 / √Real.pi) * I := by
    field_simp
  exact h5 _

/-- The potential of a Maxwellian is `n erf(x) / |v - u|` with `x = |v - u| / a`. -/
lemma rosenbluthH_thermalGaussian {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ u) :
    rosenbluthH (thermalGaussian ha n u) v = n * erf (‖v - u‖ / a) / ‖v - u‖ := by
  have hr : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := a⁻¹)
    (fun t => Real.exp (-t ^ 2)) hr
  simp only [mul_pow, zero_mul, smul_eq_mul] at h
  rw [rosenbluthH_eq_intervalIntegral, h, erf_def, inv_mul_eq_div]
  ring_nf

/-- The potential of a Maxwellian at the mean velocity. -/
lemma rosenbluthH_thermalGaussian_self :
    rosenbluthH (thermalGaussian ha n u) u = 2 * n / (√Real.pi * a) := by
  rw [rosenbluthH_eq_intervalIntegral]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    neg_zero, Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

/-!

## C. The gradient of the potential

-/

/-- The gradient of the potential of a Maxwellian. -/
lemma hasGradientAt_rosenbluthH_thermalGaussian {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ u) :
    HasGradientAt (rosenbluthH (thermalGaussian ha n u))
      (-(2 * n * chandrasekhar (‖v - u‖ / a) / (a ^ 2 * ‖v - u‖)) • (v - u)) v := by
  have hr : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have h1 : HasDerivAt (fun r => n * erf (r / a) / r)
      (-(2 * n * chandrasekhar (‖v - u‖ / a) / a ^ 2)) ‖v - u‖ := by
    have h2 := ((((hasDerivAt_erf (‖v - u‖ / a)).comp ‖v - u‖
      ((hasDerivAt_id ‖v - u‖).div_const a)).const_mul n).div (hasDerivAt_id ‖v - u‖) hr.ne')
    refine h2.congr_deriv ?_
    have ha0 := ha.ne'
    simp only [chandrasekhar, id, Function.comp]
    field_simp
    ring
  have h3 : HasFDerivAt (fun v => ‖v - u‖) (innerSL ℝ (‖v - u‖⁻¹ • (v - u))) v := by
    have h := HasFDerivAt.comp (g := fun g : EuclideanSpace ℝ (Fin 3) => ‖g‖)
      (f := fun v => v - u) v
      (hasFDerivAt_norm (sub_ne_zero.mpr hv)) ((hasFDerivAt_id v).sub_const u)
    exact h.congr_fderiv (by ext; simp)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.comp_hasFDerivAt v h3).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact rosenbluthH_thermalGaussian ha n u hw
  · ext w
    simp only [map_smul, map_sub, neg_smul, neg_apply, smul_apply, sub_apply, coe_innerSL_apply,
      smul_eq_mul, map_neg, toDual_apply_apply, neg_inj]
    field_simp

/-!

## D. The diffusion tensor

-/

/-- The gradient of a Maxwellian. -/
lemma gradient_thermalGaussian (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (thermalGaussian ha n u) v =
      (-(2 / a ^ 2 * thermalGaussian ha n u v)) • (v - u) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v - u‖ ^ 2)
      (2 • innerSL ℝ (v - u)) v := by
    simpa using ((hasFDerivAt_id v).sub_const u).norm_sq
  have h2 := ((h1.mul_const (a ^ 2)⁻¹).neg.exp).const_mul (n / (√Real.pi * a) ^ 3)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · simp only [thermalGaussian_apply, div_eq_mul_inv, Pi.neg_apply]
  · ext w
    simp [thermalGaussian_apply]
    ring_nf

/-- The diffusion tensor of a Maxwellian applied to the relative velocity is the gradient of the
potential `H` times `-a²`. -/
lemma velocityDiffusionTensor_thermalGaussian_sub (v : EuclideanSpace ℝ (Fin 3)) :
    velocityDiffusionTensor (thermalGaussian ha n u) v (v - u) =
      -(a ^ 2) • gradient (rosenbluthH (thermalGaussian ha n u)) v := by
  obtain ⟨h1, h2⟩ := integral_landauTensor_gradient (thermalGaussian ha n u) v
  have h3 (v' : EuclideanSpace ℝ (Fin 3)) :
      landauTensor (v - v') (gradient (thermalGaussian ha n u) v') =
        (-(2 / a ^ 2)) • (thermalGaussian ha n u v' • landauTensor (v - v')) (v - u) := by
    have h4 : v' - u = (v - u) - (v - v') := by abel
    rw [gradient_thermalGaussian, map_smul, h4, map_sub, landauTensor_apply_self, sub_zero,
      _root_.smul_apply, smul_smul]
    congr 1
    ring
  simp only [h3] at h2
  rw [integral_smul, ← ContinuousLinearMap.integral_apply
    (integrable_diffusion (thermalGaussian ha n u) v), ← velocityDiffusionTensor] at h2
  have h5 : velocityDiffusionTensor (thermalGaussian ha n u) v (v - u) =
      (-(a ^ 2 / 2)) • (-(2 / a ^ 2)) • velocityDiffusionTensor (thermalGaussian ha n u) v
        (v - u) := by
    rw [smul_smul, show -(a ^ 2 / 2) * -(2 / a ^ 2) = 1 by field_simp, one_smul]
  rw [h5, h2, smul_smul]
  congr 1
  ring

/-- The gradient of the potential of a Maxwellian vanishes at the mean velocity. -/
lemma gradient_rosenbluthH_thermalGaussian_self :
    gradient (rosenbluthH (thermalGaussian ha n u)) u = 0 := by
  have h := velocityDiffusionTensor_thermalGaussian_sub ha n u u
  rw [sub_self, map_zero, eq_comm, smul_eq_zero] at h
  exact h.resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne'))

/-- The eigenvalue of the diffusion tensor along the relative velocity. -/
lemma velocityDiffusionTensor_thermalGaussian_parallel {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ u) :
    velocityDiffusionTensor (thermalGaussian ha n u) v (v - u) =
      (2 * n * chandrasekhar (‖v - u‖ / a) / ‖v - u‖) • (v - u) := by
  have hr : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  rw [velocityDiffusionTensor_thermalGaussian_sub,
    (hasGradientAt_rosenbluthH_thermalGaussian ha n u hv).gradient, smul_smul]
  congr 1
  field_simp

/-- The Landau tensor commutes with linear isometries. -/
private lemma landauTensor_isometry
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w b : EuclideanSpace ℝ (Fin 3)) : landauTensor (R w) (R b) = R (landauTensor w b) := by
  simp [landauTensor_apply]

/-- The diffusion tensor of a Maxwellian is invariant under isometries that leave the relative
velocity fixed. -/
private lemma inner_diffusion_isometry
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hR : R (v - u) = v - u) (b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪R b, velocityDiffusionTensor (thermalGaussian ha n u) v (R c)⟫_ℝ =
      ⟪b, velocityDiffusionTensor (thermalGaussian ha n u) v c⟫_ℝ := by
  simp only [inner_velocityDiffusionTensor]
  have h1 (b c : EuclideanSpace ℝ (Fin 3)) :
      ∫ v', thermalGaussian ha n u v' * ⟪b, landauTensor (v - v') c⟫_ℝ =
        ∫ w, thermalGaussian ha n u (v - w) * ⟪b, landauTensor w c⟫_ℝ := by
    rw [← integral_sub_left_eq_self _ volume v]
    simp
  rw [h1, h1, ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h2 : ‖v - R w - u‖ = ‖v - w - u‖ := by
    rw [sub_right_comm, sub_right_comm v w]
    nth_rw 1 [← hR]
    rw [← map_sub, R.norm_map]
  simp only [landauTensor_isometry, LinearIsometryEquiv.inner_map_map, thermalGaussian_apply, h2]

/-- For `e` perpendicular to the relative velocity, the image of `e` under the diffusion tensor is
perpendicular to every vector that is perpendicular to `e`, by reflection in the plane perpendicular
to `e`. -/
private lemma inner_velocityDiffusionTensor_eq_zero {v e x : EuclideanSpace ℝ (Fin 3)}
    (he : ⟪v - u, e⟫_ℝ = 0) (hx : ⟪x, e⟫_ℝ = 0) :
    ⟪x, velocityDiffusionTensor (thermalGaussian ha n u) v e⟫_ℝ = 0 := by
  set R := Submodule.reflection (ℝ ∙ e)ᗮ with hR
  have hfix {y : EuclideanSpace ℝ (Fin 3)} (hy : ⟪y, e⟫_ℝ = 0) : R y = y :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hy)
  have h1 := inner_diffusion_isometry ha n u R (hfix he) x e
  rw [hfix hx, hR, Submodule.reflection_orthogonalComplement_singleton_eq_neg, map_neg,
    inner_neg_right] at h1
  linarith

/-- The quadratic form of the diffusion tensor is the same for all vectors of the same norm that are
perpendicular to the relative velocity. -/
private lemma inner_velocityDiffusionTensor_eq_of_norm_eq {v e f : EuclideanSpace ℝ (Fin 3)}
    (he : ⟪v - u, e⟫_ℝ = 0) (hf : ⟪v - u, f⟫_ℝ = 0) (hef : ‖e‖ = ‖f‖) :
    ⟪f, velocityDiffusionTensor (thermalGaussian ha n u) v f⟫_ℝ =
      ⟪e, velocityDiffusionTensor (thermalGaussian ha n u) v e⟫_ℝ := by
  have h1 := inner_diffusion_isometry ha n u (Submodule.reflection (ℝ ∙ (e - f))ᗮ)
    (Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (by rw [inner_sub_right, he, hf, sub_zero]))) e e
  rwa [Submodule.reflection_sub hef] at h1

/-- Two perpendicular vectors that are not zero determine the first two directions of an orthonormal
basis of the velocity space. -/
private lemma exists_orthonormalBasis_of_inner_eq_zero {c e : EuclideanSpace ℝ (Fin 3)}
    (hc : c ≠ 0) (he0 : e ≠ 0) (he : ⟪c, e⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 0 = ‖c‖⁻¹ • c ∧ b 1 = ‖e‖⁻¹ • e := by
  have hr : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hen : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he0
  have h1 : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict
      ![‖c‖⁻¹ • c, ‖e‖⁻¹ • e, (0 : EuclideanSpace ℝ (Fin 3))]) := by
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · simp [norm_smul, hr]
      · simp [norm_smul, hen]
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · simp [real_inner_smul_left, real_inner_smul_right, he]
      · simp [real_inner_smul_right, real_inner_comm, he]
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

/-- The eigenvalue of the diffusion tensor in the plane perpendicular to the relative velocity. -/
lemma velocityDiffusionTensor_thermalGaussian_perp {v e : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ u) (he : ⟪v - u, e⟫_ℝ = 0) :
    velocityDiffusionTensor (thermalGaussian ha n u) v e =
      (n * (erf (‖v - u‖ / a) - chandrasekhar (‖v - u‖ / a)) / ‖v - u‖) • e := by
  set D := velocityDiffusionTensor (thermalGaussian ha n u) v with hD
  set c := v - u with hc
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hv
  have hr : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  have hen : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he0
  -- An orthonormal basis with the axis and the direction of `e`.
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_inner_eq_zero hc0 he0 he
  have hperp (i : Fin 3) (hi : i ≠ 0) : ⟪c, b i⟫_ℝ = 0 := by
    have h1 : ⟪b 0, b i⟫_ℝ = 0 := b.orthonormal.2 hi.symm
    rw [hb.1, real_inner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hr)
  -- The trace of the tensor is the Laplacian of the potential `G`.
  have htrace : ⟪b 0, D (b 0)⟫_ℝ + 2 * ⟪b 1, D (b 1)⟫_ℝ =
      2 * rosenbluthH (thermalGaussian ha n u) v := by
    rw [← laplacian_rosenbluthG, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    simp only [iteratedFDeriv_two_apply, Fin.sum_univ_three]
    have h1 (i : Fin 3) : fderiv ℝ (fderiv ℝ (rosenbluthG (thermalGaussian ha n u))) v
        (![b i, b i] 0) (![b i, b i] 1) = ⟪b i, D (b i)⟫_ℝ := fderiv_fderiv_rosenbluthG _ _ _ _
    rw [h1, h1, h1, inner_velocityDiffusionTensor_eq_of_norm_eq ha n u (hperp 1 (by decide))
      (hperp 2 (by decide)) (by rw [b.norm_eq_one, b.norm_eq_one])]
    ring
  have hpar : ⟪b 0, D (b 0)⟫_ℝ = 2 * n * chandrasekhar (‖c‖ / a) / ‖c‖ := by
    have h1 : D (b 0) = (2 * n * chandrasekhar (‖c‖ / a) / ‖c‖) • b 0 := by
      rw [hb.1, map_smul, hD, hc, velocityDiffusionTensor_thermalGaussian_parallel ha n u hv,
        smul_comm]
    rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
    ring
  rw [hpar, rosenbluthH_thermalGaussian ha n u hv] at htrace
  -- The components of `D e`.
  have hDe : D (b 1) = (n * (erf (‖c‖ / a) - chandrasekhar (‖c‖ / a)) / ‖c‖) • b 1 := by
    refine b.repr.injective (PiLp.ext fun i => ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_smul_right]
    by_cases hi : i = 1
    · subst hi
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
      rw [← hc] at htrace
      linear_combination htrace / 2
    · have h1 : ⟪b i, b 1⟫_ℝ = 0 := b.orthonormal.2 hi
      rw [inner_velocityDiffusionTensor_eq_zero ha n u (hperp 1 (by decide)) h1, h1, mul_zero]
  have h1 : e = ‖e‖ • b 1 := by rw [hb.2, smul_smul, mul_inv_cancel₀ hen, one_smul]
  rw [h1, map_smul, hDe, smul_comm]

/-!

## E. Small and large speed

-/

/-- For small speed the Chandrasekhar function is proportional to the speed. -/
lemma tendsto_chandrasekhar_div :
    Tendsto (fun x => chandrasekhar x / x) (𝓝[>] 0) (𝓝 (2 / (3 * √Real.pi))) := by
  have h1 : Tendsto (fun x : ℝ => (erf x - x * (2 / √Real.pi * Real.exp (-x ^ 2))) / (2 * x ^ 3))
      (𝓝[>] 0) (𝓝 (2 / (3 * √Real.pi))) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun x =>
      2 * x ^ 2 * (2 / √Real.pi * Real.exp (-x ^ 2))) (g' := fun x => 6 * x ^ 2)
      (Eventually.of_forall hasDerivAt_erf_sub) (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_
    · refine ((hasDerivAt_pow 3 x).const_mul 2).congr_deriv ?_
      norm_num
      ring
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0 : ℝ) < x := hx
      positivity
    · have h := (hasDerivAt_erf_sub 0).continuousAt.tendsto
      simp only [erf_zero, zero_mul, sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have h : Continuous fun x : ℝ => 2 * x ^ 3 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · have h : Continuous fun x : ℝ => 2 / (3 * √Real.pi) * Real.exp (-x ^ 2) := by fun_prop
      have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
        mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0 : ℝ) < x := hx
      field_simp
      ring
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : (0 : ℝ) < x := hx
  rw [chandrasekhar]
  field_simp

/-- For large speed the Chandrasekhar function decreases like `1 / (2 x²)`. -/
lemma tendsto_sq_mul_chandrasekhar :
    Tendsto (fun x => x ^ 2 * chandrasekhar x) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 0] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      rw [pow_one]
      gcongr
      nlinarith
  have h3 := (tendsto_erf_atTop.sub (h1.const_mul (2 / √Real.pi))).div_const 2
  rw [mul_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [chandrasekhar]
  field_simp

/-- For small speed the perpendicular eigenvalue tends to the same limit as the parallel one. -/
lemma tendsto_erf_sub_chandrasekhar_div :
    Tendsto (fun x => (erf x - chandrasekhar x) / x) (𝓝[>] 0) (𝓝 (2 * (2 / (3 * √Real.pi)))) := by
  have h1 : Tendsto (fun x => erf x / x) (𝓝[>] 0) (𝓝 (2 / √Real.pi)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_erf 0)).mono_left
      (nhdsWithin_mono 0 fun x hx => (Set.mem_Ioi.mp hx).ne')
    have h0 : slope erf 0 = fun x => erf x / x := by
      funext x
      rw [slope_def_field, erf_zero, sub_zero, sub_zero]
    simpa [h0] using h
  have h2 := h1.sub tendsto_chandrasekhar_div
  have h3 : 2 / √Real.pi - 2 / (3 * √Real.pi) = 2 * (2 / (3 * √Real.pi)) := by
    field_simp
    ring
  rw [h3] at h2
  refine h2.congr fun x => ?_
  ring

/-- For large speed the perpendicular eigenvalue is that of field particles at rest. -/
lemma tendsto_erf_sub_chandrasekhar :
    Tendsto (fun x => erf x - chandrasekhar x) atTop (𝓝 1) := by
  have h1 := tendsto_sq_mul_chandrasekhar.mul
    (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop
  have h2 : Tendsto chandrasekhar atTop (𝓝 0) := by
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.inv_apply]
    field_simp
  simpa using tendsto_erf_atTop.sub h2

end Plasma
