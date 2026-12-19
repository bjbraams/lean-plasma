/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.NewtonPotential
public import Alpha.Plasma.Collisions.LandauOperator
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
/-!

# Rosenbluth potentials

The drag and diffusion of a test particle follow from two potentials of the background.

## i. Overview

The collisions of a test particle with particles of distribution function `f` are described by the
two potentials
`H(v) = ∫ f(v') / |v - v'| dv'` and `G(v) = ∫ |v - v'| f(v') dv'`.
They satisfy `Δ H = -4π f` and `Δ G = 2 H`. The second derivative of `G` is the tensor
`D(v) = ∫ f(v') U(v - v') dv'`, where `U` is the Landau tensor. It is the tensor of velocity
diffusion up to a constant factor. The divergence of this tensor is `2 ∇H`.

With these relations the velocity flux of the Landau operator becomes
`J_ab = D_b ∇f_a / m_a - 2 f_a ∇H_b / m_b`.
The first term is diffusion. The second term is dynamical friction, and it is inversely
proportional to the mass of the field particles. The operator is the divergence of this flux, up to
a constant. The results are for Schwartz functions, which are smooth and decay with their
derivatives faster than any power of the speed.

## ii. Key results

- `Plasma.rosenbluthH`, `Plasma.rosenbluthG` : The two potentials.
- `Plasma.velocityDiffusionTensor` : The integral of the Landau tensor with `f`.
- `Plasma.laplacian_rosenbluthH`, `Plasma.laplacian_rosenbluthG` : The Laplacians.
- `Plasma.fderiv_fderiv_rosenbluthG` : The second derivative of `G`.
- `Plasma.integral_landauTensor_gradient` : The divergence of the diffusion tensor.
- `Plasma.integral_landauFlux` : The flux as diffusion and friction.
- `Plasma.landauCollisionRate_eq_integral` : The weak form of the operator for test particles.

## iii. Table of contents

- A. The potentials
- B. The diffusion tensor
- C. The divergence of the diffusion tensor
- D. Friction and diffusion

## iv. References

* M. N. Rosenbluth, W. M. MacDonald and D. L. Judd, Fokker-Planck equation for an inverse-square
  force. [ref: rosenbluth_macdonald_judd_1957]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 35, for the two
  potentials. The potential `H` there has the additional factor `1 + m_a / m_b`.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Laplacian LineDeriv SchwartzMap

/-!

## A. The potentials

-/

/-- The potential `H(v) = ∫ f(v') / |v - v'| dv'`. -/
noncomputable def rosenbluthH (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ℝ :=
  ∫ v', ‖v - v'‖⁻¹ * f v'

/-- The potential `G(v) = ∫ |v - v'| f(v') dv'`. -/
noncomputable def rosenbluthG (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ℝ :=
  ∫ v', ‖v - v'‖ * f v'

/-- The potential `H` as an integral over the relative velocity. -/
lemma rosenbluthH_eq (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    rosenbluthH f = kernelIntegral volume (fun w => ‖w‖⁻¹) f := by
  funext v
  have h := integral_sub_left_eq_self (fun w => ‖w‖⁻¹ * f (v - w)) volume v
  simpa [rosenbluthH, kernelIntegral] using h

/-- The potential `G` as an integral over the relative velocity. -/
lemma rosenbluthG_eq (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    rosenbluthG f = kernelIntegral volume (fun w => ‖w‖) f := by
  funext v
  have h := integral_sub_left_eq_self (fun w => ‖w‖ * f (v - w)) volume v
  simpa [rosenbluthG, kernelIntegral] using h

/-- The potential `H` satisfies the Poisson equation. -/
lemma laplacian_rosenbluthH (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (v : EuclideanSpace ℝ (Fin 3)) :
    Δ (rosenbluthH f) v = -(4 * Real.pi) * f v := by
  rw [rosenbluthH_eq, laplacian_kernelIntegral_inv_norm (by simp)]

/-- The Laplacian of `G` is twice the potential `H`. -/
lemma laplacian_rosenbluthG (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (v : EuclideanSpace ℝ (Fin 3)) :
    Δ (rosenbluthG f) v = 2 * rosenbluthH f v := by
  rw [rosenbluthG_eq, rosenbluthH_eq, laplacian_kernelIntegral_norm (by simp)]

/-- The potential `H` is differentiable. -/
lemma differentiable_rosenbluthH (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    Differentiable ℝ (rosenbluthH f) := by
  rw [rosenbluthH_eq]
  exact fun v =>
    (hasFDerivAt_kernelIntegral (integrable_weight_mul_inv_norm (by simp)) f v).differentiableAt

/-!

## B. The diffusion tensor

-/

/-- The tensor `∫ f(v') U(v - v') dv'` of velocity diffusion, without the constant factor. -/
noncomputable def velocityDiffusionTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∫ v', f v' • landauTensor (v - v')

/-- The integral of a Schwartz function with the inverse of the relative speed converges. -/
lemma integrable_inv_norm_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), F)) (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun v' => ‖v - v'‖⁻¹ • f v' := by
  have h := (integrable_kernel_smul (integrable_weight_mul_inv_norm (by simp)) f v).comp_sub_left v
  simpa using h

/-- The Landau tensor is a measurable function of the second velocity. -/
private lemma aestronglyMeasurable_landauTensor (v : EuclideanSpace ℝ (Fin 3)) :
    AEStronglyMeasurable fun v' : EuclideanSpace ℝ (Fin 3) => landauTensor (v - v') :=
  (locallyIntegrable_landauTensor (by simp) volume).aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_left volume v)

/-- The integrand of the diffusion tensor is integrable. -/
lemma integrable_diffusion (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (v : EuclideanSpace ℝ (Fin 3)) : Integrable fun v' => f v' • landauTensor (v - v') := by
  refine (integrable_inv_norm_smul f v).mono
    (f.continuous.aestronglyMeasurable.smul (aestronglyMeasurable_landauTensor v))
      (Filter.Eventually.of_forall fun v' => ?_)
  rw [norm_smul, norm_smul, norm_inv, norm_norm, mul_comm]
  gcongr
  exact norm_landauTensor_le _

/-- The components of the Landau tensor. -/
private lemma inner_landauTensor (a b w : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, landauTensor w b⟫_ℝ = ‖w‖⁻¹ * (⟪a, b⟫_ℝ - ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ / ‖w‖ ^ 2) := by
  rw [landauTensor_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm a w]
  ring

/-- The components of the diffusion tensor. -/
lemma inner_velocityDiffusionTensor (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (v a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, velocityDiffusionTensor f v b⟫_ℝ = ∫ v', f v' * ⟪a, landauTensor (v - v') b⟫_ℝ := by
  rw [velocityDiffusionTensor, ContinuousLinearMap.integral_apply (integrable_diffusion f v),
    ← integral_inner (((integrable_diffusion f v).apply_continuousLinearMap b))]
  simp [real_inner_smul_right]

/-- The second derivative of the potential `G` is the diffusion tensor. -/
lemma fderiv_fderiv_rosenbluthG (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (v a b : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (rosenbluthG f)) v a b = ⟪a, velocityDiffusionTensor f v b⟫_ℝ := by
  rw [rosenbluthG_eq, fderiv_fderiv_kernelIntegral_norm (by simp), inner_velocityDiffusionTensor,
    kernelIntegral, ← integral_sub_left_eq_self _ volume v]
  simp only [inner_landauTensor, sub_sub_cancel, smul_eq_mul]
  simp only [mul_comm]

/-!

## C. The divergence of the diffusion tensor

-/

/-- The integral of the Landau tensor with the gradient of `f` is the divergence of the diffusion
tensor. It is twice the gradient of the potential `H`. -/
lemma integral_landauTensor_gradient (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v' => landauTensor (v - v') (gradient f v')) ∧
      ∫ v', landauTensor (v - v') (gradient f v') = (2 : ℝ) • gradient (rosenbluthH f) v := by
  have hgrad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (fderivCLM ℝ _ ℝ f).continuous
  have hint : Integrable fun v' => landauTensor (v - v') (gradient f v') := by
    refine (integrable_inv_norm_smul (fderivCLM ℝ _ ℝ f) v).mono
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (aestronglyMeasurable_landauTensor v) hgrad.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v' => ?_)
    rw [norm_smul, norm_inv, norm_norm]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖gradient f v'‖ = ‖fderivCLM ℝ _ ℝ f v'‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map, fderivCLM_apply]
    rw [h1]
    gcongr
    exact norm_landauTensor_le _
  refine ⟨hint, ext_inner_left ℝ fun a => ?_⟩
  set e := EuclideanSpace.basisFun (Fin 3) ℝ with he
  have hK := integrable_weight_mul_norm (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  have hH := integrable_weight_mul_inv_norm (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  have hexp (v' : EuclideanSpace ℝ (Fin 3)) : ⟪a, landauTensor (v - v') (gradient f v')⟫_ℝ =
      ∑ i, (∂_{e i} f) v' * ⟪a, landauTensor (v - v') (e i)⟫_ℝ := by
    have h1 : gradient f v' = ∑ i, (∂_{e i} f) v' • e i := by
      conv_lhs => rw [← e.sum_repr (gradient f v')]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.repr_apply_apply, lineDerivOp_apply_eq_fderiv, real_inner_comm, gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [h1, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right]
  have hi (i : Fin 3) : Integrable fun v' =>
      (∂_{e i} f) v' * ⟪a, landauTensor (v - v') (e i)⟫_ℝ := by
    have h := Integrable.const_inner (𝕜 := ℝ) a
      ((integrable_diffusion (∂_{e i} f) v).apply_continuousLinearMap (e i))
    simpa [real_inner_smul_right] using h
  have hcomm (i : Fin 3) : ∂_{a} (∂_{e i} (∂_{e i} f)) = ∂_{e i} (∂_{e i} (∂_{a} f)) := by
    rw [lineDerivOp_comm (∂_{e i} f) a, lineDerivOp_comm f a]
  rw [← integral_inner hint, integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finsetSum _ fun i _ => hi i]
  simp only [← inner_velocityDiffusionTensor, ← fderiv_fderiv_rosenbluthG, rosenbluthG_eq,
    fderiv_fderiv_kernelIntegral hK, hcomm]
  rw [← laplacian_kernelIntegral hK e, laplacian_kernelIntegral_norm (by simp), rosenbluthH_eq,
    real_inner_smul_right, gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    fderiv_kernelIntegral hH]

/-!

## D. Friction and diffusion

-/

/-- The flux in velocity space that is due to collisions with all particles of species `b`. The
first term is diffusion and the second term is dynamical friction. -/
lemma integral_landauFlux (a b : ChargedParticle) (fa : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fb : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ v', landauFlux a b fa fb v v' =
      (1 / a.mass) • velocityDiffusionTensor fb v (gradient fa v) -
        (2 * fa v / b.mass) • gradient (rosenbluthH fb) v := by
  obtain ⟨h1, h2⟩ := integral_landauTensor_gradient fb v
  have h3 := (integrable_diffusion fb v).apply_continuousLinearMap (gradient fa v)
  have h4 (v' : EuclideanSpace ℝ (Fin 3)) : landauFlux a b fa fb v v' =
      (1 / a.mass) • (fb v' • landauTensor (v - v')) (gradient fa v) -
        (fa v / b.mass) • landauTensor (v - v') (gradient fb v') := by
    rw [landauFlux, map_sub, map_smul, map_smul, _root_.smul_apply, smul_smul]
    congr 2
    ring
  simp only [h4]
  refine (integral_sub (h3.smul (1 / a.mass)) (h1.smul (fa v / b.mass))).trans ?_
  simp only [Pi.smul_apply]
  rw [integral_smul, integral_smul, h2,
    velocityDiffusionTensor, ContinuousLinearMap.integral_apply (integrable_diffusion fb v),
    smul_smul]
  congr 2
  ring

/-- The weak form of the operator for test particles. The rate of change of the integral of `h` with
the distribution function of species `a` is the integral of the flux with the gradient of `h`. -/
lemma landauCollisionRate_eq_integral (a b : ChargedParticle) (κ : ℝ)
    {fa h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (fb : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (hint : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪(1 / a.mass) • gradient h p.1, landauFlux a b fa fb p.1 p.2⟫_ℝ) :
    landauCollisionRate a b κ fa fb h = -κ * ∫ v, ⟪(1 / a.mass) • gradient h v,
      (1 / a.mass) • velocityDiffusionTensor fb v (gradient fa v) -
        (2 * fa v / b.mass) • gradient (rosenbluthH fb) v⟫_ℝ := by
  rw [landauCollisionRate, Measure.volume_eq_prod, integral_prod _ hint]
  congr 2
  funext v
  obtain ⟨h1, -⟩ := integral_landauTensor_gradient fb v
  have h3 := (integrable_diffusion fb v).apply_continuousLinearMap (gradient fa v)
  have h4 : Integrable fun v' => landauFlux a b fa fb v v' := by
    refine ((h3.smul (1 / a.mass)).sub (h1.smul (fa v / b.mass))).congr
      (Filter.Eventually.of_forall fun v' => ?_)
    simp only [landauFlux, map_sub, map_smul, _root_.smul_apply, smul_smul, Pi.sub_apply,
      Pi.smul_apply]
    congr 2
    ring
  rw [← integral_landauFlux a b fa fb v]
  exact integral_inner (𝕜 := ℝ) h4 ((1 / a.mass) • gradient h v)

end Plasma
