/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.SurfaceAverage
public import Alpha.Plasma.Transport.RadialBalance
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!

# The balance averaged over magnetic surfaces

The derivation of one-dimensional balance equations from a local conservation law.

## i. Overview

A conserved quantity with the volume density `u`, the flux `Γ` and the source `S` obeys
`∂u/∂t + ∇ ⬝ Γ = S`. Let `r` label fixed nested toroidal surfaces and `θ` and `ζ` be angles with the
Jacobian `J (r, θ, ζ)`. In terms of the contravariant components `Γ^r`, `Γ^θ` and `Γ^ζ` the equation
is

`J ∂u/∂t + ∂(J Γ^r)/∂r + ∂(J Γ^θ)/∂θ + ∂(J Γ^ζ)/∂ζ = J S`.

The average over the angles removes the two derivatives within the surface. With the derivative
`V'(r) = ∫ J dθ dζ` of the volume this gives the radial equation

`∂(V' ⟨u⟩)/∂t + ∂(V' ⟨Γ^r⟩)/∂r = V' ⟨S⟩`.

If the averaged flux is `-D ∂u/∂r` with a positive diffusivity `D` and the boundary is insulating,
the quantity `∫ V' u² dr / 2` decreases in time.

## ii. Key results

- `Plasma.IsLocalBalance` : The local balance equation.
- `Plasma.IsLocalBalance.radial_balance` : The balance of the surface averages.
- `Plasma.IsLocalBalance.isRadialBalance` : The averages satisfy the radial balance equation.
- `Plasma.hasDerivAt_integral_sq_of_diffusion` : The dissipation by radial diffusion.

## iii. Table of contents

- A. The local balance
- B. The average over a surface
- C. Dissipation

## iv. References

* F. L. Hinton and R. D. Hazeltine, Theory of plasma transport in toroidal confinement systems.
  [ref: hinton_hazeltine_1976]
* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The local balance

-/

/-- The density `u`, the source `S` and the contravariant components `Γr`, `Γθ` and `Γζ` of the flux
are functions of the time, the surface label and the two angles. The Jacobian is `J`. The components
of the flux within the surface and the Jacobian are periodic in the angles. -/
structure IsLocalBalance (J : ℝ → ℝ → ℝ → ℝ) (u Γr Γθ Γζ S : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- The Jacobian is continuously differentiable. -/
  contDiff_jacobian : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => J p.1 p.2.1 p.2.2
  /-- The density is continuously differentiable. -/
  contDiff_density : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2.1 p.2.2.2
  /-- The radial component of the flux is continuously differentiable. -/
  contDiff_radial : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => Γr p.1 p.2.1 p.2.2.1 p.2.2.2
  /-- The poloidal component of the flux is continuously differentiable. -/
  contDiff_poloidal : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => Γθ p.1 p.2.1 p.2.2.1 p.2.2.2
  /-- The toroidal component of the flux is continuously differentiable. -/
  contDiff_toroidal : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => Γζ p.1 p.2.1 p.2.2.1 p.2.2.2
  /-- The poloidal component of the flux is periodic in the poloidal angle. -/
  periodic_poloidal : ∀ t r θ ζ, J r (θ + 2 * Real.pi) ζ * Γθ t r (θ + 2 * Real.pi) ζ =
    J r θ ζ * Γθ t r θ ζ
  /-- The toroidal component of the flux is periodic in the toroidal angle. -/
  periodic_toroidal : ∀ t r θ ζ, J r θ (ζ + 2 * Real.pi) * Γζ t r θ (ζ + 2 * Real.pi) =
    J r θ ζ * Γζ t r θ ζ
  /-- The balance equation. -/
  balance : ∀ t r θ ζ, J r θ ζ * deriv (fun t => u t r θ ζ) t +
    deriv (fun r => J r θ ζ * Γr t r θ ζ) r + deriv (fun θ => J r θ ζ * Γθ t r θ ζ) θ +
      deriv (fun ζ => J r θ ζ * Γζ t r θ ζ) ζ = J r θ ζ * S t r θ ζ

/-!

## B. The average over a surface

-/

/-- The product of the volume derivative `V' = ∫ J dθ dζ` and the surface average is the integral
with the weight `J`. -/
lemma angleIntegral_mul_surfaceAverage {J : ℝ → ℝ → ℝ} (hJ : angleIntegral J ≠ 0)
    (f : ℝ → ℝ → ℝ) :
    angleIntegral J * surfaceAverage J f = angleIntegral fun θ ζ => J θ ζ * f θ ζ := by
  rw [surfaceAverage, mul_div_cancel₀ _ hJ]
  simp only [mul_comm]

/-- Differentiation under an integral over an interval. -/
private lemma hasDerivAt_intervalIntegral {F F' : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F')) (hd : ∀ x y, HasDerivAt (fun x => F x y) (F' x y) x)
    (a b x : ℝ) : HasDerivAt (fun x => ∫ y in a..b, F x y) (∫ y in a..b, F' x y) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun s => (hF.comp (by fun_prop : Continuous fun y : ℝ =>
      (s, y))).aestronglyMeasurable)
    ((hF.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _)
    (hF'.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).aestronglyMeasurable
    (.of_forall fun y hy s hs => hC (s, y) ⟨Metric.ball_subset_closedBall hs,
      uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const (.of_forall fun y _ s _ => hd s y)).2

/-- The partial derivative of a function of three variables with respect to the first one. -/
private lemma hasDerivAt_first {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (x θ ζ : ℝ) :
    HasDerivAt (fun x => F x θ ζ)
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (x, θ, ζ) (1, 0, 0)) x :=
  (hF.differentiable one_ne_zero (x, θ, ζ)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, θ, ζ)) x
    ((hasDerivAt_id x).prodMk ((hasDerivAt_const x θ).prodMk (hasDerivAt_const x ζ)))

/-- The partial derivative with respect to the first variable is continuous. -/
private lemma continuous_first {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    Continuous fun p : ℝ × ℝ × ℝ => deriv (fun x => F x p.2.1 p.2.2) p.1 := by
  simp only [fun p : ℝ × ℝ × ℝ => (hasDerivAt_first hF p.1 p.2.1 p.2.2).deriv]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The integral over the angles is differentiated under the integral sign. -/
lemma hasDerivAt_angleIntegral {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (x : ℝ) :
    HasDerivAt (fun x => angleIntegral (F x))
      (angleIntegral fun θ ζ => deriv (fun x => F x θ ζ) x) x := by
  have hc {G : ℝ → ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :
      Continuous (Function.uncurry fun x θ => ∫ ζ in (0 : ℝ)..2 * Real.pi, G x θ ζ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) ζ => G p.1 p.2 ζ)
      (hG.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))) _ _
  have hcF := hF.continuous
  have hcF' := continuous_first hF
  refine hasDerivAt_intervalIntegral (hc hcF) (hc (G := fun x θ ζ => deriv (fun x => F x θ ζ) x)
    hcF') (fun x θ => ?_) _ _ x
  exact hasDerivAt_intervalIntegral (F := fun x ζ => F x θ ζ)
    (F' := fun x ζ => deriv (fun x => F x θ ζ) x)
    (hcF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, θ, p.2)))
    (hcF'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, θ, p.2)))
    (fun x ζ => (hasDerivAt_first hF x θ ζ).differentiableAt.hasDerivAt) _ _ x

/-- The integral over the angles of a derivative with respect to the second angle is zero. -/
private lemma angleIntegral_deriv_second {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hp : ∀ θ ζ, F θ (ζ + 2 * Real.pi) = F θ ζ) :
    angleIntegral (fun θ ζ => deriv (F θ) ζ) = 0 := by
  have h1 (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, deriv (F θ) ζ = 0 := by
    have hθ : ContDiff ℝ 1 (F θ) := hF.comp (by fun_prop : ContDiff ℝ 1 fun ζ : ℝ => (θ, ζ))
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun ζ _ => hθ.differentiable one_ne_zero ζ)
      ((hθ.continuous_deriv le_rfl).intervalIntegrable _ _)]
    have := hp θ 0
    rw [zero_add] at this
    rw [this, sub_self]
  simp only [angleIntegral, h1, intervalIntegral.integral_zero]

/-- The integral over two angles does not depend on the order. -/
private lemma angleIntegral_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    angleIntegral F = angleIntegral fun ζ θ => F θ ζ := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The integral over the angles of a derivative with respect to the first angle is zero. -/
private lemma angleIntegral_deriv_first {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hp : ∀ θ ζ, F (θ + 2 * Real.pi) ζ = F θ ζ) :
    angleIntegral (fun θ ζ => deriv (fun θ => F θ ζ) θ) = 0 := by
  rw [angleIntegral_swap (contDiff_deriv_fst (n := 0) (by rwa [zero_add])).continuous]
  exact angleIntegral_deriv_second (F := fun ζ θ => F θ ζ)
    (hF.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.2, p.1))) fun ζ θ => hp θ ζ

/-- The integral over the angles of a sum of continuous functions. -/
private lemma angleIntegral_add {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    angleIntegral (fun θ ζ => F θ ζ + G θ ζ) = angleIntegral F + angleIntegral G := by
  have hl {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (θ : ℝ) :
      IntervalIntegrable (F θ) volume 0 (2 * Real.pi) :=
    (hF.comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))).intervalIntegrable _ _
  have ho {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
      IntervalIntegrable (fun θ => ∫ ζ in (0 : ℝ)..2 * Real.pi, F θ ζ) volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
      ).intervalIntegrable _ _
  simp only [angleIntegral, intervalIntegral.integral_add (hl hF _) (hl hG _)]
  exact intervalIntegral.integral_add (ho hF) (ho hG)

namespace IsLocalBalance

variable {J : ℝ → ℝ → ℝ → ℝ} {u Γr Γθ Γζ S : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The balance of the surface averages. The derivatives within the surface do not contribute. -/
lemma radial_balance (h : IsLocalBalance J u Γr Γθ Γζ S) (t r : ℝ) :
    deriv (fun t => angleIntegral fun θ ζ => J r θ ζ * u t r θ ζ) t +
      deriv (fun r => angleIntegral fun θ ζ => J r θ ζ * Γr t r θ ζ) r =
        angleIntegral fun θ ζ => J r θ ζ * S t r θ ζ := by
  have hJ := h.contDiff_jacobian
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => J r p.2.1 p.2.2 * u p.1 r p.2.1 p.2.2 :=
    (hJ.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (r, p.2.1, p.2.2))).mul
      (h.contDiff_density.comp
        (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (p.1, r, p.2.1, p.2.2)))
  have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => J p.1 p.2.1 p.2.2 * Γr t p.1 p.2.1 p.2.2 :=
    hJ.mul (h.contDiff_radial.comp
      (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (t, p.1, p.2.1, p.2.2)))
  have hJr : ContDiff ℝ 1 fun p : ℝ × ℝ => J r p.1 p.2 :=
    hJ.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (r, p.1, p.2))
  have h3 : ContDiff ℝ 1 fun p : ℝ × ℝ => J r p.1 p.2 * Γθ t r p.1 p.2 :=
    hJr.mul (h.contDiff_poloidal.comp
      (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (t, r, p.1, p.2)))
  have h4 : ContDiff ℝ 1 fun p : ℝ × ℝ => J r p.1 p.2 * Γζ t r p.1 p.2 :=
    hJr.mul (h.contDiff_toroidal.comp
      (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (t, r, p.1, p.2)))
  -- The derivatives within the surface have the average zero.
  have hc3 : Continuous (Function.uncurry fun θ ζ => deriv (fun θ => J r θ ζ * Γθ t r θ ζ) θ) :=
    (contDiff_deriv_fst (n := 0) (f := fun θ ζ => J r θ ζ * Γθ t r θ ζ)
      (by rw [zero_add]; exact h3)).continuous
  have hc4 : Continuous (Function.uncurry fun θ ζ => deriv (fun ζ => J r θ ζ * Γζ t r θ ζ) ζ) :=
    (contDiff_deriv_snd (n := 0) (f := fun θ ζ => J r θ ζ * Γζ t r θ ζ)
      (by rw [zero_add]; exact h4)).continuous
  have h5 : angleIntegral (fun θ ζ => deriv (fun θ => J r θ ζ * Γθ t r θ ζ) θ) = 0 :=
    angleIntegral_deriv_first (F := fun θ ζ => J r θ ζ * Γθ t r θ ζ) h3
      fun θ ζ => h.periodic_poloidal t r θ ζ
  have h6 : angleIntegral (fun θ ζ => deriv (fun ζ => J r θ ζ * Γζ t r θ ζ) ζ) = 0 :=
    angleIntegral_deriv_second (F := fun θ ζ => J r θ ζ * Γζ t r θ ζ) h4
      fun θ ζ => h.periodic_toroidal t r θ ζ
  have hc1 : Continuous (Function.uncurry fun θ ζ => deriv (fun t => J r θ ζ * u t r θ ζ) t) :=
    (continuous_first (F := fun t θ ζ => J r θ ζ * u t r θ ζ) h1).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
  have hc2 : Continuous (Function.uncurry fun θ ζ => deriv (fun r => J r θ ζ * Γr t r θ ζ) r) :=
    (continuous_first (F := fun r θ ζ => J r θ ζ * Γr t r θ ζ) h2).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (r, p.1, p.2))
  rw [(hasDerivAt_angleIntegral (F := fun t θ ζ => J r θ ζ * u t r θ ζ) h1 t).deriv,
    (hasDerivAt_angleIntegral (F := fun r θ ζ => J r θ ζ * Γr t r θ ζ) h2 r).deriv]
  have h7 (θ ζ : ℝ) : J r θ ζ * S t r θ ζ = deriv (fun t => J r θ ζ * u t r θ ζ) t +
      deriv (fun r => J r θ ζ * Γr t r θ ζ) r + deriv (fun θ => J r θ ζ * Γθ t r θ ζ) θ +
        deriv (fun ζ => J r θ ζ * Γζ t r θ ζ) ζ := by
    rw [deriv_const_mul_field, h.balance]
  simp only [h7]
  rw [angleIntegral_add (F := fun θ ζ => deriv (fun t => J r θ ζ * u t r θ ζ) t +
      deriv (fun r => J r θ ζ * Γr t r θ ζ) r + deriv (fun θ => J r θ ζ * Γθ t r θ ζ) θ)
      ((hc1.add hc2).add hc3) hc4,
    angleIntegral_add (F := fun θ ζ => deriv (fun t => J r θ ζ * u t r θ ζ) t +
      deriv (fun r => J r θ ζ * Γr t r θ ζ) r) (hc1.add hc2) hc3, angleIntegral_add hc1 hc2,
    h5, h6, add_zero, add_zero]

/-- The average of a function of two parameters and the angles is continuously differentiable. -/
private lemma contDiff_average {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ContDiff ℝ 1 (Function.uncurry fun t r => angleIntegral (F t r)) := by
  have h1 : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ =>
      ∫ ζ in (0 : ℝ)..2 * Real.pi, F p.1.1 p.1.2 p.2 ζ :=
    ContDiff.parametric_intervalIntegral (n := 1)
      (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2)
      (hF.comp (by fun_prop :
        ContDiff ℝ 1 fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.1.2, q.1.2, q.2)))
  exact ContDiff.parametric_intervalIntegral (n := 1)
    (f := fun q : (ℝ × ℝ) × ℝ => ∫ ζ in (0 : ℝ)..2 * Real.pi, F q.1.1 q.1.2 q.2 ζ) h1

/-- The contents `V' ⟨u⟩`, the fluxes `V' ⟨Γ^r⟩` and the sources `V' ⟨S⟩` satisfy the radial balance
equation if the Jacobian is zero at the axis `r = 0`. -/
lemma isRadialBalance (h : IsLocalBalance J u Γr Γθ Γζ S) (h0 : ∀ θ ζ, J 0 θ ζ = 0) :
    IsRadialBalance (fun t r => angleIntegral fun θ ζ => J r θ ζ * u t r θ ζ)
      (fun t r => angleIntegral fun θ ζ => J r θ ζ * Γr t r θ ζ)
        fun t r => angleIntegral fun θ ζ => J r θ ζ * S t r θ ζ where
  contDiff_content := contDiff_average ((h.contDiff_jacobian.comp
    (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => p.2)).mul h.contDiff_density)
  contDiff_flux := contDiff_average ((h.contDiff_jacobian.comp
    (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => p.2)).mul h.contDiff_radial)
  balance := h.radial_balance
  flux_axis t := by simp [h0, angleIntegral]

end IsLocalBalance

/-!

## C. Dissipation

-/

/-- Radial diffusion with the diffusivity `D` and without sources reduces `∫ V' u² dr / 2`, if no
flux passes through the axis `r = 0` and the boundary `r = a`. -/
lemma hasDerivAt_integral_sq_of_diffusion {u : ℝ → ℝ → ℝ} {V' D : ℝ → ℝ} {a : ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V') (hD : ContDiff ℝ 1 D)
    (h : ∀ t r, V' r * deriv (fun t => u t r) t = deriv (fun r => V' r * D r * deriv (u t) r) r)
    (h0 : V' 0 = 0) (ha : ∀ t, deriv (u t) a = 0) (t : ℝ) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..a, V' r * u t r ^ 2 / 2)
      (-∫ r in (0 : ℝ)..a, V' r * D r * deriv (u t) r ^ 2) t := by
  have hud := hu.differentiable two_ne_zero
  have hut := contDiff_deriv_fst (n := 1) (by rw [one_add_one_eq_two]; exact hu)
  have hur := contDiff_deriv_snd (n := 1) (by rw [one_add_one_eq_two]; exact hu)
  have h1 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..a, V' r * u t r ^ 2 / 2)
      (∫ r in (0 : ℝ)..a, u t r * (V' r * deriv (fun t => u t r) t)) t := by
    refine hasDerivAt_intervalIntegral (F := fun t r => V' r * u t r ^ 2 / 2)
      (F' := fun t r => u t r * (V' r * deriv (fun t => u t r) t)) ?_ ?_ (fun t r => ?_) _ _ t
    · exact ((hV.continuous.comp continuous_snd).mul (hu.continuous.pow 2)).div_const 2
    · exact hu.continuous.mul ((hV.continuous.comp continuous_snd).mul hut.continuous)
    · have hsq : HasDerivAt (fun t => u t r) (deriv (fun t => u t r) t) t :=
        (hasDerivAt_fst_of_uncurry hud t r).differentiableAt.hasDerivAt
      refine (((hsq.fun_pow 2).const_mul (V' r)).div_const 2).congr_deriv ?_
      push_cast
      ring
  refine h1.congr_deriv ?_
  have hflux : ContDiff ℝ 1 fun r => V' r * D r * deriv (u t) r :=
    (hV.mul hD).mul (hur.comp (by fun_prop : ContDiff ℝ 1 fun r : ℝ => (t, r)))
  have hline : Continuous fun r => deriv (u t) r :=
    hur.continuous.comp (by fun_prop : Continuous fun r : ℝ => (t, r))
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a)
    (fun r _ => (hasDerivAt_snd_of_uncurry hud t r).differentiableAt.hasDerivAt)
    (fun r _ => ((hflux.differentiable one_ne_zero) r).hasDerivAt)
    (hline.intervalIntegrable _ _) ((hflux.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [h t]
  rw [h2, h0, ha, mul_zero, mul_zero, zero_mul, zero_mul, mul_zero, sub_zero, zero_sub]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- With a nonnegative diffusivity `∫ V' u² dr / 2` does not increase. -/
lemma antitone_integral_sq_of_diffusion {u : ℝ → ℝ → ℝ} {V' D : ℝ → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V') (hD : ContDiff ℝ 1 D)
    (h : ∀ t r, V' r * deriv (fun t => u t r) t = deriv (fun r => V' r * D r * deriv (u t) r) r)
    (h0 : V' 0 = 0) (ha : ∀ t, deriv (u t) a = 0) (hV0 : ∀ r ∈ Icc 0 a, 0 ≤ V' r)
    (hD0 : ∀ r ∈ Icc 0 a, 0 ≤ D r) :
    Antitone fun t => ∫ r in (0 : ℝ)..a, V' r * u t r ^ 2 / 2 := by
  have hd := hasDerivAt_integral_sq_of_diffusion hu hV hD h h0 ha
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, neg_nonpos]
  exact intervalIntegral.integral_nonneg ha0 fun r hr =>
    mul_nonneg (mul_nonneg (hV0 r hr) (hD0 r hr)) (sq_nonneg _)

end Plasma
