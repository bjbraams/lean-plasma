/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
/-!

# The variational form of the Grad–Shafranov equation

Axisymmetric equilibria are the stationary points of a functional of the poloidal flux.

## i. Overview

With the weight `1 / R` the operator `Δ*` has divergence form,

`Δ*ψ / R = ∂_R (∂_R ψ / R) + ∂_Z (∂_Z ψ / R)`.

Integration by parts against a function `η` that vanishes near the boundary and near the axis gives
the weak form of the operator. It is used here to find the first variation of the functional

`∫ (|∇ψ|² / (2 R) - μ₀ R P(ψ) - G(ψ)² / (2 R)) dR dZ`

for given profiles of the pressure `P` and of the toroidal field function `G`. This is an action and
not the energy of the plasma, because the pressure and the toroidal field enter with a negative
sign. The functional is stationary with respect to all variations that vanish near the boundary if
and only if the flux function satisfies the Grad–Shafranov equation `Δ*ψ = -μ₀ R² P'(ψ) - G(ψ)
G'(ψ)`.

## ii. Key results

- `Plasma.integral_gradShafranovOperator` : The weak form of the operator.
- `Plasma.gradShafranovAction` : The functional, an action for given profiles.
- `Plasma.hasDerivAt_gradShafranovAction` : The first variation.
- `Plasma.isStationary_gradShafranovAction_iff` : The Euler–Lagrange equation.

## iii. Table of contents

- A. The weak form
- B. The first variation
- C. The Euler–Lagrange equation

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* S. Jardin, Computational Methods in Plasma Physics. [ref: jardin_2010]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Filter MeasureTheory Set Topology
open scoped ContDiff

variable {ψ η : ℝ → ℝ → ℝ}

/-!

## A. The weak form

-/

/-- The half plane `R > 0`. -/
private lemma isOpen_halfPlane : IsOpen {x : ℝ × ℝ | 0 < x.1} :=
  isOpen_lt continuous_const continuous_fst

/-- A product is integrable if one factor is continuous with compact support in the half plane and
the other one is continuous in the half plane. -/
private lemma integrable_mul_of_support {f g : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | 0 < x.1})
    (hg : ContinuousOn g {x | 0 < x.1}) : Integrable fun x => f x * g x := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hfc.mul_right
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.mul (hg.continuousAt (isOpen_halfPlane.mem_nhds (hfs hx)))
  · have h1 : (fun x => f x * g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact continuousAt_const.congr h1.symm

/-- The divergence form of the operator `Δ*`. -/
lemma gradShafranovOperator_div (ψ : ℝ → ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (Z : ℝ) :
    gradShafranovOperator ψ R Z / R = deriv (fun r => deriv (fun r => ψ r Z) r / r) R +
      deriv (fun z => deriv (ψ R) z / R) Z := by
  rw [gradShafranovOperator, deriv_div_const]
  field_simp

/-- The quotient of a continuously differentiable function by the coordinate `R` is continuously
differentiable in the half plane. -/
private lemma contDiffOn_div_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiffOn ℝ 1 (fun x => g x / x.1) {x : ℝ × ℝ | 0 < x.1} :=
  hg.contDiffOn.div contDiff_fst.contDiffOn fun _ hx => ne_of_gt hx

/-- The quotient of a continuously differentiable function by the coordinate `R` is differentiable
at each point of the half plane. -/
private lemma differentiableAt_div_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) {x : ℝ × ℝ}
    (hx : 0 < x.1) : DifferentiableAt ℝ (fun x => g x / x.1) x :=
  ((contDiffOn_div_fst hg).contDiffAt (isOpen_halfPlane.mem_nhds hx)).differentiableAt one_ne_zero

/-- Integration by parts in the direction `v` for the product of `f` and the derivative of `g / R`,
together with the integrability of both sides. The function `f` has compact support in the half
plane `R > 0`. -/
private lemma integral_mul_fderiv_div_fst {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ {x | 0 < x.1}) (hg : ContDiff ℝ 1 g)
    (v : ℝ × ℝ) :
    Integrable (fun x => f x * fderiv ℝ (fun x => g x / x.1) x v) ∧
      Integrable (fun x => fderiv ℝ f x v * (g x / x.1)) ∧
      ∫ x, f x * fderiv ℝ (fun x => g x / x.1) x v = -∫ x, fderiv ℝ f x v * (g x / x.1) := by
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hdiv := contDiffOn_div_fst hg
  have i1 := integrable_mul_of_support hf.continuous hc hs
    ((hdiv.continuousOn_fderiv_of_isOpen isOpen_halfPlane le_rfl).clm_apply
      (continuousOn_const (c := v)))
  have i2 := integrable_mul_of_support (f := fun x => fderiv ℝ f x v)
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs) hdiv.continuousOn
  have i3 := integrable_mul_of_support hf.continuous hc hs hdiv.continuousOn
  exact ⟨i1, i2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3
    (fun x _ => hf.differentiable one_ne_zero x) fun x hx => differentiableAt_div_fst hg (hs hx)⟩

/-- In the half plane the quotient `Δ*ψ / R` is the divergence of the flux `∇ψ / R`, written with
the derivatives of functions of the pair `(R, Z)`. -/
private lemma gradShafranovOperator_div_eq_fderiv (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x : ℝ × ℝ} (hx : 0 < x.1) :
    gradShafranovOperator ψ x.1 x.2 / x.1 =
      fderiv ℝ (fun x : ℝ × ℝ => deriv (fun r => ψ r x.2) x.1 / x.1) x (1, 0) +
        fderiv ℝ (fun x : ℝ × ℝ => deriv (ψ x.1) x.2 / x.1) x (0, 1) := by
  have h1 : HasDerivAt (fun r : ℝ => (r, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h2 : HasDerivAt (fun z : ℝ => (x.1, z)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  have h3 := ((differentiableAt_div_fst
    (contDiff_deriv_fst (n := 1) (hψ.of_le (by norm_num))) hx).hasFDerivAt.comp_hasDerivAt
      x.1 h1).deriv
  have h4 := ((differentiableAt_div_fst
    (contDiff_deriv_snd (n := 1) (hψ.of_le (by norm_num))) hx).hasFDerivAt.comp_hasDerivAt
      x.2 h2).deriv
  rw [gradShafranovOperator_div ψ hx.ne']
  exact congrArg₂ (· + ·) h3 h4

/-- The weak form of the operator `Δ*` together with the integrability of both sides. -/
private lemma integral_gradShafranovOperator_aux (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hη : ContDiff ℝ 1 (Function.uncurry η)) (hc : HasCompactSupport (Function.uncurry η))
    (hs : tsupport (Function.uncurry η) ⊆ {x | 0 < x.1}) :
    Integrable (fun x : ℝ × ℝ => η x.1 x.2 * (gradShafranovOperator ψ x.1 x.2 / x.1)) ∧
      Integrable (fun x : ℝ × ℝ => (deriv (fun r => ψ r x.2) x.1 * deriv (fun r => η r x.2) x.1 +
        deriv (ψ x.1) x.2 * deriv (η x.1) x.2) / x.1) ∧
      ∫ x : ℝ × ℝ, η x.1 x.2 * (gradShafranovOperator ψ x.1 x.2 / x.1) =
        -∫ x : ℝ × ℝ, (deriv (fun r => ψ r x.2) x.1 * deriv (fun r => η r x.2) x.1 +
          deriv (ψ x.1) x.2 * deriv (η x.1) x.2) / x.1 := by
  set u : ℝ × ℝ → ℝ := Function.uncurry fun R Z => deriv (fun r => ψ r Z) R with hu
  set w : ℝ × ℝ → ℝ := Function.uncurry fun R Z => deriv (ψ R) Z with hw
  have hu1 : ContDiff ℝ 1 u := contDiff_deriv_fst (hψ.of_le (by norm_num))
  have hw1 : ContDiff ℝ 1 w := contDiff_deriv_snd (hψ.of_le (by norm_num))
  have hηd := hη.differentiable one_ne_zero
  obtain ⟨a1, a2, a3⟩ := integral_mul_fderiv_div_fst hη hc hs hu1 (1, 0)
  obtain ⟨b1, b2, b3⟩ := integral_mul_fderiv_div_fst hη hc hs hw1 (0, 1)
  have hleft (x : ℝ × ℝ) : η x.1 x.2 * (gradShafranovOperator ψ x.1 x.2 / x.1) =
      Function.uncurry η x * fderiv ℝ (fun x => u x / x.1) x (1, 0) +
        Function.uncurry η x * fderiv ℝ (fun x => w x / x.1) x (0, 1) := by
    by_cases hx : x ∈ tsupport (Function.uncurry η)
    · rw [gradShafranovOperator_div_eq_fderiv hψ (hs hx), ← mul_add]
      rfl
    · have h1 : η x.1 x.2 = 0 := image_eq_zero_of_notMem_tsupport
        (f := Function.uncurry η) hx
      have h2 : Function.uncurry η x = 0 := h1
      rw [h1, h2]
      ring
  have hright (x : ℝ × ℝ) : (deriv (fun r => ψ r x.2) x.1 * deriv (fun r => η r x.2) x.1 +
      deriv (ψ x.1) x.2 * deriv (η x.1) x.2) / x.1 =
      fderiv ℝ (Function.uncurry η) x (1, 0) * (u x / x.1) +
        fderiv ℝ (Function.uncurry η) x (0, 1) * (w x / x.1) := by
    rw [(hasDerivAt_fst_of_uncurry hηd x.1 x.2).deriv,
      (hasDerivAt_snd_of_uncurry hηd x.1 x.2).deriv]
    simp only [hu, hw, Function.uncurry]
    ring
  simp only [hleft, hright]
  refine ⟨a1.add b1, a2.add b2, ?_⟩
  rw [integral_add a1 b1, integral_add a2 b2, a3, b3, neg_add]

/-- The weak form of the operator `Δ*` with the weight `1 / R`. The function `η` has compact support
in the half plane `R > 0`. -/
lemma integral_gradShafranovOperator (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hη : ContDiff ℝ 1 (Function.uncurry η)) (hc : HasCompactSupport (Function.uncurry η))
    (hs : tsupport (Function.uncurry η) ⊆ {x | 0 < x.1}) :
    ∫ x : ℝ × ℝ, η x.1 x.2 * (gradShafranovOperator ψ x.1 x.2 / x.1) =
      -∫ x : ℝ × ℝ, (deriv (fun r => ψ r x.2) x.1 * deriv (fun r => η r x.2) x.1 +
        deriv (ψ x.1) x.2 * deriv (η x.1) x.2) / x.1 :=
  (integral_gradShafranovOperator_aux hψ hη hc hs).2.2

/-!

## B. The first variation

-/

/-- The density `|∇ψ|² / (2 R) - μ₀ R P(ψ) - G(ψ)² / (2 R)` of the functional, where `P` is the
pressure and `G` the toroidal field function. -/
noncomputable def gradShafranovActionDensity (𝓕 : FreeSpace) (P G : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (deriv (fun r => ψ r x.2) x.1 ^ 2 + deriv (ψ x.1) x.2 ^ 2) / (2 * x.1) -
    𝓕.μ₀ * x.1 * P (ψ x.1 x.2) - G (ψ x.1 x.2) ^ 2 / (2 * x.1)

/-- The integral of the density over the region `K` in the half plane. -/
noncomputable def gradShafranovAction (𝓕 : FreeSpace) (P G : ℝ → ℝ) (K : Set (ℝ × ℝ))
    (ψ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in K, gradShafranovActionDensity 𝓕 P G ψ x

/-- The residual `Δ*ψ + μ₀ R² P'(ψ) + G(ψ) G'(ψ)` of the Grad–Shafranov equation. -/
noncomputable def gradShafranovResidual (𝓕 : FreeSpace) (P G : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  gradShafranovOperator ψ x.1 x.2 + 𝓕.μ₀ * x.1 ^ 2 * deriv P (ψ x.1 x.2) +
    G (ψ x.1 x.2) * deriv G (ψ x.1 x.2)

variable {P G : ℝ → ℝ} {K : Set (ℝ × ℝ)}

/-- The derivative with respect to `s` of the density for the flux function `ψ + s η`. -/
private noncomputable def variationDensity (𝓕 : FreeSpace) (P G : ℝ → ℝ) (ψ η : ℝ → ℝ → ℝ) (s : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  ((deriv (fun r => ψ r x.2) x.1 + s * deriv (fun r => η r x.2) x.1) *
      deriv (fun r => η r x.2) x.1 +
    (deriv (ψ x.1) x.2 + s * deriv (η x.1) x.2) * deriv (η x.1) x.2) / x.1 -
  𝓕.μ₀ * x.1 * (deriv P (ψ x.1 x.2 + s * η x.1 x.2) * η x.1 x.2) -
  G (ψ x.1 x.2 + s * η x.1 x.2) * (deriv G (ψ x.1 x.2 + s * η x.1 x.2) * η x.1 x.2) / x.1

/-- The density for the flux function `ψ + s η`. -/
private lemma gradShafranovActionDensity_add (𝓕 : FreeSpace) (P G : ℝ → ℝ)
    (hψ : Differentiable ℝ (Function.uncurry ψ)) (hη : Differentiable ℝ (Function.uncurry η))
    (s : ℝ) (x : ℝ × ℝ) :
    gradShafranovActionDensity 𝓕 P G (fun R Z => ψ R Z + s * η R Z) x =
      ((deriv (fun r => ψ r x.2) x.1 + s * deriv (fun r => η r x.2) x.1) ^ 2 +
        (deriv (ψ x.1) x.2 + s * deriv (η x.1) x.2) ^ 2) / (2 * x.1) -
      𝓕.μ₀ * x.1 * P (ψ x.1 x.2 + s * η x.1 x.2) -
        G (ψ x.1 x.2 + s * η x.1 x.2) ^ 2 / (2 * x.1) := by
  have e1 := (hasDerivAt_fst_of_uncurry hψ x.1 x.2).fun_add
    ((hasDerivAt_fst_of_uncurry hη x.1 x.2).const_mul s)
  have e2 := (hasDerivAt_snd_of_uncurry hψ x.1 x.2).fun_add
    ((hasDerivAt_snd_of_uncurry hη x.1 x.2).const_mul s)
  rw [← (hasDerivAt_fst_of_uncurry hψ x.1 x.2).deriv,
    ← (hasDerivAt_fst_of_uncurry hη x.1 x.2).deriv] at e1
  rw [← (hasDerivAt_snd_of_uncurry hψ x.1 x.2).deriv,
    ← (hasDerivAt_snd_of_uncurry hη x.1 x.2).deriv] at e2
  rw [gradShafranovActionDensity, e1.deriv, e2.deriv]

/-- The derivative of the density with respect to `s`. -/
private lemma hasDerivAt_gradShafranovActionDensity (𝓕 : FreeSpace) (hP : Differentiable ℝ P)
    (hG : Differentiable ℝ G) (hψ : Differentiable ℝ (Function.uncurry ψ))
    (hη : Differentiable ℝ (Function.uncurry η)) {x : ℝ × ℝ} (hx : x.1 ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => gradShafranovActionDensity 𝓕 P G (fun R Z => ψ R Z + s * η R Z) x)
      (variationDensity 𝓕 P G ψ η s x) s := by
  have l1 (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b s := by
    simpa using ((hasDerivAt_id' s).mul_const b).const_add a
  have l2 : HasDerivAt (fun s => P (ψ x.1 x.2 + s * η x.1 x.2)) _ s :=
    (hP _).hasDerivAt.comp s (l1 (ψ x.1 x.2) (η x.1 x.2))
  have l3 : HasDerivAt (fun s => G (ψ x.1 x.2 + s * η x.1 x.2)) _ s :=
    (hG _).hasDerivAt.comp s (l1 (ψ x.1 x.2) (η x.1 x.2))
  have l4 := ((((l1 (deriv (fun r => ψ r x.2) x.1) (deriv (fun r => η r x.2) x.1)).fun_pow
    2).fun_add ((l1 (deriv (ψ x.1) x.2) (deriv (η x.1) x.2)).fun_pow 2)).div_const
      (2 * x.1)).fun_sub (l2.const_mul (𝓕.μ₀ * x.1)) |>.fun_sub ((l3.fun_pow 2).div_const (2 * x.1))
  simp only [gradShafranovActionDensity_add 𝓕 P G hψ hη]
  refine l4.congr_deriv ?_
  simp only [variationDensity, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- Continuity of the partial derivatives. -/
private lemma continuous_partials {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    (Continuous fun x : ℝ × ℝ => deriv (fun r => f r x.2) x.1) ∧
      Continuous fun x : ℝ × ℝ => deriv (f x.1) x.2 :=
  ⟨(contDiff_deriv_fst (n := 0) (hf.of_le (by simp))).continuous,
    (contDiff_deriv_snd (n := 0) (hf.of_le (by simp))).continuous⟩

/-- The derivative of the density at `s = 0` in terms of the residual. -/
private lemma integral_variationDensity (𝓕 : FreeSpace) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hP : ContDiff ℝ 1 P) (hG : ContDiff ℝ 1 G) (hη : ContDiff ℝ 1 (Function.uncurry η))
    (hc : HasCompactSupport (Function.uncurry η))
    (hs : tsupport (Function.uncurry η) ⊆ {x | 0 < x.1}) :
    ∫ x : ℝ × ℝ, variationDensity 𝓕 P G ψ η 0 x =
      -∫ x : ℝ × ℝ, η x.1 x.2 * (gradShafranovResidual 𝓕 P G ψ x / x.1) := by
  obtain ⟨j1, j2, j3⟩ := integral_gradShafranovOperator_aux hψ hη hc hs
  have cψ : Continuous fun x : ℝ × ℝ => ψ x.1 x.2 := hψ.continuous
  have cP' := hP.continuous_deriv le_rfl
  have cG := hG.continuous
  have cG' := hG.continuous_deriv le_rfl
  have i1 : Integrable fun x : ℝ × ℝ => η x.1 x.2 * (𝓕.μ₀ * x.1 * deriv P (ψ x.1 x.2) +
      G (ψ x.1 x.2) * deriv G (ψ x.1 x.2) / x.1) :=
    integrable_mul_of_support hη.continuous hc hs
      ((Continuous.continuousOn (by fun_prop)).add
        ((Continuous.continuousOn (by fun_prop)).div continuousOn_fst fun x hx => ne_of_gt hx))
  have hl (x : ℝ × ℝ) : variationDensity 𝓕 P G ψ η 0 x = (deriv (fun r => ψ r x.2) x.1 *
      deriv (fun r => η r x.2) x.1 + deriv (ψ x.1) x.2 * deriv (η x.1) x.2) / x.1 -
      η x.1 x.2 * (𝓕.μ₀ * x.1 * deriv P (ψ x.1 x.2) +
        G (ψ x.1 x.2) * deriv G (ψ x.1 x.2) / x.1) := by
    simp only [variationDensity, zero_mul, add_zero]
    ring
  have hr (x : ℝ × ℝ) : η x.1 x.2 * (gradShafranovResidual 𝓕 P G ψ x / x.1) =
      η x.1 x.2 * (gradShafranovOperator ψ x.1 x.2 / x.1) +
      η x.1 x.2 * (𝓕.μ₀ * x.1 * deriv P (ψ x.1 x.2) +
        G (ψ x.1 x.2) * deriv G (ψ x.1 x.2) / x.1) := by
    by_cases hx : x ∈ tsupport (Function.uncurry η)
    · have hx0 : x.1 ≠ 0 := ne_of_gt (hs hx)
      rw [gradShafranovResidual]
      field_simp
      ring
    · have h1 : η x.1 x.2 = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) hx
      rw [h1]
      ring
  simp only [hl, hr]
  rw [integral_sub j2 i1, integral_add j1 i1, j3]
  ring

/-- The derivative of the density with respect to `s` is jointly continuous in `s` and the position,
away from `R = 0`. -/
private lemma continuousOn_variationDensity (𝓕 : FreeSpace) (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hP : ContDiff ℝ 1 P) (hG : ContDiff ℝ 1 G) (hη : ContDiff ℝ 1 (Function.uncurry η))
    (S : Set ℝ) (hKR : ∀ x ∈ K, x.1 ≠ 0) :
    ContinuousOn (Function.uncurry (variationDensity 𝓕 P G ψ η)) (S ×ˢ K) := by
  have cP' := hP.continuous_deriv le_rfl
  have cG := hG.continuous
  have cG' := hG.continuous_deriv le_rfl
  have e1 : ∀ q ∈ S ×ˢ K, q.2.1 ≠ 0 := fun q hq => hKR _ hq.2
  have k1 : Continuous fun q : ℝ × ℝ × ℝ => ψ q.2.1 q.2.2 := hψ.continuous.comp continuous_snd
  have k2 : Continuous fun q : ℝ × ℝ × ℝ => η q.2.1 q.2.2 := hη.continuous.comp continuous_snd
  have k3 : Continuous fun q : ℝ × ℝ × ℝ => deriv (fun r => ψ r q.2.2) q.2.1 :=
    (continuous_partials hψ).1.comp continuous_snd
  have k4 : Continuous fun q : ℝ × ℝ × ℝ => deriv (ψ q.2.1) q.2.2 :=
    (continuous_partials hψ).2.comp continuous_snd
  have k5 : Continuous fun q : ℝ × ℝ × ℝ => deriv (fun r => η r q.2.2) q.2.1 :=
    (continuous_partials hη).1.comp continuous_snd
  have k6 : Continuous fun q : ℝ × ℝ × ℝ => deriv (η q.2.1) q.2.2 :=
    (continuous_partials hη).2.comp continuous_snd
  simp only [Function.uncurry_def, variationDensity]
  refine ((ContinuousOn.div ?_ ?_ e1).sub ?_).sub (ContinuousOn.div ?_ ?_ e1) <;>
    exact Continuous.continuousOn (by fun_prop)

/-- The first variation of the functional. For a variation `η` that vanishes outside a compact
subset of the region `K` the derivative is `-∫ η (Δ*ψ + μ₀ R² P'(ψ) + G(ψ) G'(ψ)) / R`. -/
lemma hasDerivAt_gradShafranovAction (𝓕 : FreeSpace) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hP : ContDiff ℝ 1 P) (hG : ContDiff ℝ 1 G) (hK : IsCompact K) (hKR : ∀ x ∈ K, 0 < x.1)
    (hη : ContDiff ℝ 1 (Function.uncurry η)) (hs : tsupport (Function.uncurry η) ⊆ K) :
    HasDerivAt (fun s => gradShafranovAction 𝓕 P G K fun R Z => ψ R Z + s * η R Z)
      (-∫ x : ℝ × ℝ, η x.1 x.2 * (gradShafranovResidual 𝓕 P G ψ x / x.1)) 0 := by
  have hc : HasCompactSupport (Function.uncurry η) := hK.of_isClosed_subset (isClosed_tsupport _) hs
  have hψd := hψ.differentiable two_ne_zero
  have hηd := hη.differentiable one_ne_zero
  have cψ : Continuous fun x : ℝ × ℝ => ψ x.1 x.2 := hψ.continuous
  have cη : Continuous fun x : ℝ × ℝ => η x.1 x.2 := hη.continuous
  obtain ⟨cu, cw⟩ := continuous_partials (hψ.of_le one_le_two)
  obtain ⟨ca, cb⟩ := continuous_partials hη
  have cP := hP.continuous
  have cG := hG.continuous
  have hdcont (s : ℝ) :
      ContinuousOn (gradShafranovActionDensity 𝓕 P G fun R Z => ψ R Z + s * η R Z) K := by
    have e1 : ∀ x ∈ K, 2 * x.1 ≠ 0 := fun x hx => (mul_pos two_pos (hKR x hx)).ne'
    refine ContinuousOn.congr ?_ fun x _ => gradShafranovActionDensity_add 𝓕 P G hψd hηd s x
    refine ((ContinuousOn.div ?_ ?_ e1).sub ?_).sub (ContinuousOn.div ?_ ?_ e1) <;>
      exact Continuous.continuousOn (by fun_prop)
  have hF'c : ContinuousOn (Function.uncurry (variationDensity 𝓕 P G ψ η))
      (Icc (-1) 1 ×ˢ K) :=
    continuousOn_variationDensity 𝓕 (hψ.of_le one_le_two) hP hG hη _ fun x hx => (hKR x hx).ne'
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF'c
  have hKm := hK.measurableSet
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := fun s x => gradShafranovActionDensity 𝓕 P G (fun R Z => ψ R Z + s * η R Z) x)
    (F' := variationDensity 𝓕 P G ψ η)
    (x₀ := 0) (s := Icc (-1) 1) (bound := fun _ => C) (Icc_mem_nhds (by simp) (by simp))
    (.of_forall fun s => (hdcont s).aestronglyMeasurable hKm)
    ((hdcont 0).integrableOn_compact hK)
    (ContinuousOn.aestronglyMeasurable (f := variationDensity 𝓕 P G ψ η 0)
      (hF'c.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop) fun x hx => ⟨by simp, hx⟩) hKm)
    ((ae_restrict_iff' hKm).mpr (.of_forall fun x hx s hs => hC (s, x) ⟨hs, hx⟩))
    (integrableOn_const hK.measure_lt_top.ne)
    ((ae_restrict_iff' hKm).mpr (.of_forall fun x hx s _ =>
      hasDerivAt_gradShafranovActionDensity 𝓕 (hP.differentiable one_ne_zero)
        (hG.differentiable one_ne_zero) hψd hηd (hKR x hx).ne' s))).2
  refine hmain.congr_deriv ?_
  have hzero : ∀ x ∉ K, variationDensity 𝓕 P G ψ η 0 x = 0 := fun x hx => by
    have h0 : x ∉ tsupport (Function.uncurry η) := fun h => hx (hs h)
    have h1 : η x.1 x.2 = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) h0
    have h2 : fderiv ℝ (Function.uncurry η) (x.1, x.2) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => h0 (tsupport_fderiv_subset ℝ h)
    simp [variationDensity, (hasDerivAt_fst_of_uncurry hηd x.1 x.2).deriv,
      (hasDerivAt_snd_of_uncurry hηd x.1 x.2).deriv, h1, h2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact integral_variationDensity 𝓕 hψ hP hG hη hc fun x hx => hKR x (hs hx)

/-!

## C. The Euler–Lagrange equation

-/

/-- The operator `Δ*` maps a twice continuously differentiable function to a continuous function
away from `R = 0`. -/
private lemma continuousOn_gradShafranovOperator {U : Set (ℝ × ℝ)}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hU : ∀ x ∈ U, x.1 ≠ 0) :
    ContinuousOn (fun x : ℝ × ℝ => gradShafranovOperator ψ x.1 x.2) U := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry fun R Z => deriv (fun r => ψ r Z) R) :=
    contDiff_deriv_fst (hψ.of_le (by norm_num))
  have hw1 : ContDiff ℝ 1 (Function.uncurry fun R Z => deriv (ψ R) Z) :=
    contDiff_deriv_snd (hψ.of_le (by norm_num))
  obtain ⟨d1, -⟩ := continuous_partials hu1
  obtain ⟨-, d2⟩ := continuous_partials hw1
  obtain ⟨d3, -⟩ := continuous_partials (hψ.of_le one_le_two)
  have e1 : ∀ x ∈ U, gradShafranovOperator ψ x.1 x.2 =
      deriv (fun r => deriv (fun r => ψ r x.2) r) x.1 -
        deriv (fun r => ψ r x.2) x.1 / x.1 + deriv (deriv (ψ x.1)) x.2 := fun x hx => by
    have e2 := ((hasDerivAt_fst_of_uncurry (hu1.differentiable one_ne_zero) x.1 x.2)).fun_div
      (hasDerivAt_id' x.1) (hU x hx)
    rw [← (hasDerivAt_fst_of_uncurry (hu1.differentiable one_ne_zero) x.1 x.2).deriv] at e2
    have := hU x hx
    rw [gradShafranovOperator, e2.deriv]
    field_simp
  refine ContinuousOn.congr ?_ e1
  exact (d1.continuousOn.sub (d3.continuousOn.div continuousOn_fst hU)).add d2.continuousOn

/-- The functional is stationary with respect to all smooth variations with compact support in the
interior of the region `K` if and only if the flux function satisfies the Grad–Shafranov equation
`Δ*ψ = -μ₀ R² P'(ψ) - G(ψ) G'(ψ)` there. -/
lemma isStationary_gradShafranovAction_iff (𝓕 : FreeSpace) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hP : ContDiff ℝ 1 P) (hG : ContDiff ℝ 1 G) (hK : IsCompact K) (hKR : ∀ x ∈ K, 0 < x.1) :
    (∀ η : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry η) →
        tsupport (Function.uncurry η) ⊆ interior K →
        HasDerivAt (fun s => gradShafranovAction 𝓕 P G K fun R Z => ψ R Z + s * η R Z) 0 0) ↔
      ∀ x ∈ interior K, gradShafranovOperator ψ x.1 x.2 =
        -(𝓕.μ₀ * x.1 ^ 2 * deriv P (ψ x.1 x.2)) - G (ψ x.1 x.2) * deriv G (ψ x.1 x.2) := by
  have hres (x : ℝ × ℝ) : gradShafranovResidual 𝓕 P G ψ x = 0 ↔
      gradShafranovOperator ψ x.1 x.2 =
        -(𝓕.μ₀ * x.1 ^ 2 * deriv P (ψ x.1 x.2)) - G (ψ x.1 x.2) * deriv G (ψ x.1 x.2) := by
    rw [gradShafranovResidual]
    constructor <;> intro h <;> linarith
  simp only [← hres]
  constructor
  · intro h
    have hcont : ContinuousOn (fun x : ℝ × ℝ => gradShafranovResidual 𝓕 P G ψ x / x.1)
        (interior K) := by
      have cψ : Continuous fun x : ℝ × ℝ => ψ x.1 x.2 := hψ.continuous
      have cP' := hP.continuous_deriv le_rfl
      have cG := hG.continuous
      have cG' := hG.continuous_deriv le_rfl
      have hne : ∀ x ∈ interior K, x.1 ≠ 0 := fun x hx => (hKR x (interior_subset hx)).ne'
      have c1 := continuousOn_gradShafranovOperator hψ hne
      refine ((c1.add (Continuous.continuousOn (by fun_prop))).add
        (Continuous.continuousOn (by fun_prop))).div continuousOn_fst hne
    have hae := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (hcont.locallyIntegrableOn isOpen_interior.measurableSet) fun g hg _ hgK => by
        have h1 := (h (fun R Z => g (R, Z)) hg hgK).unique
          (hasDerivAt_gradShafranovAction 𝓕 hψ hP hG hK hKR (hg.of_le (by simp))
            (hgK.trans interior_subset))
        simpa [eq_comm] using h1
    have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => (0 : ℝ))
      ((ae_restrict_iff' isOpen_interior.measurableSet).mpr hae) isOpen_interior hcont
      continuousOn_const
    intro x hx
    exact (div_eq_zero_iff.mp (heq hx)).resolve_right (hKR x (interior_subset hx)).ne'
  · intro h η hη hs
    refine (hasDerivAt_gradShafranovAction 𝓕 hψ hP hG hK hKR (hη.of_le (by simp))
      (hs.trans interior_subset)).congr_deriv ?_
    rw [neg_eq_zero]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport (Function.uncurry η)
    · simp [h x (hs hx)]
    · have h1 : η x.1 x.2 = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) hx
      simp [h1]

end Plasma
