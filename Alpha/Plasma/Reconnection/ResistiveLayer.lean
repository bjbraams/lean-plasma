/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.ForcedOscillator
public import Alpha.Plasma.Magnetohydrodynamics.Reduced
import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
/-!

# The resistive layer of the tearing mode

The equations of the thin layer in which the field lines reconnect.

## i. Overview

A plane current sheet has the flux function `ψ₀(x)`. A tearing mode with the wave number `k` and the
growth rate `γ` changes the flux function by `ψ₁(x) cos (k y) exp (γ t)`, and its flow has the
stream function `χ₁(x) sin (k y) exp (γ t)`. The equations of reduced magnetohydrodynamics for the
mass density `ρ` and the resistivity `η` are, to first order in the amplitude,

* `γ ψ₁ - k ψ₀' χ₁ = (η / μ₀) (ψ₁'' - k² ψ₁)`,
* `ρ γ (χ₁'' - k² χ₁) = -(k / μ₀) (ψ₀' (ψ₁'' - k² ψ₁) - ψ₀''' ψ₁)`.

The resistive diffusion of the equilibrium itself is of zeroth order and does not enter.

Near the surface `x = 0` where `ψ₀' = 0` there is a thin layer in which the second derivatives are
large. Four approximations give the equations of the layer: `ψ₀' = ψ₀''(0) x`, the terms with `k²`
are neglected, the term with `ψ₀'''` is neglected, and the flux `ψ₁` in Ohm's law is replaced by its
constant value `Ψ`. With `κ = k ψ₀''(0)` the equations of the layer are

`γ Ψ - κ x χ = (η / μ₀) ψ₁''`, `ρ γ χ'' = -(κ / μ₀) x ψ₁''`.

These approximations are part of the model. The module does not estimate their errors. The equations
of the layer are solved exactly. The layer has the width `δ = (ρ η γ / κ²)^(1/4)`. The only bounded
stream function is a multiple of `y(x / δ)`, where `y` is the bounded solution of `y'' = X² y - X`.
The derivative `ψ₁'` has limits on both sides of the layer, and their difference is

`ψ₁'(∞) - ψ₁'(-∞) = (μ₀ γ δ / η) I Ψ`, `I = ∫ (1 - X y(X)) dX = √2 Γ(3/4)² ≈ 2.12`.

The outer solution, for which resistivity and inertia are negligible, has at `x = 0` the
logarithmic jump `Δ'` of the derivative. Matching gives `Δ' = μ₀ γ δ I / η`. A growing mode exists
if and only if `Δ' > 0`. Its growth rate is

`γ = (η Δ' / (μ₀ I))^(4/5) (κ² / (ρ η))^(1/5)`.

For a field `B₀ x / a` near the surface, with the resistive time `τ_R = μ₀ a² / η` and the Alfvén
time `τ_A = a √(μ₀ ρ) / B₀`, this is `(Δ' a / I)^(4/5) (k a)^(2/5) τ_R^(-3/5) τ_A^(-2/5)`.

## ii. Key results

- `Plasma.hasDerivAt_ohmResidual_sheet`, `Plasma.hasDerivAt_vorticityResidual_sheet` : The equations
  of first order in the amplitude.
- `Plasma.IsResistiveLayer` : The equations of the layer.
- `Plasma.IsResistiveLayer.streamFunction_eq` : The stream function in the layer.
- `Plasma.IsResistiveLayer.tendsto_fluxDeriv` : The jump of the derivative of the flux.
- `Plasma.exists_isResistiveLayer` : The existence of the solution.
- `Plasma.tearing_matching_iff` : The growth rate.
- `Plasma.exists_tearing_growth_iff` : A growing mode exists if and only if `Δ' > 0`.
- `Plasma.tearingGrowthRate_eq` : The growth rate in terms of the resistive and the Alfvén time.

## iii. Table of contents

- A. The linear equations
- B. The equations of the layer
- C. The solution in the layer
- D. The growth rate

## iv. References

* H. P. Furth, J. Killeen and M. N. Rosenbluth, Finite-resistivity instabilities of a sheet pinch.
  [ref: furth_killeen_rosenbluth_1963]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)
open Filter MeasureTheory Topology

/-!

## A. The linear equations

-/

section LinearEquations

open Electromagnetism Space Time
open Real (sin cos exp)

/-- The difference of the two sides of Ohm's law of reduced magnetohydrodynamics for the stream
function `χ` and the flux function `ψ`. -/
noncomputable def ohmResidual (𝓕 : FreeSpace) (η B₀ : ℝ) (χ ψ : Time → Space → ℝ) (t : Time)
    (x : Space) : ℝ :=
  ∂ₜ (fun t => ψ t x) t + poissonBracket (χ t) (ψ t) x + B₀ * ∂[2] (χ t) x -
    η / 𝓕.μ₀ * perpLaplacian (ψ t) x

/-- The difference of the two sides of the equation for the vorticity of reduced
magnetohydrodynamics. -/
noncomputable def vorticityResidual (𝓕 : FreeSpace) (ρ B₀ : ℝ) (χ ψ : Time → Space → ℝ) (t : Time)
    (x : Space) : ℝ :=
  ρ * (∂ₜ (fun t => perpLaplacian (χ t) x) t + poissonBracket (χ t) (perpLaplacian (χ t)) x) +
    (B₀ * ∂[2] (perpLaplacian (ψ t)) x - poissonBracket (ψ t) (perpLaplacian (ψ t)) x) / 𝓕.μ₀

/-- The flux function `ψ₀(x) + ε ψ₁(x) cos (k y) exp (γ t)` of a growing mode. -/
noncomputable def growingFlux (ψ₀ ψ₁ : ℝ → ℝ) (k γ ε : ℝ) (t : Time) (x : Space) : ℝ :=
  ψ₀ (x 0) + ε * exp (γ * t.val) * (ψ₁ (x 0) * cos (k * x 1))

/-- The stream function `ε χ₁(x) sin (k y) exp (γ t)` of a growing mode. -/
noncomputable def growingStream (χ₁ : ℝ → ℝ) (k γ ε : ℝ) (t : Time) (x : Space) : ℝ :=
  ε * exp (γ * t.val) * (χ₁ (x 0) * sin (k * x 1))

/-- The derivatives of a function `g(x) + a h(x) c(y)`. -/
private lemma deriv_layer {g h c : ℝ → ℝ} {g' h' c' : ℝ} {x : Space} (a : ℝ)
    (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (x 0)) (hc : HasDerivAt c c' (x 1)) :
    ∂[0] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) x = g' + a * (h' * c (x 1)) ∧
      ∂[1] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) x = a * (h (x 0) * c') ∧
      ∂[2] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) x = 0 := by
  have hx (j : Fin 3) : HasFDerivAt (fun x : Space => x j) (fderiv ℝ (fun x : Space => x j) x) x :=
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x j) x).hasFDerivAt
  have hd (i j : Fin 3) : fderiv ℝ (fun x : Space => x j) x (basis i) = if i = j then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
  have e1 : HasFDerivAt (fun x : Space => g (x 0)) _ x :=
    hg.comp_hasFDerivAt (f := fun x : Space => x 0) x (hx 0)
  have e2 : HasFDerivAt (fun x : Space => h (x 0)) _ x :=
    hh.comp_hasFDerivAt (f := fun x : Space => x 0) x (hx 0)
  have e3 : HasFDerivAt (fun x : Space => c (x 1)) _ x :=
    hc.comp_hasFDerivAt (f := fun x : Space => x 1) x (hx 1)
  have e := e1.fun_add ((e2.fun_mul e3).const_mul a)
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Space.deriv_eq, e.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd]
    simp [mul_comm]

/-- The perpendicular Laplace operator of `g(x) + a h(x) c(y)` if `c'' = -k² c`. -/
private lemma perpLaplacian_layer {g g' g'' h h' h'' c c' : ℝ → ℝ} {k : ℝ} (a : ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x) (hh' : ∀ x, HasDerivAt h' (h'' x) x)
    (hc : ∀ x, HasDerivAt c (c' x) x) (hc' : ∀ x, HasDerivAt c' (-(k ^ 2 * c x)) x) :
    perpLaplacian (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) =
      fun x : Space => g'' (x 0) + a * ((h'' (x 0) - k ^ 2 * h (x 0)) * c (x 1)) := by
  funext x
  have e0 : ∂[0] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) =
      fun x => g' (x 0) + a * (h' (x 0) * c (x 1)) :=
    funext fun x => (deriv_layer a (hg _) (hh _) (hc _)).1
  have e1 : ∂[1] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) =
      fun x => 0 + a * (h (x 0) * c' (x 1)) := by
    funext x
    rw [zero_add]
    exact (deriv_layer a (hg _) (hh _) (hc _)).2.1
  have e2 := (deriv_layer (x := x) a (hg' _) (hh' _) (hc _)).1
  have e3 := (deriv_layer (x := x) (g := fun _ => 0) a (hasDerivAt_const _ 0) (hh _) (hc' _)).2.1
  rw [perpLaplacian, e0, e1, e2, e3]
  ring

variable {ψ₀ ψ₀' ψ₀'' ψ₀''' ψ₁ ψ₁' ψ₁'' ψ₁''' χ₁ χ₁' χ₁'' χ₁''' : ℝ → ℝ} {k γ : ℝ}

/-- The derivatives of the two trigonometric functions. -/
private lemma hasDerivAt_trig (k y : ℝ) :
    HasDerivAt (fun y => sin (k * y)) (k * cos (k * y)) y ∧
    HasDerivAt (fun y => k * cos (k * y)) (-(k ^ 2 * sin (k * y))) y ∧
    HasDerivAt (fun y => cos (k * y)) (-(k * sin (k * y))) y ∧
    HasDerivAt (fun y => -(k * sin (k * y))) (-(k ^ 2 * cos (k * y))) y := by
  have h := (hasDerivAt_id' y).const_mul k
  exact ⟨h.sin.congr_deriv (by ring), (h.cos.const_mul k).congr_deriv (by ring),
    h.cos.congr_deriv (by ring), (h.sin.const_mul k).fun_neg.congr_deriv (by ring)⟩

/-- The time derivative of `A + ε exp (γ t) C`. -/
private lemma time_deriv_growing (A C ε γ : ℝ) (t : Time) :
    ∂ₜ (fun t : Time => A + ε * exp (γ * t.val) * C) t = ε * exp (γ * t.val) * γ * C := by
  have hd : DifferentiableAt ℝ (fun t : Time => A + ε * exp (γ * t.val) * C) ⟨t.val⟩ := by
    fun_prop
  have h1 := Time.hasDerivAt_comp_toRealCLE_symm _ t.val hd
  have h2 : HasDerivAt (fun r : ℝ => A + ε * exp (γ * r) * C) (ε * exp (γ * t.val) * γ * C)
      t.val :=
    ((((((hasDerivAt_id' t.val).const_mul γ).exp).const_mul ε).mul_const C).const_add A).congr_deriv
      (by ring)
  exact h1.unique h2

/-- The derivative at zero of a polynomial of the second degree. -/
private lemma hasDerivAt_quadratic (a b c : ℝ) :
    HasDerivAt (fun ε : ℝ => a + ε * b + ε ^ 2 * c) b 0 := by
  refine ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).congr_deriv ?_
  simp

/-- Ohm's law for a growing mode to first order in the amplitude is
`γ ψ₁ - k ψ₀' χ₁ = (η / μ₀) (ψ₁'' - k² ψ₁)`. -/
lemma hasDerivAt_ohmResidual_sheet (𝓕 : FreeSpace) (η B₀ : ℝ)
    (h₁ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x) (h₂ : ∀ x, HasDerivAt ψ₀' (ψ₀'' x) x)
    (g₁ : ∀ x, HasDerivAt ψ₁ (ψ₁' x) x) (g₂ : ∀ x, HasDerivAt ψ₁' (ψ₁'' x) x)
    (f₁ : ∀ x, HasDerivAt χ₁ (χ₁' x) x) (t : Time) (x : Space) :
    HasDerivAt (fun ε => ohmResidual 𝓕 η B₀ (growingStream χ₁ k γ ε) (growingFlux ψ₀ ψ₁ k γ ε) t x)
      (exp (γ * t.val) * cos (k * x 1) * (γ * ψ₁ (x 0) - k * ψ₀' (x 0) * χ₁ (x 0) -
        η / 𝓕.μ₀ * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)))) 0 := by
  have hpoly : (fun ε => ohmResidual 𝓕 η B₀ (growingStream χ₁ k γ ε)
      (growingFlux ψ₀ ψ₁ k γ ε) t x) = fun ε => -(η / 𝓕.μ₀ * ψ₀'' (x 0)) +
        ε * (exp (γ * t.val) * cos (k * x 1) * (γ * ψ₁ (x 0) - k * ψ₀' (x 0) * χ₁ (x 0) -
          η / 𝓕.μ₀ * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)))) +
        ε ^ 2 * (-(exp (γ * t.val) ^ 2 * k * (χ₁' (x 0) * ψ₁ (x 0) * sin (k * x 1) ^ 2 +
          χ₁ (x 0) * ψ₁' (x 0) * cos (k * x 1) ^ 2))) := by
    funext ε
    have a := deriv_layer (x := x) (ε * exp (γ * t.val)) (h₁ _) (g₁ _) (hasDerivAt_trig k _).2.2.1
    have b := deriv_layer (x := x) (g := fun _ => 0) (ε * exp (γ * t.val)) (hasDerivAt_const _ 0)
      (f₁ _) (hasDerivAt_trig k _).1
    have e : growingStream χ₁ k γ ε t =
        fun x => 0 + ε * exp (γ * t.val) * (χ₁ (x 0) * sin (k * x 1)) := by
      funext x
      rw [growingStream, zero_add]
    have c := congrFun (perpLaplacian_layer (ε * exp (γ * t.val)) h₁ h₂ g₁ g₂
      (fun y => (hasDerivAt_trig k y).2.2.1) (fun y => (hasDerivAt_trig k y).2.2.2)) x
    rw [ohmResidual, poissonBracket, e]
    unfold growingFlux
    rw [time_deriv_growing, a.1, a.2.1, b.1, b.2.1, b.2.2, c]
    ring
  rw [hpoly]
  exact hasDerivAt_quadratic _ _ _

/-- The equation for the vorticity of a growing mode to first order in the amplitude is
`ρ γ (χ₁'' - k² χ₁) = -(k / μ₀) (ψ₀' (ψ₁'' - k² ψ₁) - ψ₀''' ψ₁)`. -/
lemma hasDerivAt_vorticityResidual_sheet (𝓕 : FreeSpace) (ρ B₀ : ℝ)
    (h₁ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x) (h₂ : ∀ x, HasDerivAt ψ₀' (ψ₀'' x) x)
    (h₃ : ∀ x, HasDerivAt ψ₀'' (ψ₀''' x) x)
    (g₁ : ∀ x, HasDerivAt ψ₁ (ψ₁' x) x) (g₂ : ∀ x, HasDerivAt ψ₁' (ψ₁'' x) x)
    (g₃ : ∀ x, HasDerivAt ψ₁'' (ψ₁''' x) x)
    (f₁ : ∀ x, HasDerivAt χ₁ (χ₁' x) x) (f₂ : ∀ x, HasDerivAt χ₁' (χ₁'' x) x)
    (f₃ : ∀ x, HasDerivAt χ₁'' (χ₁''' x) x) (t : Time) (x : Space) :
    HasDerivAt (fun ε =>
        vorticityResidual 𝓕 ρ B₀ (growingStream χ₁ k γ ε) (growingFlux ψ₀ ψ₁ k γ ε) t x)
      (exp (γ * t.val) * sin (k * x 1) * (ρ * γ * (χ₁'' (x 0) - k ^ 2 * χ₁ (x 0)) +
        k / 𝓕.μ₀ * (ψ₀' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)) - ψ₀''' (x 0) * ψ₁ (x 0)))) 0 := by
  have hL {f f' f'' f''' : ℝ → ℝ} (e₁ : ∀ x, HasDerivAt f (f' x) x)
      (e₃ : ∀ x, HasDerivAt f'' (f''' x) x) (y : ℝ) :
      HasDerivAt (fun x => f'' x - k ^ 2 * f x) (f''' y - k ^ 2 * f' y) y :=
    (e₃ y).fun_sub ((e₁ y).const_mul (k ^ 2))
  have hpoly : (fun ε =>
      vorticityResidual 𝓕 ρ B₀ (growingStream χ₁ k γ ε) (growingFlux ψ₀ ψ₁ k γ ε) t x) =
      fun ε => 0 + ε * (exp (γ * t.val) * sin (k * x 1) *
          (ρ * γ * (χ₁'' (x 0) - k ^ 2 * χ₁ (x 0)) +
        k / 𝓕.μ₀ * (ψ₀' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)) - ψ₀''' (x 0) * ψ₁ (x 0)))) +
        ε ^ 2 * (exp (γ * t.val) ^ 2 * k * sin (k * x 1) * cos (k * x 1) *
          (ρ * (χ₁' (x 0) * (χ₁'' (x 0) - k ^ 2 * χ₁ (x 0)) -
            χ₁ (x 0) * (χ₁''' (x 0) - k ^ 2 * χ₁' (x 0))) +
          (ψ₁' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)) -
            ψ₁ (x 0) * (ψ₁''' (x 0) - k ^ 2 * ψ₁' (x 0))) / 𝓕.μ₀)) := by
    funext ε
    set A := ε * exp (γ * t.val) with hA
    have e (t : Time) : growingStream χ₁ k γ ε t =
        fun x => (fun _ : ℝ => (0 : ℝ)) (x 0) +
          ε * exp (γ * t.val) * (χ₁ (x 0) * sin (k * x 1)) := by
      funext x
      simp only [growingStream, zero_add]
    have lχ (t : Time) : perpLaplacian (growingStream χ₁ k γ ε t) = fun x =>
        0 + ε * exp (γ * t.val) * ((χ₁'' (x 0) - k ^ 2 * χ₁ (x 0)) * sin (k * x 1)) := by
      rw [e]
      exact perpLaplacian_layer (ε * exp (γ * t.val)) (fun _ => hasDerivAt_const _ 0)
        (fun _ => hasDerivAt_const _ 0) f₁ f₂ (fun y => (hasDerivAt_trig k y).1)
          (fun y => (hasDerivAt_trig k y).2.1)
    have lψ : perpLaplacian (growingFlux ψ₀ ψ₁ k γ ε t) = fun x =>
        ψ₀'' (x 0) + A * ((ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)) * cos (k * x 1)) :=
      perpLaplacian_layer A h₁ h₂ g₁ g₂ (fun y => (hasDerivAt_trig k y).2.2.1)
        (fun y => (hasDerivAt_trig k y).2.2.2)
    have a := deriv_layer (x := x) A (h₁ _) (g₁ _) (hasDerivAt_trig k _).2.2.1
    have a' := deriv_layer (x := x) A (h₃ _) (hL g₁ g₃ _) (hasDerivAt_trig k _).2.2.1
    have b := deriv_layer (x := x) (g := fun _ => 0) A (hasDerivAt_const _ 0)
      (f₁ _) (hasDerivAt_trig k _).1
    have b' := deriv_layer (x := x) (g := fun _ => 0) A (hasDerivAt_const _ 0)
      (hL f₁ f₃ _) (hasDerivAt_trig k _).1
    rw [vorticityResidual, poissonBracket, poissonBracket, lψ]
    simp only [lχ]
    rw [time_deriv_growing, e]
    unfold growingFlux
    rw [a.1, a.2.1, a'.1, a'.2.1, a'.2.2, b.1, b.2.1, b'.1, b'.2.1, hA]
    ring
  rw [hpoly]
  exact hasDerivAt_quadratic _ _ _

/-- The equations of reduced magnetohydrodynamics state that the two residuals vanish. -/
lemma isReducedMHD_iff_residual {𝓕 : FreeSpace} {ρ η B₀ : ℝ} {χ ψ : Time → Space → ℝ}
    (hχ : ContDiff ℝ 3 ↿χ) (hψ : ContDiff ℝ 3 ↿ψ) :
    IsReducedMHD 𝓕 ρ η B₀ χ ψ ↔
      ∀ t x, ohmResidual 𝓕 η B₀ χ ψ t x = 0 ∧ vorticityResidual 𝓕 ρ B₀ χ ψ t x = 0 := by
  have hd (f : Space → ℝ) (i : Fin 3) (x : Space) :
      ∂[i] (fun x => -(f x / 𝓕.μ₀)) x = -(∂[i] f x / 𝓕.μ₀) := by
    have h1 : (fun x => -(f x / 𝓕.μ₀)) = (-𝓕.μ₀⁻¹) • f := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, Space.deriv_eq, Space.deriv_eq, fderiv_const_smul_field, Pi.smul_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h t x
    have h1 := h.flux t x
    have h2 := h.vorticity t x
    rw [poissonBracket, poissonBracket, hd, hd, hd] at h2
    constructor
    · rw [ohmResidual]
      linarith
    · rw [vorticityResidual, poissonBracket, poissonBracket, h2]
      ring
  · intro h
    refine ⟨fun t x => ?_, fun t x => ?_, hχ, hψ⟩
    · have h1 := (h t x).1
      rw [ohmResidual] at h1
      linarith
    · have h2 := (h t x).2
      rw [vorticityResidual] at h2
      rw [eq_neg_of_add_eq_zero_left h2, poissonBracket, poissonBracket, hd, hd, hd]
      ring

end LinearEquations

/-!

## B. The equations of the layer

-/

/-- The equations of the resistive layer with the constant flux `Ψ`. The function `ψ'` is the
derivative of the flux, with the derivative `ψ''`, and the stream function `χ` is bounded. The
number `κ` is the product of the wave number and the second derivative of the equilibrium flux. -/
structure IsResistiveLayer (𝓕 : FreeSpace) (ρ η γ κ Ψ : ℝ) (χ χ' χ'' ψ' ψ'' : ℝ → ℝ) : Prop where
  /-- The derivative of the stream function. -/
  hasDerivAt_stream : ∀ x, HasDerivAt χ (χ' x) x
  /-- The second derivative of the stream function. -/
  hasDerivAt_streamDeriv : ∀ x, HasDerivAt χ' (χ'' x) x
  /-- The second derivative of the flux. -/
  hasDerivAt_fluxDeriv : ∀ x, HasDerivAt ψ' (ψ'' x) x
  /-- Ohm's law. -/
  ohm : ∀ x, γ * Ψ - κ * x * χ x = η / 𝓕.μ₀ * ψ'' x
  /-- The equation of motion. -/
  motion : ∀ x, ρ * γ * χ'' x = -(κ / 𝓕.μ₀) * x * ψ'' x
  /-- The stream function is bounded. -/
  bounded : ∃ C, ∀ x, |χ x| ≤ C

/-- The width `(ρ η γ / κ²)^(1/4)` of the resistive layer. -/
noncomputable def resistiveLayerWidth (ρ η γ κ : ℝ) : ℝ := (ρ * η * γ / κ ^ 2) ^ (1 / 4 : ℝ)

variable {𝓕 : FreeSpace} {ρ η γ κ Ψ : ℝ}

/-- The width of the layer is positive. -/
lemma resistiveLayerWidth_pos (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (hκ : κ ≠ 0) :
    0 < resistiveLayerWidth ρ η γ κ := Real.rpow_pos_of_pos (by positivity) _

/-- The fourth power of the width of the layer. -/
lemma resistiveLayerWidth_pow_four (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) :
    resistiveLayerWidth ρ η γ κ ^ 4 = ρ * η * γ / κ ^ 2 := by
  rw [resistiveLayerWidth, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-!

## C. The solution in the layer

-/

/-- The amplitude `κ δ³ Ψ / (ρ η)` of the stream function in the layer of the width `δ`. -/
noncomputable def resistiveLayerAmplitude (ρ η γ κ Ψ : ℝ) : ℝ :=
  κ * resistiveLayerWidth ρ η γ κ ^ 3 * Ψ / (ρ * η)

/-- A relation between the amplitude and the width. -/
private lemma amplitude_mul (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (hκ : κ ≠ 0) :
    κ * resistiveLayerWidth ρ η γ κ * resistiveLayerAmplitude ρ η γ κ Ψ = γ * Ψ := by
  have h := resistiveLayerWidth_pow_four (κ := κ) hρ hη hγ
  have h1 : κ * resistiveLayerWidth ρ η γ κ * resistiveLayerAmplitude ρ η γ κ Ψ =
      κ ^ 2 * resistiveLayerWidth ρ η γ κ ^ 4 * Ψ / (ρ * η) := by
    rw [resistiveLayerAmplitude]
    ring
  rw [h1, h]
  field_simp

namespace IsResistiveLayer

variable {χ χ' χ'' ψ' ψ'' : ℝ → ℝ}

/-- The stream function in the layer is a multiple of the bounded solution of `y'' = X² y - X`,
where `X = x / δ`. -/
lemma streamFunction_eq (h : IsResistiveLayer 𝓕 ρ η γ κ Ψ χ χ' χ'' ψ' ψ'')
    (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (hκ : κ ≠ 0) (x : ℝ) :
    χ x = resistiveLayerAmplitude ρ η γ κ Ψ *
      Real.forcedOscillator (x / resistiveLayerWidth ρ η γ κ) := by
  have hμ := 𝓕.μ₀_pos
  have hδ := resistiveLayerWidth_pos hρ hη hγ hκ
  have hδ4 := resistiveLayerWidth_pow_four (κ := κ) hρ hη hγ
  have hc := amplitude_mul (Ψ := Ψ) hρ hη hγ hκ
  set d := resistiveLayerWidth ρ η γ κ
  set c := resistiveLayerAmplitude ρ η γ κ Ψ
  obtain ⟨C, hC⟩ := h.bounded
  have hδ4' : d ^ 4 * κ ^ 2 = ρ * η * γ := by
    rw [hδ4]
    field_simp
  have hmul (X : ℝ) : HasDerivAt (fun X => d * X) d X := by
    simpa using (hasDerivAt_id' X).const_mul d
  have hχ (x : ℝ) : ρ * η * γ * χ'' x = κ ^ 2 * x ^ 2 * χ x - κ * x * (γ * Ψ) := by
    have h1 := h.ohm x
    have h2 := h.motion x
    have h3 : ψ'' x = 𝓕.μ₀ / η * (γ * Ψ - κ * x * χ x) := by
      rw [h1]
      field_simp
    rw [h3] at h2
    have h4 : ρ * η * γ * χ'' x = η * (ρ * γ * χ'' x) := by ring
    rw [h4, h2]
    field_simp
    ring
  have key := Real.eq_zero_of_bounded_of_oscillator (C := C + |c| * (Real.pi / 2))
    (y := fun X => χ (d * X) - c * Real.forcedOscillator X)
    (y' := fun X => χ' (d * X) * d - c * Real.forcedOscillatorDeriv X)
    (fun X => ((h.hasDerivAt_stream _).comp X (hmul X)).fun_sub
      ((Real.hasDerivAt_forcedOscillator X).const_mul c))
    (fun X => by
      refine ((((h.hasDerivAt_streamDeriv _).comp X (hmul X)).mul_const d).fun_sub
        ((Real.hasDerivAt_forcedOscillatorDeriv X).const_mul c)).congr_deriv ?_
      have h5 := hχ (d * X)
      have h6 : ρ * η * γ ≠ 0 := by positivity
      have h7 : χ'' (d * X) * d * d = X ^ 2 * χ (d * X) - c * X := by
        refine mul_left_cancel₀ h6 ?_
        have h8 : ρ * η * γ * (χ'' (d * X) * d * d) = d ^ 2 * (ρ * η * γ * χ'' (d * X)) := by ring
        rw [h8, h5, ← hc, ← hδ4']
        ring
      rw [h7]
      ring)
    (fun X => (abs_sub _ _).trans (add_le_add (hC _) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_forcedOscillator_le X) (abs_nonneg c))))
    (x / d)
  simp only [mul_div_cancel₀ x hδ.ne'] at key
  exact sub_eq_zero.mp key

/-- The second derivative of the flux in the layer is
`(μ₀ γ Ψ / η) (1 - X y(X))` with `X = x / δ`. -/
lemma fluxSecondDeriv_eq (h : IsResistiveLayer 𝓕 ρ η γ κ Ψ χ χ' χ'' ψ' ψ'')
    (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (hκ : κ ≠ 0) (x : ℝ) :
    ψ'' x = 𝓕.μ₀ * γ * Ψ / η * (1 - x / resistiveLayerWidth ρ η γ κ *
      Real.forcedOscillator (x / resistiveLayerWidth ρ η γ κ)) := by
  have hμ := 𝓕.μ₀_pos
  have hδ := (resistiveLayerWidth_pos hρ hη hγ hκ).ne'
  have hc := amplitude_mul (Ψ := Ψ) hρ hη hγ hκ
  have h1 := h.ohm x
  rw [h.streamFunction_eq hρ hη hγ hκ] at h1
  set d := resistiveLayerWidth ρ η γ κ
  set c := resistiveLayerAmplitude ρ η γ κ Ψ
  set y := Real.forcedOscillator (x / d)
  have h2 : κ * x * (c * y) = γ * Ψ * (x / d * y) := by
    rw [← hc]
    field_simp
  rw [h2] at h1
  have h3 : ψ'' x = 𝓕.μ₀ / η * (η / 𝓕.μ₀ * ψ'' x) := by field_simp
  rw [h3, ← h1]
  ring

/-- The derivative of the flux has limits on both sides of the layer. Their difference is
`(μ₀ γ δ / η) I Ψ`, where `δ` is the width of the layer and `I = √2 Γ(3/4)²`. -/
lemma tendsto_fluxDeriv (h : IsResistiveLayer 𝓕 ρ η γ κ Ψ χ χ' χ'' ψ' ψ'')
    (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (hκ : κ ≠ 0) :
    ∃ l r, Tendsto ψ' atBot (𝓝 l) ∧ Tendsto ψ' atTop (𝓝 r) ∧
      r - l = 𝓕.μ₀ * γ * resistiveLayerWidth ρ η γ κ / η * Real.forcedOscillatorConst * Ψ := by
  have hδ := resistiveLayerWidth_pos hρ hη hγ hκ
  obtain ⟨hi, hval⟩ := Real.integral_one_sub_mul_forcedOscillator
  have hψ := funext (h.fluxSecondDeriv_eq hρ hη hγ hκ)
  set d := resistiveLayerWidth ρ η γ κ
  have hint : Integrable ψ'' := by
    rw [hψ]
    exact (hi.comp_div hδ.ne').const_mul _
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => h.hasDerivAt_fluxDeriv x) hint.integrableOn
  have hr := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => h.hasDerivAt_fluxDeriv x) hint.integrableOn
  refine ⟨_, _, hl, hr, ?_⟩
  rw [← integral_of_hasDerivAt_of_tendsto h.hasDerivAt_fluxDeriv hint hl hr, hψ,
    integral_const_mul, Measure.integral_comp_div (fun X => 1 - X * Real.forcedOscillator X) d,
    hval, abs_of_pos hδ, smul_eq_mul]
  ring

end IsResistiveLayer

/-- The equations of the layer have a solution for every growth rate `γ > 0` and every flux `Ψ`. -/
lemma exists_isResistiveLayer (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ)
    (hκ : κ ≠ 0) (Ψ : ℝ) :
    ∃ χ χ' χ'' ψ' ψ'' : ℝ → ℝ, IsResistiveLayer 𝓕 ρ η γ κ Ψ χ χ' χ'' ψ' ψ'' := by
  have hμ := 𝓕.μ₀_pos
  have hδ := resistiveLayerWidth_pos hρ hη hγ hκ
  have hδ4 := resistiveLayerWidth_pow_four (κ := κ) hρ hη hγ
  have hc := amplitude_mul (Ψ := Ψ) hρ hη hγ hκ
  set d := resistiveLayerWidth ρ η γ κ
  set c := resistiveLayerAmplitude ρ η γ κ Ψ
  have hδ4' : d ^ 4 * κ ^ 2 = ρ * η * γ := by
    rw [hδ4]
    field_simp
  have hdiv (x : ℝ) : HasDerivAt (fun x => x / d) (1 / d) x := (hasDerivAt_id' x).div_const d
  have hcy : Continuous fun x : ℝ =>
      𝓕.μ₀ * γ * Ψ / η * (1 - x / d * Real.forcedOscillator (x / d)) :=
    continuous_const.mul (continuous_const.sub ((continuous_id.div_const d).mul
      (Real.continuous_forcedOscillator.comp (continuous_id.div_const d))))
  refine ⟨fun x => c * Real.forcedOscillator (x / d),
    fun x => c * (Real.forcedOscillatorDeriv (x / d) * (1 / d)),
    fun x => c * (((x / d) ^ 2 * Real.forcedOscillator (x / d) - x / d) * (1 / d) * (1 / d)),
    fun x => ∫ s in (0 : ℝ)..x, 𝓕.μ₀ * γ * Ψ / η * (1 - s / d * Real.forcedOscillator (s / d)),
    fun x => 𝓕.μ₀ * γ * Ψ / η * (1 - x / d * Real.forcedOscillator (x / d)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => ((Real.hasDerivAt_forcedOscillator _).comp x (hdiv x)).const_mul c
  · exact fun x =>
      (((Real.hasDerivAt_forcedOscillatorDeriv _).comp x (hdiv x)).mul_const (1 / d)).const_mul c
  · exact fun x => intervalIntegral.integral_hasDerivAt_right (hcy.intervalIntegrable _ _)
      (hcy.stronglyMeasurableAtFilter _ _) hcy.continuousAt
  · intro x
    have h2 : κ * x * (c * Real.forcedOscillator (x / d)) =
        γ * Ψ * (x / d * Real.forcedOscillator (x / d)) := by
      rw [← hc]
      field_simp
    rw [h2]
    field_simp
  · intro x
    have h3 : ρ * γ = d ^ 4 * κ ^ 2 / η := by
      rw [hδ4']
      field_simp
    have h4 : 𝓕.μ₀ * γ * Ψ / η = 𝓕.μ₀ / η * (κ * d * c) := by
      rw [hc]
      ring
    rw [h3, h4]
    field_simp
    ring
  · refine ⟨|c| * (Real.pi / 2), fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_forcedOscillator_le _) (abs_nonneg c)

/-!

## D. The growth rate

-/

/-- The growth rate `(η Δ' / (μ₀ I))^(4/5) (κ² / (ρ η))^(1/5)` of a tearing mode with constant flux
in the resistive layer. -/
noncomputable def tearingGrowthRate (𝓕 : FreeSpace) (ρ η κ Δ : ℝ) : ℝ :=
  (η * Δ / (𝓕.μ₀ * Real.forcedOscillatorConst)) ^ (4 / 5 : ℝ) * (κ ^ 2 / (ρ * η)) ^ (1 / 5 : ℝ)

/-- Two positive numbers are equal if their powers are. -/
private lemma eq_iff_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    a = b ↔ a ^ n = b ^ n :=
  (pow_left_inj₀ ha.le hb.le hn).symm

/-- The fifth power of the growth rate. -/
private lemma tearingGrowthRate_pow {Δ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hΔ : 0 < Δ) : tearingGrowthRate 𝓕 ρ η κ Δ ^ 5 =
      (η * Δ / (𝓕.μ₀ * Real.forcedOscillatorConst)) ^ 4 * (κ ^ 2 / (ρ * η)) := by
  have hμ := 𝓕.μ₀_pos
  have hI := Real.forcedOscillatorConst_pos
  rw [tearingGrowthRate, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul
    (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
  norm_num

/-- Matching of the jump `Δ'` of the outer solution with the jump in the layer determines the growth
rate. -/
lemma tearing_matching_iff {Δ : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ)
    (hκ : κ ≠ 0) (hΔ : 0 < Δ) :
    Δ = 𝓕.μ₀ * γ * resistiveLayerWidth ρ η γ κ / η * Real.forcedOscillatorConst ↔
      γ = tearingGrowthRate 𝓕 ρ η κ Δ := by
  have hμ := 𝓕.μ₀_pos
  have hI := Real.forcedOscillatorConst_pos
  have hδ := resistiveLayerWidth_pos hρ hη hγ hκ
  have hg : 0 < tearingGrowthRate 𝓕 ρ η κ Δ := by
    unfold tearingGrowthRate
    positivity
  rw [eq_iff_pow hΔ (by positivity) (n := 4) (by norm_num),
    eq_iff_pow hγ hg (n := 5) (by norm_num), tearingGrowthRate_pow hρ hη hΔ, mul_pow, div_pow,
    mul_pow, resistiveLayerWidth_pow_four hρ hη hγ]
  set I := Real.forcedOscillatorConst
  constructor
  · intro h
    rw [div_pow, mul_pow, h]
    field_simp
  · intro h
    field_simp at h ⊢
    linear_combination -h

/-- With the flux `Ψ ≠ 0` at the resonant surface there is a growing solution in the layer whose
jump is `Δ' Ψ` if and only if `Δ' > 0`. -/
lemma exists_tearing_growth_iff {Δ : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hκ : κ ≠ 0)
    (hΨ : Ψ ≠ 0) :
    (∃ γ > 0, ∃ χ χ' χ'' ψ' ψ'' : ℝ → ℝ, ∃ l r, IsResistiveLayer 𝓕 ρ η γ κ Ψ χ χ' χ'' ψ' ψ'' ∧
      Tendsto ψ' atBot (𝓝 l) ∧ Tendsto ψ' atTop (𝓝 r) ∧ r - l = Δ * Ψ) ↔ 0 < Δ := by
  have hμ := 𝓕.μ₀_pos
  have hI := Real.forcedOscillatorConst_pos
  constructor
  · rintro ⟨γ, hγ, χ, χ', χ'', ψ', ψ'', l, r, h, hl, hr, hlr⟩
    obtain ⟨l', r', hl', hr', h1⟩ := h.tendsto_fluxDeriv hρ hη hγ hκ
    rw [tendsto_nhds_unique hl' hl, tendsto_nhds_unique hr' hr, hlr] at h1
    rw [mul_right_cancel₀ hΨ h1]
    have hδ := resistiveLayerWidth_pos hρ hη hγ hκ
    positivity
  · intro hΔ
    have hγ : 0 < tearingGrowthRate 𝓕 ρ η κ Δ := by
      unfold tearingGrowthRate
      positivity
    obtain ⟨χ, χ', χ'', ψ', ψ'', h⟩ := exists_isResistiveLayer hρ hη hγ hκ Ψ
    obtain ⟨l, r, hl, hr, h1⟩ := h.tendsto_fluxDeriv hρ hη hγ hκ
    refine ⟨_, hγ, χ, χ', χ'', ψ', ψ'', l, r, h, hl, hr, ?_⟩
    rw [h1, ← (tearing_matching_iff hρ hη hγ hκ hΔ).mpr rfl]

/-- The growth rate for a magnetic field `B₀ x / a` near the resonant surface. With the resistive
time `τ_R = μ₀ a² / η` and the Alfvén time `τ_A = a √(μ₀ ρ) / B₀` it is
`(Δ' a / I)^(4/5) (k a)^(2/5) τ_R^(-3/5) τ_A^(-2/5)`. -/
lemma tearingGrowthRate_eq {Δ B₀ a k : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hk : 0 < k)
    (hB : 0 < B₀) (ha : 0 < a) (hΔ : 0 < Δ) :
    tearingGrowthRate 𝓕 ρ η (k * (B₀ / a)) Δ =
      (Δ * a / Real.forcedOscillatorConst) ^ (4 / 5 : ℝ) * (k * a) ^ (2 / 5 : ℝ) *
        (𝓕.μ₀ * a ^ 2 / η) ^ (-(3 / 5) : ℝ) * (a * √(𝓕.μ₀ * ρ) / B₀) ^ (-(2 / 5) : ℝ) := by
  have hμ := 𝓕.μ₀_pos
  have hI := Real.forcedOscillatorConst_pos
  have hg : 0 < tearingGrowthRate 𝓕 ρ η (k * (B₀ / a)) Δ := by
    unfold tearingGrowthRate
    positivity
  have hs : √(𝓕.μ₀ * ρ) ^ 2 = 𝓕.μ₀ * ρ := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √(𝓕.μ₀ * ρ) := Real.sqrt_pos.mpr (by positivity)
  generalize √(𝓕.μ₀ * ρ) = s at *
  have e {z : ℝ} (hz : 0 < z) (s : ℝ) : (z ^ s) ^ 5 = z ^ (s * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
  rw [eq_iff_pow hg (by positivity) (n := 5) (by norm_num), tearingGrowthRate_pow hρ hη hΔ]
  simp only [mul_pow]
  rw [e (by positivity), e (by positivity), e (by positivity),
    e (by positivity)]
  norm_num
  set I := Real.forcedOscillatorConst
  field_simp
  rw [hs]

end Plasma
