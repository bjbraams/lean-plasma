/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The Shafranov shift

The outward shift of the magnetic surfaces in a tokamak with a large aspect ratio.

## i. Overview

A tokamak with a large aspect ratio is close to a straight cylinder with circular flux surfaces. Let
`κ = 1 / R₀` be the curvature of the magnetic axis and use the coordinates `x = R - R₀` and `Z` with
`r² = x² + Z²`. The flux surface of radius `r` is a circle whose center is displaced outward by
`κ D(r)`. To first order in `κ` the flux function is

`ψ = ψ₀(r) - κ D(r) ψ₀'(r) x / r`.

The profile functions are ordered such that `q(ψ) = μ₀ R₀² P'(ψ)` and `h(ψ) = G(ψ) G'(ψ)` do not
depend on `κ`. At order zero the Grad–Shafranov equation is the equation
`(r ψ₀')' / r = -q(ψ₀) - h(ψ₀)` of a cylindrical pinch. The terms of first order in `κ` vanish if
and only if the shift satisfies

`(r ψ₀'² D')' = r (2 r q(ψ₀) ψ₀' - ψ₀'²)`.

With the poloidal field `B_θ = ψ₀' / R₀`, the pressure gradient `p' = P'(ψ₀) ψ₀'` and the shift
`Δ = D / R₀` this is Shafranov's equation

`(r B_θ² Δ')' = (r / R₀) (2 μ₀ r p' - B_θ²)`.

If the pressure does not increase with the radius then `Δ' < 0`. The centers of the inner surfaces
lie further out.

## ii. Key results

- `Plasma.shiftedFlux` : The flux function of first order.
- `Plasma.hasDerivAt_shiftedFlux_circle` : The surfaces are displaced circles to first order.
- `Plasma.gradShafranov_localCoordinates` : The Grad–Shafranov equation in the local coordinates.
- `Plasma.shafranovShift_iff` : The equation for the shift.
- `Plasma.shafranovShift_strictAntiOn` : The inner surfaces lie further out.

## iii. Table of contents

- A. The flux function of displaced circles
- B. The Grad–Shafranov equation in local coordinates
- C. The equation for the shift
- D. The sign of the shift

## iv. References

* V. D. Shafranov, Plasma equilibrium in a magnetic field. [ref: shafranov_1966]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Filter Set Topology

/-!

## A. The flux function of displaced circles

-/

/-- The distance `√(x² + Z²)` from the axis. -/
noncomputable def axisDistance (x Z : ℝ) : ℝ := √(x ^ 2 + Z ^ 2)

/-- The flux function `ψ₀(r) - κ D(r) ψ₀'(r) x / r` for circular flux surfaces with the outward
displacement `κ D(r)`, to first order in the curvature `κ` of the magnetic axis. -/
noncomputable def shiftedFlux (ψ₀ D : ℝ → ℝ) (κ x Z : ℝ) : ℝ :=
  ψ₀ (axisDistance x Z) - κ * (D (axisDistance x Z) * deriv ψ₀ (axisDistance x Z) *
    (x / axisDistance x Z))

/-- The square of the distance from the axis. -/
private lemma axisDistance_sq (x Z : ℝ) : axisDistance x Z ^ 2 = x ^ 2 + Z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The distance is symmetric in the two coordinates. -/
private lemma axisDistance_comm (x Z : ℝ) : axisDistance x Z = axisDistance Z x := by
  rw [axisDistance, axisDistance, add_comm]

/-- The derivative of the distance with respect to `x`. -/
private lemma hasDerivAt_axisDistance {x Z : ℝ} (h : 0 < axisDistance x Z) :
    HasDerivAt (fun x => axisDistance x Z) (x / axisDistance x Z) x := by
  have h1 : x ^ 2 + Z ^ 2 ≠ 0 := by
    rw [← axisDistance_sq]
    positivity
  refine (((hasDerivAt_pow 2 x).add_const (Z ^ 2)).sqrt h1).congr_deriv ?_
  rw [axisDistance]
  field_simp
  ring

/-- The distance is positive near a point where it is positive. -/
private lemma eventually_axisDistance_pos {x Z : ℝ} (h : 0 < axisDistance x Z) :
    ∀ᶠ s in 𝓝 x, 0 < axisDistance s Z :=
  (hasDerivAt_axisDistance h).continuousAt.eventually (lt_mem_nhds h)

/-- To first order in `κ` the flux function has the value `ψ₀(r)` on the circle of radius `r` with
the center at `x = κ D(r)`. -/
lemma hasDerivAt_shiftedFlux_circle {ψ₀ D : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hψ : DifferentiableAt ℝ ψ₀ r) (hψ' : ContinuousAt (deriv ψ₀) r) (hD : ContinuousAt D r)
    (θ : ℝ) :
    HasDerivAt (fun κ => shiftedFlux ψ₀ D κ (κ * D r + r * Real.cos θ) (r * Real.sin θ)) 0 0 := by
  have h0 : axisDistance (0 * D r + r * Real.cos θ) (r * Real.sin θ) = r := by
    rw [axisDistance, show (0 * D r + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hr.le]
  have h1 : HasDerivAt (fun κ : ℝ => κ * D r + r * Real.cos θ) (D r) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (D r)).add_const (r * Real.cos θ)
  have h2 : HasDerivAt (fun κ => axisDistance (κ * D r + r * Real.cos θ) (r * Real.sin θ))
      (Real.cos θ * D r) 0 := by
    have h3 := (hasDerivAt_axisDistance (x := 0 * D r + r * Real.cos θ) (Z := r * Real.sin θ)
      (by rwa [h0])).comp (0 : ℝ) h1
    refine h3.congr_deriv ?_
    rw [h0]
    field_simp
    ring
  have h4 : HasDerivAt (fun κ => ψ₀ (axisDistance (κ * D r + r * Real.cos θ) (r * Real.sin θ)))
      (deriv ψ₀ r * (Real.cos θ * D r)) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := ψ₀) (by rw [h0]; exact hψ.hasDerivAt) h2
  set g : ℝ → ℝ := fun κ => D (axisDistance (κ * D r + r * Real.cos θ) (r * Real.sin θ)) *
    deriv ψ₀ (axisDistance (κ * D r + r * Real.cos θ) (r * Real.sin θ)) *
      ((κ * D r + r * Real.cos θ) / axisDistance (κ * D r + r * Real.cos θ) (r * Real.sin θ))
    with hg
  have h5 : ContinuousAt g 0 := by
    have k1 := h2.continuousAt
    refine ((ContinuousAt.comp (g := D) (by rwa [h0]) k1).mul
      (ContinuousAt.comp (g := deriv ψ₀) (by rwa [h0]) k1)).mul
        (h1.continuousAt.div k1 (by rw [h0]; exact hr.ne'))
  have h6 : HasDerivAt (fun κ => κ * g κ) (g 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (h5.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    rw [slope_def_field]
    field_simp [(show κ ≠ 0 from hκ)]
    simp
  refine (h4.fun_sub h6).congr_deriv ?_
  simp only [hg, h0]
  field_simp
  ring

/-!

## B. The Grad–Shafranov equation in local coordinates

-/

/-- The residual of the Grad–Shafranov equation in the coordinates `x = R - 1 / κ` and `Z`. The
functions `q` and `h` stand for `μ₀ R₀² P'(ψ)` and `G(ψ) G'(ψ)`. -/
noncomputable def localResidual (q h : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ → ℝ) (x Z : ℝ) : ℝ :=
  deriv (fun s => deriv (fun s => f s Z) s) x + deriv (deriv (f x)) Z -
    κ / (1 + κ * x) * deriv (fun s => f s Z) x + (1 + κ * x) ^ 2 * q (f x Z) + h (f x Z)

/-- The residual in local coordinates is the residual of the Grad–Shafranov equation at the major
radius `R = R₀ + x`. -/
lemma gradShafranov_localCoordinates {𝓕 : FreeSpace} {R₀ x Z : ℝ} {P' GG' : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hR₀ : R₀ ≠ 0) (hR : R₀ + x ≠ 0)
    (hf : DifferentiableAt ℝ (fun s => deriv (fun s => f s Z) s) x) :
    gradShafranovOperator (fun R Z => f (R - R₀) Z) (R₀ + x) Z +
        𝓕.μ₀ * (R₀ + x) ^ 2 * P' (f x Z) + GG' (f x Z) =
      localResidual (fun y => 𝓕.μ₀ * R₀ ^ 2 * P' y) GG' (1 / R₀) f x Z := by
  have h1 (r : ℝ) : deriv (fun r => f (r - R₀) Z) r = deriv (fun s => f s Z) (r - R₀) :=
    deriv_comp_sub_const (fun s => f s Z) R₀ r
  have hx : R₀ + x - R₀ = x := by ring
  have h2 : HasDerivAt (fun r => deriv (fun s => f s Z) (r - R₀) / r)
      ((deriv (fun s => deriv (fun s => f s Z) s) x * (R₀ + x) - deriv (fun s => f s Z) x * 1) /
        (R₀ + x) ^ 2) (R₀ + x) := by
    have h3 : HasDerivAt (fun r => deriv (fun s => f s Z) (r - R₀))
        (deriv (fun s => deriv (fun s => f s Z) s) x) (R₀ + x) := by
      have h4 := hf.hasDerivAt
      rw [← hx] at h4
      have h5 := h4.comp_sub_const (R₀ + x) R₀
      rwa [hx] at h5
    have h6 := h3.fun_div (hasDerivAt_id' (R₀ + x)) hR
    rwa [hx] at h6
  rw [gradShafranovOperator, localResidual]
  simp only [h1]
  rw [h2.deriv, hx]
  have h7 : 1 + 1 / R₀ * x ≠ 0 := by
    rw [show 1 + 1 / R₀ * x = (R₀ + x) / R₀ by field_simp]
    exact div_ne_zero hR hR₀
  have h8 : 1 / R₀ / (1 + 1 / R₀ * x) = 1 / (R₀ + x) := by
    field_simp
  rw [h8]
  field_simp
  ring

/-!

## C. The equation for the shift

-/

/-- The first and the second derivative of `a(r) + x b(r)` with respect to `x`. -/
private lemma derivs_radius {a a₁ a₂ b b₁ b₂ : ℝ → ℝ} (ha : ∀ r > 0, HasDerivAt a (a₁ r) r)
    (ha₁ : ∀ r > 0, HasDerivAt a₁ (a₂ r) r) (hb : ∀ r > 0, HasDerivAt b (b₁ r) r)
    (hb₁ : ∀ r > 0, HasDerivAt b₁ (b₂ r) r) {x Z : ℝ} (hr : 0 < axisDistance x Z) :
    HasDerivAt (fun s => a (axisDistance s Z) + s * b (axisDistance s Z))
      (a₁ (axisDistance x Z) * (x / axisDistance x Z) + (b (axisDistance x Z) +
        x * (b₁ (axisDistance x Z) * (x / axisDistance x Z)))) x ∧
    HasDerivAt (fun s => deriv (fun s => a (axisDistance s Z) + s * b (axisDistance s Z)) s)
      (a₂ (axisDistance x Z) * (x / axisDistance x Z) ^ 2 +
        a₁ (axisDistance x Z) * (1 / axisDistance x Z - x ^ 2 / axisDistance x Z ^ 3) +
        (b₁ (axisDistance x Z) * (x / axisDistance x Z) * 2 +
          x * (b₂ (axisDistance x Z) * (x / axisDistance x Z) ^ 2 +
            b₁ (axisDistance x Z) * (1 / axisDistance x Z - x ^ 2 / axisDistance x Z ^ 3)))) x := by
  have key {s : ℝ} (hs : 0 < axisDistance s Z) :
      HasDerivAt (fun s => a (axisDistance s Z) + s * b (axisDistance s Z))
        (a₁ (axisDistance s Z) * (s / axisDistance s Z) + (b (axisDistance s Z) +
          s * (b₁ (axisDistance s Z) * (s / axisDistance s Z)))) s := by
    have h1 := hasDerivAt_axisDistance hs
    have h2 : HasDerivAt (fun s => a (axisDistance s Z)) _ s := (ha _ hs).comp s h1
    have h3 : HasDerivAt (fun s => b (axisDistance s Z)) _ s := (hb _ hs).comp s h1
    refine (h2.fun_add ((hasDerivAt_id' s).fun_mul h3)).congr_deriv ?_
    ring
  refine ⟨key hr, ?_⟩
  have hev : (fun s => deriv (fun s => a (axisDistance s Z) + s * b (axisDistance s Z)) s)
      =ᶠ[𝓝 x] fun s => a₁ (axisDistance s Z) * (s / axisDistance s Z) + (b (axisDistance s Z) +
          s * (b₁ (axisDistance s Z) * (s / axisDistance s Z))) := by
    filter_upwards [eventually_axisDistance_pos hr] with s hs using (key hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 := hasDerivAt_axisDistance hr
  have h2 : HasDerivAt (fun s => a₁ (axisDistance s Z)) _ x := (ha₁ _ hr).comp x h1
  have h3 : HasDerivAt (fun s => b (axisDistance s Z)) _ x := (hb _ hr).comp x h1
  have h4 : HasDerivAt (fun s => b₁ (axisDistance s Z)) _ x := (hb₁ _ hr).comp x h1
  have h5 := (hasDerivAt_id' x).fun_div h1 hr.ne'
  refine ((h2.fun_mul h5).fun_add (h3.fun_add ((hasDerivAt_id' x).fun_mul
    (h4.fun_mul h5)))).congr_deriv ?_
  have := hr.ne'
  field_simp
  ring

/-- The second derivative of `a(r) + x b(r)` with respect to `Z`. -/
private lemma derivs_height {a a₁ a₂ b b₁ b₂ : ℝ → ℝ} (ha : ∀ r > 0, HasDerivAt a (a₁ r) r)
    (ha₁ : ∀ r > 0, HasDerivAt a₁ (a₂ r) r) (hb : ∀ r > 0, HasDerivAt b (b₁ r) r)
    (hb₁ : ∀ r > 0, HasDerivAt b₁ (b₂ r) r) {x Z : ℝ} (hr : 0 < axisDistance x Z) :
    HasDerivAt (deriv fun z => a (axisDistance x z) + x * b (axisDistance x z))
      (a₂ (axisDistance x Z) * (Z / axisDistance x Z) ^ 2 +
        a₁ (axisDistance x Z) * (1 / axisDistance x Z - Z ^ 2 / axisDistance x Z ^ 3) +
          x * (b₂ (axisDistance x Z) * (Z / axisDistance x Z) ^ 2 +
            b₁ (axisDistance x Z) * (1 / axisDistance x Z - Z ^ 2 / axisDistance x Z ^ 3))) Z := by
  have h1 := (derivs_radius (a := fun r => a r + x * b r) (a₁ := fun r => a₁ r + x * b₁ r)
    (a₂ := fun r => a₂ r + x * b₂ r) (b := fun _ => 0) (b₁ := fun _ => 0) (b₂ := fun _ => 0)
    (fun r h => (ha r h).fun_add ((hb r h).const_mul x))
    (fun r h => (ha₁ r h).fun_add ((hb₁ r h).const_mul x)) (fun r _ => hasDerivAt_const r 0)
    (fun r _ => hasDerivAt_const r 0) (x := Z) (Z := x) (by rwa [axisDistance_comm])).2
  simp only [axisDistance_comm Z x, axisDistance_comm _ x, mul_zero, add_zero, zero_mul] at h1
  refine h1.congr_deriv ?_
  ring

/-- The residual for the flux function `a(r) + κ x b(r)` in terms of the derivatives of `a` and
`b`. The first two terms are the cylindrical operator applied to `a`. -/
private lemma localResidual_eq {a a₁ a₂ b b₁ b₂ : ℝ → ℝ} (q h : ℝ → ℝ)
    (ha : ∀ r > 0, HasDerivAt a (a₁ r) r) (ha₁ : ∀ r > 0, HasDerivAt a₁ (a₂ r) r)
    (hb : ∀ r > 0, HasDerivAt b (b₁ r) r) (hb₁ : ∀ r > 0, HasDerivAt b₁ (b₂ r) r) {x Z : ℝ}
    (hr : 0 < axisDistance x Z) (κ : ℝ) : localResidual q h κ
      (fun x Z => a (axisDistance x Z) + x * (κ * b (axisDistance x Z))) x Z =
    a₂ (axisDistance x Z) + a₁ (axisDistance x Z) / axisDistance x Z +
      κ * (x * (b₂ (axisDistance x Z) + 3 * b₁ (axisDistance x Z) / axisDistance x Z)) -
      κ / (1 + κ * x) * (a₁ (axisDistance x Z) * (x / axisDistance x Z) +
        κ * (b (axisDistance x Z) + x * (b₁ (axisDistance x Z) * (x / axisDistance x Z)))) +
      ((1 + κ * x) ^ 2 - 1) * q (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))) +
      (q (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))) +
        h (a (axisDistance x Z) + κ * (x * b (axisDistance x Z)))) := by
  have hsq := axisDistance_sq x Z
  have hb' : ∀ r > 0, HasDerivAt (fun r => κ * b r) (κ * b₁ r) r :=
    fun r h => (hb r h).const_mul κ
  have hb₁' : ∀ r > 0, HasDerivAt (fun r => κ * b₁ r) (κ * b₂ r) r :=
    fun r h => (hb₁ r h).const_mul κ
  obtain ⟨h1, h2⟩ := derivs_radius ha ha₁ hb' hb₁' hr
  have h3 := derivs_height ha ha₁ hb' hb₁' hr
  rw [localResidual, h1.deriv, h2.deriv, h3.deriv, show x * (κ * b (axisDistance x Z)) =
    κ * (x * b (axisDistance x Z)) by ring]
  generalize q (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))) = Q
  generalize h (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))) = H
  generalize κ / (1 + κ * x) = K
  generalize axisDistance x Z = r at *
  have hZ : Z ^ 2 = r ^ 2 - x ^ 2 := by linarith
  rw [div_pow Z, hZ]
  field_simp
  ring

/-- The derivative of the residual with respect to the curvature `κ` at `κ = 0`. The flux function
is `ψ₀(r) + κ x b(r)`. -/
private lemma hasDerivAt_localResidual {a a₁ a₂ b b₁ b₂ q h : ℝ → ℝ} {c : ℝ}
    (ha : ∀ r > 0, HasDerivAt a (a₁ r) r) (ha₁ : ∀ r > 0, HasDerivAt a₁ (a₂ r) r)
    (hb : ∀ r > 0, HasDerivAt b (b₁ r) r) (hb₁ : ∀ r > 0, HasDerivAt b₁ (b₂ r) r) {x Z : ℝ}
    (hr : 0 < axisDistance x Z) (hq : DifferentiableAt ℝ q (a (axisDistance x Z)))
    (hqh : HasDerivAt (fun y => q y + h y) c (a (axisDistance x Z))) :
    HasDerivAt (fun κ => localResidual q h κ
        (fun x Z => a (axisDistance x Z) + x * (κ * b (axisDistance x Z))) x Z)
      (x * (b₂ (axisDistance x Z) + 3 * b₁ (axisDistance x Z) / axisDistance x Z) -
        a₁ (axisDistance x Z) * (x / axisDistance x Z) + 2 * x * q (a (axisDistance x Z)) +
          c * (x * b (axisDistance x Z))) 0 := by
  simp only [localResidual_eq q h ha ha₁ hb hb₁ hr]
  have l1 (w : ℝ) : HasDerivAt (fun κ : ℝ => κ * w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const w
  have l2 : HasDerivAt (fun κ : ℝ => κ / (1 + κ * x)) 1 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).fun_div ((l1 x).const_add 1) (by simp)).congr_deriv ?_
    simp
  have l3 (y : ℝ) : HasDerivAt (fun κ : ℝ => a (axisDistance x Z) + κ * y) y 0 :=
    (l1 y).const_add _
  have l4 : HasDerivAt (fun κ : ℝ => (1 + κ * x) ^ 2 - 1) (2 * x) 0 := by
    refine ((((l1 x).const_add 1).fun_pow 2).sub_const 1).congr_deriv ?_
    simp
  have l5 : HasDerivAt (fun κ : ℝ => q (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))))
      (deriv q (a (axisDistance x Z)) * (x * b (axisDistance x Z))) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := q) (by simpa using hq.hasDerivAt) (l3 (x * b (axisDistance x Z)))
  have l6 : HasDerivAt (fun κ : ℝ => q (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))) +
      h (a (axisDistance x Z) + κ * (x * b (axisDistance x Z))))
      (c * (x * b (axisDistance x Z))) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := fun y => q y + h y) (by simpa using hqh)
      (l3 (x * b (axisDistance x Z)))
  refine ((((l1 (x * (b₂ (axisDistance x Z) + 3 * b₁ (axisDistance x Z) /
    axisDistance x Z))).const_add (a₂ (axisDistance x Z) + a₁ (axisDistance x Z) /
      axisDistance x Z)).fun_sub (l2.fun_mul ((l1 (b (axisDistance x Z) + x *
        (b₁ (axisDistance x Z) * (x / axisDistance x Z)))).const_add (a₁ (axisDistance x Z) *
          (x / axisDistance x Z))))).fun_add (l4.fun_mul l5) |>.fun_add l6).congr_deriv ?_
  simp

/-- The first two derivatives of the coefficient `-D u / r` of the term of the flux function that
is proportional to `x`. -/
private lemma hasDerivAt_neg_mul_div {D D₁ D₂ u u₁ u₂ : ℝ → ℝ} (e0 : ∀ r, HasDerivAt D (D₁ r) r)
    (e1 : ∀ r, HasDerivAt D₁ (D₂ r) r) (d1 : ∀ r, HasDerivAt u (u₁ r) r)
    (d2 : ∀ r, HasDerivAt u₁ (u₂ r) r) {r : ℝ} (h : 0 < r) :
    HasDerivAt (fun r => -(D r * u r / r))
        (-((D₁ r * u r + D r * u₁ r) / r - D r * u r / r ^ 2)) r ∧
      HasDerivAt (fun r => -((D₁ r * u r + D r * u₁ r) / r - D r * u r / r ^ 2))
        (-((D₂ r * u r + 2 * D₁ r * u₁ r + D r * u₂ r) / r -
          2 * (D₁ r * u r + D r * u₁ r) / r ^ 2 + 2 * D r * u r / r ^ 3)) r := by
  constructor
  · refine (((e0 r).fun_mul (d1 r)).fun_div (hasDerivAt_id' r) h.ne').fun_neg.congr_deriv ?_
    field_simp
  · refine ((((e1 r).fun_mul (d1 r)).fun_add ((e0 r).fun_mul (d2 r))).fun_div
      (hasDerivAt_id' r) h.ne' |>.fun_sub (((e0 r).fun_mul (d1 r)).fun_div
        (hasDerivAt_pow 2 r) (pow_ne_zero 2 h.ne'))).fun_neg.congr_deriv ?_
    push_cast
    field_simp
    ring

/-- The derivative of the equation `ψ₀'' + ψ₀' / r = -(q(ψ₀) + h(ψ₀))` of a cylindrical equilibrium
with respect to the radius. Here `u`, `u₁` and `u₂` are the derivatives of `ψ₀`. -/
private lemma deriv_cylindrical_equilibrium {ψ₀ u u₁ u₂ q h : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (d0 : HasDerivAt ψ₀ (u r) r) (d1 : HasDerivAt u (u₁ r) r) (d2 : HasDerivAt u₁ (u₂ r) r)
    (hqh : HasDerivAt (fun y => q y + h y) c (ψ₀ r))
    (hcyl : ∀ r > 0, u₁ r + u r / r = -q (ψ₀ r) - h (ψ₀ r)) :
    u₂ r + u₁ r / r - u r / r ^ 2 = -(c * u r) := by
  have g1 := d2.fun_add (d1.fun_div (hasDerivAt_id' _) hr.ne')
  have g2 : HasDerivAt (fun r => -(q (ψ₀ r) + h (ψ₀ r))) _ r := (hqh.comp r d0).fun_neg
  have g3 : (fun r => u₁ r + u r / r) =ᶠ[𝓝 r] fun r => -(q (ψ₀ r) + h (ψ₀ r)) := by
    filter_upwards [lt_mem_nhds hr] with r h
    rw [hcyl r h]
    ring
  rw [← g1.unique (g2.congr_of_eventuallyEq g3)]
  field_simp
  ring

/-- The residual of first order in the curvature is a multiple of the difference between the two
sides of the equation for the shift. The numbers `u`, `u₁`, `u₂` are the derivatives of the
cylindrical flux function, `D`, `D₁`, `D₂` are the shift and its derivatives, and the hypothesis is
the derivative of the equation of order zero. -/
private lemma first_order_residual_eq {r x u u₁ u₂ D D₁ D₂ Q c : ℝ} (hr : r ≠ 0) (hu : u ≠ 0)
    (hcyl : u₂ + u₁ / r - u / r ^ 2 = -(c * u)) :
    x * (-((D₂ * u + 2 * D₁ * u₁ + D * u₂) / r - 2 * (D₁ * u + D * u₁) / r ^ 2 +
        2 * D * u / r ^ 3) + 3 * -((D₁ * u + D * u₁) / r - D * u / r ^ 2) / r) - u * (x / r) +
        2 * x * Q + c * (x * -(D * u / r)) =
      -(x / (r ^ 2 * u)) * ((1 * u ^ 2 + r * (2 * u * u₁)) * D₁ + r * u ^ 2 * D₂ -
        r * (2 * r * Q * u - u ^ 2)) := by
  field_simp at hcyl ⊢
  linear_combination (-(x * D)) * hcyl

/-- **The equation for the Shafranov shift.** Let `ψ₀` be the flux function of a cylindrical
equilibrium. The flux function with displaced circular surfaces satisfies the Grad–Shafranov
equation at the point `(x, Z)` to first order in the curvature `κ` of the axis if and only if
`(r ψ₀'² D')' = r (2 r q(ψ₀) ψ₀' - ψ₀'²)` at the radius `r` of this point. Points with `x = 0` are
excluded because the terms of first order are proportional to `x`. -/
lemma shafranovShift_iff {ψ₀ D q h : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ₀) (hD : ContDiff ℝ 2 D)
    (hq : Differentiable ℝ q) (hh : Differentiable ℝ h)
    (hcyl : ∀ r > 0, deriv (deriv ψ₀) r + deriv ψ₀ r / r = -q (ψ₀ r) - h (ψ₀ r)) {x Z : ℝ}
    (hx : x ≠ 0) (hu : deriv ψ₀ (axisDistance x Z) ≠ 0) :
    HasDerivAt (fun κ => localResidual q h κ (shiftedFlux ψ₀ D κ) x Z) 0 0 ↔
      deriv (fun r => r * deriv ψ₀ r ^ 2 * deriv D r) (axisDistance x Z) =
        axisDistance x Z * (2 * axisDistance x Z * q (ψ₀ (axisDistance x Z)) *
          deriv ψ₀ (axisDistance x Z) - deriv ψ₀ (axisDistance x Z) ^ 2) := by
  have hr : 0 < axisDistance x Z := Real.sqrt_pos.mpr (by positivity)
  have d0 (r : ℝ) : HasDerivAt ψ₀ (deriv ψ₀ r) r :=
    (hψ.differentiable (by norm_num) r).hasDerivAt
  have c1 : ContDiff ℝ 2 (deriv ψ₀) := hψ.deriv' (n := 2)
  have c2 : ContDiff ℝ 1 (deriv (deriv ψ₀)) := c1.deriv' (n := 1)
  have d1 (r : ℝ) : HasDerivAt (deriv ψ₀) (deriv (deriv ψ₀) r) r :=
    (c1.differentiable (by norm_num) r).hasDerivAt
  have d2 (r : ℝ) : HasDerivAt (deriv (deriv ψ₀)) (deriv (deriv (deriv ψ₀)) r) r :=
    (c2.differentiable (by norm_num) r).hasDerivAt
  have e0 (r : ℝ) : HasDerivAt D (deriv D r) r := (hD.differentiable (by norm_num) r).hasDerivAt
  have e1 (r : ℝ) : HasDerivAt (deriv D) (deriv (deriv D) r) r :=
    ((hD.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt
  set u := deriv ψ₀
  set D₁ := deriv D
  have hqh : HasDerivAt (fun y => q y + h y)
      (deriv q (ψ₀ (axisDistance x Z)) + deriv h (ψ₀ (axisDistance x Z)))
      (ψ₀ (axisDistance x Z)) := (hq _).hasDerivAt.fun_add (hh _).hasDerivAt
  have hcyl' := deriv_cylindrical_equilibrium hr (d0 _) (d1 _) (d2 _) hqh hcyl
  have hflux : (fun κ => localResidual q h κ (shiftedFlux ψ₀ D κ) x Z) = fun κ =>
      localResidual q h κ (fun x Z => ψ₀ (axisDistance x Z) + x * (κ *
        (-(D (axisDistance x Z) * u (axisDistance x Z) / axisDistance x Z)))) x Z := by
    funext κ
    congr 1
    funext x Z
    rw [shiftedFlux]
    ring
  have hmain := hasDerivAt_localResidual (q := q) (h := h) (fun r _ => d0 r) (fun r _ => d1 r)
    (fun r h => (hasDerivAt_neg_mul_div e0 e1 d1 d2 h).1)
    (fun r h => (hasDerivAt_neg_mul_div e0 e1 d1 d2 h).2) hr (hq _) hqh
  have hrhs := (((hasDerivAt_id' (axisDistance x Z)).fun_mul
    ((d1 (axisDistance x Z)).fun_pow 2)).fun_mul (e1 (axisDistance x Z))).deriv
  rw [hflux, hrhs]
  have hiff (v : ℝ) (F : ℝ → ℝ) (hF : HasDerivAt F v 0) : HasDerivAt F 0 0 ↔ v = 0 :=
    ⟨fun h => hF.unique h, fun h => h ▸ hF⟩
  rw [hiff _ _ hmain, first_order_residual_eq hr.ne' hu hcyl', mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (div_ne_zero hx (mul_ne_zero (pow_ne_zero 2 hr.ne') hu))),
    sub_eq_zero]
  simp

/-- The equation for the shift in physical variables. With the poloidal field `B = ψ₀' / R₀`, the
pressure gradient `p' = P'(ψ₀) ψ₀'`, where `q = μ₀ R₀² P'(ψ₀)`, and the shift `Δ = D / R₀` it is
`(r B² Δ')' = (r / R₀) (2 μ₀ r p' - B²)`. -/
lemma shafranovShift_physical_iff {𝓕 : FreeSpace} {R₀ r p' q : ℝ} {ψ₀ D : ℝ → ℝ} (hR : R₀ ≠ 0)
    (hp : 𝓕.μ₀ * R₀ ^ 2 * p' = q * deriv ψ₀ r) :
    deriv (fun r => r * (deriv ψ₀ r / R₀) ^ 2 * deriv (fun r => D r / R₀) r) r =
        r / R₀ * (2 * 𝓕.μ₀ * r * p' - (deriv ψ₀ r / R₀) ^ 2) ↔
      deriv (fun r => r * deriv ψ₀ r ^ 2 * deriv D r) r =
        r * (2 * r * q * deriv ψ₀ r - deriv ψ₀ r ^ 2) := by
  have h1 : (fun r => r * (deriv ψ₀ r / R₀) ^ 2 * deriv (fun r => D r / R₀) r) =
      fun r => r * deriv ψ₀ r ^ 2 * deriv D r / R₀ ^ 3 := by
    funext r
    rw [deriv_div_const]
    field_simp
  rw [h1, deriv_div_const, div_eq_iff (pow_ne_zero 3 hR)]
  have h2 : r / R₀ * (2 * 𝓕.μ₀ * r * p' - (deriv ψ₀ r / R₀) ^ 2) * R₀ ^ 3 =
      r * (2 * r * q * deriv ψ₀ r - deriv ψ₀ r ^ 2) := by
    field_simp
    linear_combination 2 * r ^ 2 * hp
  rw [h2]

/-!

## D. The sign of the shift

-/

/-- If the pressure `p` does not increase with the radius then the solution `Δ` of Shafranov's
equation that is regular on the axis is strictly decreasing. The centers of the inner surfaces lie
further out than those of the outer surfaces. -/
lemma shafranovShift_strictAntiOn {𝓕 : FreeSpace} {R₀ c : ℝ} {B p' Δ Δ' : ℝ → ℝ} (hR : 0 < R₀)
    (hΔ : ∀ r ∈ Icc 0 c, HasDerivAt Δ (Δ' r) r) (hB : ∀ r ∈ Ioc 0 c, B r ≠ 0)
    (hp : ∀ r ∈ Icc 0 c, p' r ≤ 0)
    (heq : ∀ r ∈ Icc 0 c, HasDerivAt (fun r => r * B r ^ 2 * Δ' r)
      (r / R₀ * (2 * 𝓕.μ₀ * r * p' r - B r ^ 2)) r) : StrictAntiOn Δ (Icc 0 c) := by
  have hμ := 𝓕.μ₀_nonneg
  have hneg : ∀ r ∈ Ioc 0 c, r * B r ^ 2 * Δ' r < 0 := by
    intro r hr
    have hanti : StrictAntiOn (fun r => r * B r ^ 2 * Δ' r) (Icc 0 r) := by
      have hsub : Icc 0 r ⊆ Icc 0 c := Icc_subset_Icc_right hr.2
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 r)
        (fun s hs => (heq s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (heq s (hsub (interior_subset hs))).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      have h1 : 0 < B s ^ 2 := by
        have := hB s ⟨hs.1, hs.2.le.trans hr.2⟩
        positivity
      have h2 : 2 * 𝓕.μ₀ * s * p' s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := hs.1; positivity)
          (hp s ⟨hs.1.le, hs.2.le.trans hr.2⟩)
      exact mul_neg_of_pos_of_neg (div_pos hs.1 hR) (by linarith)
    have h3 := hanti (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1
    simpa using h3
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 c)
    (fun s hs => (hΔ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hΔ s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have h1 := hneg s ⟨hs.1, hs.2.le⟩
  have h2 : 0 < s * B s ^ 2 := by
    have := hB s ⟨hs.1, hs.2.le⟩
    have := hs.1
    positivity
  by_contra h3
  exact absurd (mul_nonneg h2.le (not_lt.mp h3)) (not_le.mpr h1)

end Plasma
