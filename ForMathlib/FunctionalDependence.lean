/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-!

# Functions with proportional derivatives

A function whose derivative is a multiple of `Df` is locally a function of `f`.

## i. Overview

Let `f` and `g` be real functions on a Banach space such that the derivative of `g` is everywhere a
multiple of the derivative of `f`. Near a point where the derivative of `f` is not zero, `g` is a
differentiable function of `f`. On a preconnected set of such points with a constant value of `f`
the function `g` is constant.

## ii. Key results

- `exists_eventually_eq_comp_of_fderiv_eq_smul` : The local statement.
- `IsPreconnected.eq_of_fderiv_eq_smul` : The statement for a level set.

## iii. Table of contents

- A. Proportional derivatives

## iv. References

* None.
-/

@[expose] public section

open Filter Topology

/-!

## A. Proportional derivatives

-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : E → ℝ}

/-- A change of variables in which `f` is linear. Let `L` be the derivative of `f` at `x₀` and
`L v = 1`. The map `x + (f x - L x) v` has the derivative one at `x₀`, and `L` takes the value `f x`
at the image of `x`. With the local inverse `h` of this map, `f ∘ h` is equal to `L`. -/
private lemma exists_chart_comp_eq_fderiv {x₀ v : E} (hf : ContDiffAt ℝ 1 f x₀)
    (hv : fderiv ℝ f x₀ v = 1) :
    ∃ Ψ h : E → E, (∀ x, fderiv ℝ f x₀ (Ψ x) = f x) ∧ ContinuousAt Ψ x₀ ∧
      ContDiffAt ℝ 1 h (Ψ x₀) ∧ (∀ᶠ x in 𝓝 x₀, h (Ψ x) = x) ∧
      ∀ᶠ y in 𝓝 (Ψ x₀), f (h y) = fderiv ℝ f x₀ y := by
  set L := fderiv ℝ f x₀ with hL
  set Ψ : E → E := fun x => x + (f x - L x) • v with hΨ
  have hLΨ (x : E) : L (Ψ x) = f x := by
    simp only [hΨ, map_add, map_smul, hv, smul_eq_mul]
    ring
  have hΨc : ContDiffAt ℝ 1 Ψ x₀ :=
    contDiffAt_id.add ((hf.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have hΨd : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ := by
    have h1 := (hasFDerivAt_id x₀).fun_add
      ((((hf.differentiableAt one_ne_zero).hasFDerivAt).fun_sub L.hasFDerivAt).smul_const v)
    refine h1.congr_fderiv ?_
    ext w
    simp [hL]
  have hstrict := hΨc.hasStrictFDerivAt hΨd one_ne_zero
  have hright := hstrict.eventually_right_inverse
  exact ⟨Ψ, hΨc.localInverse hΨd one_ne_zero, hLΨ, hΨc.continuousAt,
    hΨc.to_localInverse hΨd one_ne_zero, hstrict.eventually_left_inverse,
    hright.mono fun y hy => by rw [← hLΨ]; exact congrArg L hy⟩

omit [CompleteSpace E] in
/-- If `f ∘ h` is equal to `L` near `y` and the derivative of `g` at `h y` is `c` times that of `f`,
then the derivative of `g ∘ h` at `y` is `c L`. -/
private lemma hasFDerivAt_comp_of_fderiv_eq_smul {h : E → E} {L : E →L[ℝ] ℝ} {y : E} {c : ℝ}
    (e1 : DifferentiableAt ℝ h y) (e2 : DifferentiableAt ℝ f (h y))
    (e3 : DifferentiableAt ℝ g (h y)) (e4 : fderiv ℝ g (h y) = c • fderiv ℝ f (h y))
    (e5 : (fun y => f (h y)) =ᶠ[𝓝 y] L) : HasFDerivAt (fun y => g (h y)) (c • L) y := by
  have k1 := e3.hasFDerivAt.comp y e1.hasFDerivAt
  have k2 : (fderiv ℝ f (h y)).comp (fderiv ℝ h y) = L :=
    (e2.hasFDerivAt.comp y e1.hasFDerivAt).unique (L.hasFDerivAt.congr_of_eventuallyEq e5)
  refine k1.congr_fderiv ?_
  rw [e4, ContinuousLinearMap.smul_comp, k2]

omit [CompleteSpace E] in
/-- A function on a ball whose derivative is everywhere a multiple of `L` is constant on segments in
the direction of the kernel of `L`. -/
private lemma eq_of_hasFDerivAt_smul_of_mem_ball {F : E → ℝ} {L : E →L[ℝ] ℝ} {y₀ y z : E} {ε : ℝ}
    (hF : ∀ x ∈ Metric.ball y₀ ε, ∃ c : ℝ, HasFDerivAt F (c • L) x) (hy : y ∈ Metric.ball y₀ ε)
    (hz : z ∈ Metric.ball y₀ ε) (hL : L (z - y) = 0) : F z = F y := by
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => F (y + s • (z - y))) 0 s := by
    obtain ⟨c, hc⟩ := hF _ ((convex_ball y₀ ε).add_smul_sub_mem hy hz hs)
    have h1 : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) s := by
      simpa using ((hasDerivAt_id' s).smul_const (z - y)).const_add y
    refine (hc.comp_hasDerivAt s h1).congr_deriv ?_
    rw [_root_.smul_apply, hL, smul_zero]
  have h2 := constant_of_has_deriv_right_zero
    (f := fun s : ℝ => F (y + s • (z - y))) (a := 0) (b := 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 (by simp)
  simpa using h2

/-- If the derivative of `g` is a multiple of the derivative of `f` near a point where the latter is
not zero, then `g = G ∘ f` near this point, with a function `G` that is differentiable at the value
of `f`. The derivative of `G` is the factor. -/
lemma exists_eventually_eq_comp_of_fderiv_eq_smul {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀)
    (hf0 : fderiv ℝ f x₀ ≠ 0) (hg : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x)
    (hgf : ∀ᶠ x in 𝓝 x₀, ∃ c : ℝ, fderiv ℝ g x = c • fderiv ℝ f x) {c₀ : ℝ}
    (hc₀ : fderiv ℝ g x₀ = c₀ • fderiv ℝ f x₀) :
    ∃ G : ℝ → ℝ, (∀ᶠ x in 𝓝 x₀, g x = G (f x)) ∧ HasDerivAt G c₀ (f x₀) := by
  set L := fderiv ℝ f x₀ with hL
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := by
    obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hf0
    exact ⟨(L w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  -- A change of variables in which `f` is linear.
  obtain ⟨Ψ, h, hLΨ, hcont, hhc, hleft, hfh⟩ := exists_chart_comp_eq_fderiv hf hv
  have hh0 : h (Ψ x₀) = x₀ := hleft.self_of_nhds
  have htend : Tendsto h (𝓝 (Ψ x₀)) (𝓝 x₀) := by
    have := hhc.continuousAt.tendsto
    rwa [hh0] at this
  have hfd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have hhd : ∀ᶠ y in 𝓝 (Ψ x₀), DifferentiableAt ℝ h y :=
    (hhc.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  -- The derivative of `g ∘ h` is a multiple of `L`.
  have hall : ∀ᶠ y in 𝓝 (Ψ x₀), ∃ c : ℝ, HasFDerivAt (fun y => g (h y)) (c • L) y := by
    filter_upwards [hhd, htend.eventually hfd, htend.eventually hg, htend.eventually hgf,
      hfh.eventually_nhds] with y e1 e2 e3 ⟨c, e4⟩ e5
    exact ⟨c, hasFDerivAt_comp_of_fderiv_eq_smul e1 e2 e3 e4 e5⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  set y₀ := Ψ x₀ with hy₀
  refine ⟨fun t => g (h (y₀ + (t - f x₀) • v)), ?_, ?_⟩
  · -- The function `g ∘ h` is constant on segments in the kernel of `L`.
    have hcont2 : Tendsto (fun x => y₀ + (f x - f x₀) • v) (𝓝 x₀) (𝓝 y₀) := by
      have h1 : Tendsto (fun x => y₀ + (f x - f x₀) • v) (𝓝 x₀) (𝓝 (y₀ + (f x₀ - f x₀) • v)) :=
        tendsto_const_nhds.add ((hf.continuousAt.tendsto.sub_const _).smul_const v)
      simpa using h1
    filter_upwards [hleft, hcont.eventually (Metric.ball_mem_nhds y₀ hε),
      hcont2.eventually (Metric.ball_mem_nhds y₀ hε)] with x k1 k2 k3
    rw [eq_of_hasFDerivAt_smul_of_mem_ball hball k2 k3 ?_, k1]
    rw [map_sub, map_add, map_smul, hv, hLΨ, hLΨ]
    simp
  · have h1 : HasFDerivAt (fun y => g (h y)) (c₀ • L) (y₀ + (f x₀ - f x₀) • v) := by
      rw [sub_self, zero_smul, add_zero]
      refine hasFDerivAt_comp_of_fderiv_eq_smul hhd.self_of_nhds ?_ ?_ ?_ hfh
      · rw [hh0]; exact hf.differentiableAt one_ne_zero
      · rw [hh0]; exact hg.self_of_nhds
      · rw [hh0]; exact hc₀
    have h2 : HasDerivAt (fun t : ℝ => y₀ + (t - f x₀) • v) v (f x₀) := by
      simpa using (((hasDerivAt_id' (f x₀)).sub_const (f x₀)).smul_const v).const_add y₀
    refine (h1.comp_hasDerivAt (f x₀) h2).congr_deriv ?_
    rw [_root_.smul_apply, hv, smul_eq_mul, mul_one]

/-- Let `S` be a preconnected set of points with the same value of `f` and with a derivative of `f`
that is not zero. If the derivative of `g` is a multiple of that of `f` near `S` then `g` is
constant on `S`. -/
lemma IsPreconnected.eq_of_fderiv_eq_smul {S : Set E} (hS : IsPreconnected S) {a : ℝ}
    (hfS : ∀ x ∈ S, f x = a) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (hf0 : ∀ x ∈ S, fderiv ℝ f x ≠ 0) (hg : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hgf : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∃ c : ℝ, fderiv ℝ g y = c • fderiv ℝ f y) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : g x = g y := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hloc : IsLocallyConstant fun x : S => g x := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    obtain ⟨c₀, hc₀⟩ := (hgf x x.2).self_of_nhds
    obtain ⟨G, hG, -⟩ := exists_eventually_eq_comp_of_fderiv_eq_smul (hf x x.2) (hf0 x x.2)
      (hg x x.2) (hgf x x.2) hc₀
    have h1 := hG.self_of_nhds
    filter_upwards [continuous_subtype_val.continuousAt.eventually hG] with y hy
    rw [hy, h1, hfS x x.2, hfS y y.2]
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end
