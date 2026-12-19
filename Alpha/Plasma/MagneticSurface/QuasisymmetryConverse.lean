/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.Quasisymmetry
public import Alpha.Plasma.MagneticSurface.QuasisymmetryConditions
public import Mathlib.NumberTheory.Real.Irrational
import Alpha.Mathematics.ForMathlib.MixedPartials
import Alpha.Mathematics.ForMathlib.TorusTransport
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!

# Sufficient conditions for quasisymmetry

The two-term and the triple-product conditions imply quasisymmetry.

## i. Overview

A quasisymmetric field satisfies the two-term condition and the triple-product condition. This
module gives converse statements on one magnetic surface, for a field strength `B (θ, ζ)` with the
period `2 π` in the Boozer angles. The angles exist if the current is tangent to the surfaces, and
then `I` and `G` are constant on each surface. With `D = ∂_ζ + ι ∂_θ`, which is proportional to the
derivative along the field, the conditions are

- `G ∂_θ B - I ∂_ζ B = F D B` with a number `F`, the two-term condition,
- `∂_θ B ∂_ζ (D B) = ∂_ζ B ∂_θ (D B)`, the triple-product condition.

The two-term condition says that `B` is constant on a family of parallel lines. If the direction of
the lines is irrational then `B` is constant on the surface, and if it is rational then `B` is
quasisymmetric.

The triple-product condition is local. The converse requires that `ι` is irrational, that the
extrema of `B` on each field line are not degenerate, and that there is a curve with a constant
value of `B` that meets each field line. Between two extrema the condition states that the other
contours are obtained from this curve by a shift along the field lines. The shift extends across
the extrema because they are not degenerate. The periods in both angles then show that the contours
are straight.

## ii. Key results

- `Plasma.exists_isQuasisymmetric_of_parallel` : A field strength that is constant on parallel
  lines.
- `Plasma.exists_isQuasisymmetric_of_two_term` : The converse of the two-term condition.
- `Plasma.two_term_iff_inner` : The two-term condition in space and on the surface.
- `Plasma.triple_product_iff_inner` : The triple-product condition in space and on the surface.
- `Plasma.exists_isQuasisymmetric_of_triple_product` : The converse of the triple-product condition.

## iii. Table of contents

- A. The converse of the two-term condition
- B. The conditions in space
- C. The shift of a contour along the field lines
- D. The converse of the triple-product condition

## iv. References

* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
* A. H. Boozer, Transport and isomorphic equilibria. [ref: boozer_1983]
-/

@[expose] public section

namespace Plasma

open Set Filter Topology

/-!

## A. The converse of the two-term condition

-/

/-- A continuous field strength on a surface that is constant on the lines in the direction `(u, v)`
is quasisymmetric, or constant. In both cases there are coprime integers `M` and `N`, and if the
field strength is not constant then `M u = N v`. -/
lemma exists_isQuasisymmetric_of_parallel {B : ℝ → ℝ → ℝ} {u v : ℝ}
    (hB : Continuous (Function.uncurry B)) (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (huv : u ≠ 0 ∨ v ≠ 0)
    (h : ∀ θ ζ s, B (θ + u * s) (ζ + v * s) = B θ ζ) :
    ∃ M N : ℤ, IsCoprime M N ∧ IsQuasisymmetric M N B ∧
      (M * u = N * v ∨ ∀ θ ζ, B θ ζ = B 0 0) := by
  rcases eq_or_ne v 0 with hv | hv
  · have hu : u ≠ 0 := huv.resolve_right fun h => h hv
    refine ⟨0, 1, isCoprime_zero_left.mpr isUnit_one, ?_, .inl (by simp [hv])⟩
    refine (isQuasisymmetric_iff (isCoprime_zero_left.mpr isUnit_one) hθ hζ).mpr fun θ ζ s => ?_
    have h1 := h θ ζ (s / u)
    rw [mul_div_cancel₀ _ hu, hv, zero_mul] at h1
    simpa using h1
  · by_cases hr : Irrational (u / v)
    · have hconst (θ ζ : ℝ) : B θ ζ = B 0 0 := by
        refine eq_const_of_transport_eq_zero hr hB hθ hζ (fun θ ζ => ?_) θ ζ
        have h1 (t : ℝ) : B (θ + u / v * t) (ζ + t) = B θ ζ := by
          have h2 := h θ ζ (t / v)
          rwa [mul_div_cancel₀ _ hv, mul_div_assoc', mul_div_right_comm] at h2
        simp only [h1]
        exact hasDerivAt_const _ _
      refine ⟨1, 0, isCoprime_one_left, ⟨fun _ => B 0 0, fun _ => rfl, hconst⟩, .inr hconst⟩
    · obtain ⟨r, hr⟩ := not_not.mp hr
      have hcop : IsCoprime (r.den : ℤ) r.num := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have h1 := r.reduced.symm
        simpa [Int.gcd, Nat.Coprime] using h1
      have hrat : u * r.den = r.num * v := by
        rw [eq_div_iff hv, Rat.cast_def, div_mul_eq_mul_div, div_eq_iff
          (by exact_mod_cast r.den_ne_zero)] at hr
        exact hr.symm
      refine ⟨r.den, r.num, hcop, ?_, .inl (by push_cast; linarith)⟩
      refine (isQuasisymmetric_iff hcop hθ hζ).mpr fun θ ζ s => ?_
      have h1 := h θ ζ (r.den * s / v)
      rw [show u * (r.den * s / v) = r.num * s by
          field_simp
          linear_combination s * hrat,
        mul_div_cancel₀ _ hv] at h1
      exact_mod_cast h1

/-- The derivative of a differentiable function of two angles along the line with the direction
`(u, v)` is `u ∂B/∂θ + v ∂B/∂ζ`. -/
private lemma hasDerivAt_line_two {B : ℝ → ℝ → ℝ} (hB : Differentiable ℝ (Function.uncurry B))
    (θ ζ u v s : ℝ) : HasDerivAt (fun s => B (θ + u * s) (ζ + v * s))
      (u * deriv (fun θ => B θ (ζ + v * s)) (θ + u * s) + v * deriv (B (θ + u * s)) (ζ + v * s))
      s := by
  have hp1 := hasDerivAt_fst_of_uncurry hB (θ + u * s) (ζ + v * s)
  have hp2 := hasDerivAt_snd_of_uncurry hB (θ + u * s) (ζ + v * s)
  have hl : HasDerivAt (fun s : ℝ => (θ + u * s, ζ + v * s)) (u, v) s := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id s).const_mul u).const_add θ
    · simpa using ((hasDerivAt_id s).const_mul v).const_add ζ
  refine (HasFDerivAt.comp_hasDerivAt (f := fun s => (θ + u * s, ζ + v * s)) s
    (hB _).hasFDerivAt hl).congr_deriv ?_
  rw [hp1.deriv, hp2.deriv, show ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ))
    by simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The converse of the two-term condition.** If the derivatives of the field strength across and
along the field in a surface have a constant ratio `F`, then the field strength is quasisymmetric.
If it is not constant then the integers satisfy `F (M ι - N) = M G + N I`. -/
lemma exists_isQuasisymmetric_of_two_term {B : ℝ → ℝ → ℝ} {ι I G F : ℝ}
    (hB : Differentiable ℝ (Function.uncurry B)) (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (hne : G + ι * I ≠ 0)
    (h : ∀ θ ζ, G * deriv (fun θ => B θ ζ) θ - I * deriv (B θ) ζ =
      F * (ι * deriv (fun θ => B θ ζ) θ + deriv (B θ) ζ)) :
    ∃ M N : ℤ, IsCoprime M N ∧ IsQuasisymmetric M N B ∧
      (F * (M * ι - N) = M * G + N * I ∨ ∀ θ ζ, B θ ζ = B 0 0) := by
  have hline (θ ζ s : ℝ) : B (θ + (G - F * ι) * s) (ζ + -(I + F) * s) = B θ ζ := by
    have h1 (s : ℝ) : HasDerivAt (fun s => B (θ + (G - F * ι) * s) (ζ + -(I + F) * s)) 0 s :=
      (hasDerivAt_line_two hB θ ζ _ _ s).congr_deriv (by
        linear_combination h (θ + (G - F * ι) * s) (ζ + -(I + F) * s))
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s 0
    simpa using h2
  obtain ⟨M, N, h1, h2, h3⟩ := exists_isQuasisymmetric_of_parallel hB.continuous hθ hζ (by
    by_contra hcon
    push Not at hcon
    refine hne ?_
    linear_combination hcon.1 - ι * hcon.2) hline
  exact ⟨M, N, h1, h2, h3.imp_left fun h => by linear_combination -h⟩

/-!

## B. The conditions in space

-/

open InnerProductSpace Matrix Space in
/-- The two-term condition at a point in space is equivalent to a relation between the derivatives
`Bθ` and `Bζ` of the field strength with respect to the Boozer angles. -/
lemma two_term_iff_inner {ι β I G F Bp Bθ Bζ : ℝ} {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)}
    (hJ : inverseJacobian gΦ gθ gζ ≠ 0) :
    ⟪(β • gΦ + I • gθ + G • gζ) ⨯ₑ₃ gΦ, Bp • gΦ + Bθ • gθ + Bζ • gζ⟫_ℝ =
        F * ⟪straightField ι gΦ gθ gζ, Bp • gΦ + Bθ • gθ + Bζ • gζ⟫_ℝ ↔
      G * Bθ - I * Bζ = F * (ι * Bθ + Bζ) := by
  rw [inner_cross_flux_combination, inner_straightField_combination]
  constructor
  · intro h
    refine mul_left_cancel₀ hJ ?_
    linear_combination h
  · intro h
    rw [h]
    ring

open InnerProductSpace Matrix Space in
/-- The triple-product condition at a point in space. The field strength has the derivatives `Bθ`
and `Bζ` and the derivative `D B` along the field line has the derivatives `Dθ` and `Dζ`. The
gradient of `B ⬝ ∇B`, which is `B² D B` up to a flux function, is a combination of `∇Φ`, `∇B` and
`∇(D B)`. -/
lemma triple_product_iff_inner {Bp Bθ Bζ Dp Dθ Dζ a b c : ℝ}
    {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)} (hJ : inverseJacobian gΦ gθ gζ ≠ 0) (hc : c ≠ 0) :
    ⟪gΦ ⨯ₑ₃ (Bp • gΦ + Bθ • gθ + Bζ • gζ), a • gΦ + b • (Bp • gΦ + Bθ • gθ + Bζ • gζ) +
        c • (Dp • gΦ + Dθ • gθ + Dζ • gζ)⟫_ℝ = 0 ↔ Bθ * Dζ = Bζ * Dθ := by
  have h1 : ⟪gΦ ⨯ₑ₃ (Bp • gΦ + Bθ • gθ + Bζ • gζ), a • gΦ +
      b • (Bp • gΦ + Bθ • gθ + Bζ • gζ) + c • (Dp • gΦ + Dθ • gθ + Dζ • gζ)⟫_ℝ =
      c * inverseJacobian gΦ gθ gζ * (Bθ * Dζ - Bζ * Dθ) := by
    simp only [inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  rw [h1, mul_eq_zero, or_iff_right (mul_ne_zero hc hJ), sub_eq_zero]

/-!

## C. The shift of a contour along the field lines

-/

/-- A continuous function of two variables that does not vanish on a compact segment `s = s₁` does
not vanish on a strip around this segment. -/
private lemma eventually_forall_ne_zero {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {K : Set ℝ} (hK : IsCompact K) {s₁ : ℝ} (hne : ∀ a ∈ K, f a s₁ ≠ 0) :
    ∀ᶠ s in 𝓝 s₁, ∀ a ∈ K, f a s ≠ 0 :=
  hK.eventually_forall_of_forall_eventually (x₀ := s₁) (P := fun s a => f a s ≠ 0) fun a ha =>
    (hf.comp continuous_swap : Continuous fun q : ℝ × ℝ => f q.2 q.1).continuousAt.eventually_ne
      (hne a ha)

/-- If `f g' = g f'` on an open interval where `g` does not vanish, then the quotient `f / g` is
constant on the interval. -/
private lemma div_eq_div_of_wronskian_eq_zero {f g f' g' : ℝ → ℝ} {p q x y : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hW : ∀ s, f s * g' s = g s * f' s) (hne : ∀ s ∈ Ioo p q, g s ≠ 0) (hx : x ∈ Ioo p q)
    (hy : y ∈ Ioo p q) : f x / g x = f y / g y := by
  have hquot (s : ℝ) (hs : s ∈ Ioo p q) : HasDerivAt (fun s => f s / g s) 0 s := by
    refine ((hf s).div (hg s) (hne s hs)).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination -hW s
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hquot s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hquot s hs).deriv) hx hy

/-- If `f g' = g f'`, the functions `f`, `g` and `f'` vanish at `s₁`, and `g` has a simple zero
there, then `f` vanishes to the right of `s₁` up to the next zero of `g`. -/
private lemma eq_zero_of_wronskian_eq_zero {f g f' g' : ℝ → ℝ} {s₁ q s : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hW : ∀ s, f s * g' s = g s * f' s) (hne : ∀ s ∈ Ioo s₁ q, g s ≠ 0) (hf₁ : f s₁ = 0)
    (hg₁ : g s₁ = 0) (hf'₁ : f' s₁ = 0) (hg'₁ : g' s₁ ≠ 0) (hs : s ∈ Ioo s₁ q) : f s = 0 := by
  have hlim : Tendsto (fun x => f x / g x) (𝓝[>] s₁) (𝓝 0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp (hf s₁)).mono_left
      (nhdsWithin_mono s₁ (s := Ioi s₁) (t := {s₁}ᶜ) fun x hx => ne_of_gt hx)
    have h2 := (hasDerivAt_iff_tendsto_slope.mp (hg s₁)).mono_left
      (nhdsWithin_mono s₁ (s := Ioi s₁) (t := {s₁}ᶜ) fun x hx => ne_of_gt hx)
    have h3 := h1.div h2 hg'₁
    rw [hf'₁, zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - s₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    rw [Pi.div_apply, slope_def_field, slope_def_field, hf₁, hg₁, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hx']
  have h4 : f s / g s = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with x hx
    exact div_eq_div_of_wronskian_eq_zero hf hg hW hne hs hx
  exact (div_eq_zero_iff.mp h4).resolve_right (hne s hs)

/-- If `g g' = 0` on a closed interval then `g ^ 2` is constant on the interval. -/
private lemma sq_eq_sq_of_mul_deriv_eq_zero {g g' : ℝ → ℝ} {p q a b : ℝ} (hpq : p < q)
    (hg : ∀ a, HasDerivAt g (g' a) a) (h : ∀ a ∈ Icc p q, g a * g' a = 0) (ha : a ∈ Icc p q)
    (hb : b ∈ Icc p q) : g a ^ 2 = g b ^ 2 := by
  have h1 (a : ℝ) (ha : a ∈ Icc p q) : HasDerivAt (fun a => g a ^ 2) 0 a := by
    refine ((hg a).fun_pow 2).congr_deriv ?_
    rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_assoc, h a ha, mul_zero]
  exact (convex_Icc _ _).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun a => g a ^ 2)
    (fun a ha => (h1 a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => by
      have h3 := (h1 a ha).hasFDerivAt.hasFDerivWithinAt (s := Icc p q)
      rw [h3.fderivWithin (uniqueDiffOn_Icc hpq a ha)]
      simp) ha hb

/-- The functions `u` and `v` are the derivatives of a function `w (α, s)` with respect to `α` and
`s`, and `u ∂v/∂s = v ∂v/∂α`. If both vanish on a segment `s = s₁`, and the zeros of `v` in `s` are
simple, then `u` vanishes on a strip to the right of the segment. -/
private lemma eventually_shift_eq_zero_of_extremum {u v vα vs : ℝ → ℝ → ℝ} {p q s₁ : ℝ}
    (hpq : p < q) (hu : ∀ α s, HasDerivAt (u α) (vα α s) s)
    (hv : ∀ α s, HasDerivAt (v α) (vs α s) s)
    (hvα : ∀ α s, HasDerivAt (fun α => v α s) (vα α s) α)
    (hvsc : Continuous (Function.uncurry vs)) (hJ : ∀ α s, u α s * vs α s = v α s * vα α s)
    (hM : ∀ α s, v α s = 0 → vs α s ≠ 0) (hu₁ : ∀ a ∈ Icc p q, u a s₁ = 0)
    (hv₁ : ∀ a ∈ Icc p q, v a s₁ = 0) : ∀ᶠ s in 𝓝[>] s₁, ∀ a ∈ Icc p q, u a s = 0 := by
  have hvα0 : ∀ a ∈ Icc p q, vα a s₁ = 0 := fun a ha => by
    have h1 : HasDerivWithinAt (fun a => v a s₁) 0 (Icc p q) a :=
      (hasDerivWithinAt_const a _ (0 : ℝ)).congr (fun b hb => hv₁ b hb) (hv₁ a ha)
    exact (uniqueDiffOn_Icc hpq a ha).eq_deriv _ (hvα a s₁).hasDerivWithinAt h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_forall_ne_zero hvsc isCompact_Icc fun a ha => hM a s₁ (hv₁ a ha))
  -- by Rolle's theorem `v` has no further zero near the segment
  have hne : ∀ a ∈ Icc p q, ∀ s ∈ Ioo s₁ (s₁ + ρ), v a s ≠ 0 := by
    intro a ha s hs hcon
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero hs.1
      (fun x _ => (hv a x).continuousAt.continuousWithinAt)
      ((hv₁ a ha).trans hcon.symm) fun x _ => hv a x
    refine hball ?_ a ha hc'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hc.1, hc.2, hs.2]
  filter_upwards [Ioo_mem_nhdsGT (by linarith : s₁ < s₁ + ρ)] with s hs a ha
  exact eq_zero_of_wronskian_eq_zero (hu a) (hv a) (hJ a) (hne a ha) (hu₁ a ha) (hv₁ a ha)
    (hvα0 a ha) (hM a s₁ (hv₁ a ha)) hs

/-- If `u ∂v/∂s = v ∂u/∂s`, and on a segment `s = s₁` the function `u` vanishes and `v` does not,
then `u` vanishes on a strip to the right of the segment. -/
private lemma eventually_shift_eq_zero_of_ne_zero {u v vα vs : ℝ → ℝ → ℝ} {K : Set ℝ} {s₁ : ℝ}
    (hK : IsCompact K) (hu : ∀ α s, HasDerivAt (u α) (vα α s) s)
    (hv : ∀ α s, HasDerivAt (v α) (vs α s) s) (hvc : Continuous (Function.uncurry v))
    (hJ : ∀ α s, u α s * vs α s = v α s * vα α s) (hu₁ : ∀ a ∈ K, u a s₁ = 0)
    (hv₁ : ∀ a ∈ K, v a s₁ ≠ 0) : ∀ᶠ s in 𝓝[>] s₁, ∀ a ∈ K, u a s = 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_forall_ne_zero hvc hK hv₁)
  have hne : ∀ a ∈ K, ∀ s ∈ Ioo (s₁ - ρ) (s₁ + ρ), v a s ≠ 0 := fun a ha s hs =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]) a ha
  filter_upwards [Ioo_mem_nhdsGT (by linarith : s₁ < s₁ + ρ)] with s hs a ha
  have hs' : s ∈ Ioo (s₁ - ρ) (s₁ + ρ) := ⟨by linarith [hs.1], hs.2⟩
  have h1 : u a s / v a s = u a s₁ / v a s₁ :=
    div_eq_div_of_wronskian_eq_zero (hu a) (hv a) (hJ a) (hne a ha) hs'
      ⟨by linarith, by linarith⟩
  rw [hu₁ a ha, zero_div] at h1
  exact (div_eq_zero_iff.mp h1).resolve_right (hne a ha s hs')

/-- The functions `u` and `v` are the derivatives of a function `w (α, s)` with respect to `α` and
`s`, and `u ∂v/∂s = v ∂v/∂α`. The zeros of `v` in `s` are simple. If `u` is zero for `s = 0` then it
is zero for all `s ≥ 0`. -/
private lemma shift_eq_zero_of_nonneg {u v vα vs : ℝ → ℝ → ℝ}
    (hu : ∀ α s, HasDerivAt (u α) (vα α s) s) (hv : ∀ α s, HasDerivAt (v α) (vs α s) s)
    (hvα : ∀ α s, HasDerivAt (fun α => v α s) (vα α s) α)
    (huc : Continuous (Function.uncurry u)) (hvc : Continuous (Function.uncurry v))
    (hvsc : Continuous (Function.uncurry vs)) (hJ : ∀ α s, u α s * vs α s = v α s * vα α s)
    (hM : ∀ α s, v α s = 0 → vs α s ≠ 0) (h0 : ∀ α, u α 0 = 0) (α s : ℝ) (hs : 0 ≤ s) :
    u α s = 0 := by
  set K := Icc (α - 1) (α + 1) with hK
  have hα : α - 1 < α + 1 := by linarith
  have hαK : α ∈ K := ⟨by linarith, by linarith⟩
  set T : Set ℝ := {s | ∀ a ∈ K, u a s = 0} with hT
  have hTc : IsClosed T := by
    have : T = ⋂ a ∈ K, {s | u a s = 0} := by ext; simp [hT]
    rw [this]
    exact isClosed_biInter fun a _ => isClosed_eq
      (huc.comp (by fun_prop : Continuous fun s : ℝ => (a, s))) continuous_const
  have hstep : ∀ s₁ ∈ T, T ∈ 𝓝[>] s₁ := by
    intro s₁ hs₁
    -- the square of `v` is constant on the segment
    have hsq : ∀ a ∈ K, v a s₁ ^ 2 = v α s₁ ^ 2 := fun a ha =>
      sq_eq_sq_of_mul_deriv_eq_zero hα (fun a => hvα a s₁)
        (fun a ha => by rw [← hJ, hs₁ a ha, zero_mul]) ha hαK
    rcases eq_or_ne (v α s₁) 0 with hz | hz
    · refine eventually_shift_eq_zero_of_extremum hα hu hv hvα hvsc hJ hM hs₁ fun a ha => ?_
      simpa [hz] using hsq a ha
    · refine eventually_shift_eq_zero_of_ne_zero isCompact_Icc hu hv hvc hJ hs₁ fun a ha h => ?_
      have h1 := hsq a ha
      rw [h] at h1
      exact hz (by simpa using h1.symm)
  have hsub : Icc 0 s ⊆ T :=
    (hTc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (fun a _ => h0 a)
      fun x hx => hstep x hx.1
  exact hsub ⟨hs, le_rfl⟩ α hαK

/-- The functions `u` and `v` are the derivatives of a function `w (α, s)` with respect to `α` and
`s`, and `u ∂v/∂s = v ∂v/∂α`. The zeros of `v` in `s` are simple. If `u` is zero for `s = 0` then it
is zero for all real `s`. -/
private lemma shift_eq_zero {u v vα vs : ℝ → ℝ → ℝ}
    (hu : ∀ α s, HasDerivAt (u α) (vα α s) s) (hv : ∀ α s, HasDerivAt (v α) (vs α s) s)
    (hvα : ∀ α s, HasDerivAt (fun α => v α s) (vα α s) α)
    (huc : Continuous (Function.uncurry u)) (hvc : Continuous (Function.uncurry v))
    (hvsc : Continuous (Function.uncurry vs)) (hJ : ∀ α s, u α s * vs α s = v α s * vα α s)
    (hM : ∀ α s, v α s = 0 → vs α s ≠ 0) (h0 : ∀ α, u α 0 = 0) (α s : ℝ) : u α s = 0 := by
  rcases le_total 0 s with hs | hs
  · exact shift_eq_zero_of_nonneg hu hv hvα huc hvc hvsc hJ hM h0 α s hs
  · have hneg : Continuous fun q : ℝ × ℝ => (q.1, -q.2) := by fun_prop
    have h := shift_eq_zero_of_nonneg (u := fun α s => u α (-s)) (v := fun α s => -v α (-s))
      (vα := fun α s => -vα α (-s)) (vs := fun α s => vs α (-s))
      (fun α s => ((hu α (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun α s => ((hv α (-s)).comp s (hasDerivAt_neg s)).fun_neg.congr_deriv (by ring))
      (fun α s => (hvα α (-s)).fun_neg) (huc.comp hneg) (hvc.comp hneg).neg (hvsc.comp hneg)
      (fun α s => by rw [hJ]; ring) (fun α s h => hM α (-s) (by simpa using h))
      (fun α => by simpa using h0 α) α (-s) (by linarith)
    simpa using h

/-!

## D. The converse of the triple-product condition

-/

/-- The derivative `(∂_ζ + ι ∂_θ) B` along the field line. -/
noncomputable def fieldLineDerivative (ι : ℝ) (B : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  ι * deriv (fun θ => B θ ζ) θ + deriv (B θ) ζ

/-- A continuous function whose periods contain the values of a continuous function that is not
constant is constant. -/
private lemma const_of_periods {β P : ℝ → ℝ} (hP : Continuous P)
    (h : ∀ a x, β (x + P a) = β x) {a b : ℝ} (hab : P a ≠ P b) (x : ℝ) : β x = β 0 := by
  wlog hlt : P a < P b generalizing a b
  · exact this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set ρ := P b - P a with hρ
  have hρ0 : 0 < ρ := sub_pos.mpr hlt
  have hsmall (r : ℝ) (hr : r ∈ Icc 0 ρ) (x : ℝ) : β (x + r) = β x := by
    obtain ⟨c, hc⟩ : ∃ c, P c = P a + r := by
      have h1 := intermediate_value_uIcc (a := a) (b := b) hP.continuousOn
      obtain ⟨c, -, hc⟩ := h1 (show P a + r ∈ uIcc (P a) (P b) by
        rw [uIcc_of_le hlt.le]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      exact ⟨c, hc⟩
    have h2 := h c (x - P a)
    have h3 := h a (x - P a)
    rw [hc, show x - P a + (P a + r) = x + r by ring] at h2
    rw [sub_add_cancel] at h3
    rw [h2, h3]
  have hnat (r : ℝ) (hr : r ∈ Icc 0 ρ) (n : ℕ) (x : ℝ) : β (x + n * r) = β x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hsmall r hr, ih]
  have hpos (y : ℝ) (hy : 0 ≤ y) (x : ℝ) : β (x + y) = β x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y / ρ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have h1 := hnat (y / n) ⟨by positivity, by
      rw [div_le_iff₀ hn0]
      rw [div_lt_iff₀ hρ0] at hn
      linarith⟩ n x
    rwa [mul_div_cancel₀ _ hn0.ne'] at h1
  rcases le_total 0 x with hx | hx
  · simpa using hpos x hx 0
  · have h1 := hpos (-x) (by linarith) x
    rw [add_neg_cancel] at h1
    exact h1.symm

/-- A combination of the partial derivatives of a differentiable function of two angles is the
derivative in the direction `(x, y)`. -/
private lemma combination_deriv_eq_fderiv {f : ℝ → ℝ → ℝ}
    (hf : Differentiable ℝ (Function.uncurry f)) (x y θ ζ : ℝ) :
    x * deriv (fun θ => f θ ζ) θ + y * deriv (f θ) ζ =
      fderiv ℝ (Function.uncurry f) (θ, ζ) (x, y) := by
  rw [(hasDerivAt_fst_of_uncurry hf θ ζ).deriv, (hasDerivAt_snd_of_uncurry hf θ ζ).deriv,
    show ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The derivative along the field line is the derivative in the direction `(ι, 1)`. -/
private lemma uncurry_fieldLineDerivative {f : ℝ → ℝ → ℝ}
    (hf : Differentiable ℝ (Function.uncurry f)) (ι : ℝ) :
    Function.uncurry (fieldLineDerivative ι f) =
      fun p => fderiv ℝ (Function.uncurry f) p (ι, 1) := by
  funext ⟨θ, ζ⟩
  rw [← combination_deriv_eq_fderiv hf, Function.uncurry_apply_pair, fieldLineDerivative, one_mul]

/-- A directional derivative of a function of class `C²` of two variables is of class `C¹`. -/
private lemma contDiff_fderiv_apply {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v : ℝ × ℝ) :
    ContDiff ℝ 1 fun p => fderiv ℝ f p v :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The derivative along the field line of a function of class `C²` is of class `C¹`. -/
private lemma contDiff_fieldLineDerivative {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (ι : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (fieldLineDerivative ι f)) := by
  rw [uncurry_fieldLineDerivative (hf.differentiable two_ne_zero)]
  exact contDiff_fderiv_apply hf _

/-- A combination with continuous coefficients of the partial derivatives of a function of class
`C¹` is continuous along a continuous family of points. -/
private lemma continuous_combination_deriv {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {x y θ ζ : ℝ × ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hθ : Continuous θ)
    (hζ : Continuous ζ) : Continuous fun q =>
      x q * deriv (fun t => f t (ζ q)) (θ q) + y q * deriv (f (θ q)) (ζ q) := by
  simp only [combination_deriv_eq_fderiv (hf.differentiable one_ne_zero)]
  exact ((hf.continuous_fderiv one_ne_zero).comp (hθ.prodMk hζ)).clm_apply (hx.prodMk hy)

/-- The derivative of a function on a surface with respect to the distance `s` from a curve
`ζ = c(α)` along the field line with the label `α`. -/
private lemma hasDerivAt_shift {ι : ℝ} {c : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Differentiable ℝ (Function.uncurry f)) (α s : ℝ) :
    HasDerivAt (fun s => f (α + ι * (c α + s)) (c α + s))
      (fieldLineDerivative ι f (α + ι * (c α + s)) (c α + s)) s := by
  have h1 := hasDerivAt_line_two hf (α + ι * c α) (c α) ι 1 s
  simp only [one_mul] at h1
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [fieldLineDerivative, mul_add, add_assoc]
  · simp only [mul_add, add_assoc]

/-- The derivative of a function on a surface with respect to the label `α` of the field line, at a
fixed distance `s` from a curve `ζ = c(α)`. -/
private lemma hasDerivAt_label {ι : ℝ} {c : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (hc : Differentiable ℝ c)
    (hf : Differentiable ℝ (Function.uncurry f)) (α s : ℝ) :
    HasDerivAt (fun α => f (α + ι * (c α + s)) (c α + s))
      ((1 + ι * deriv c α) * deriv (fun θ => f θ (c α + s)) (α + ι * (c α + s)) +
        deriv c α * deriv (f (α + ι * (c α + s))) (c α + s)) α := by
  have hcd := (hc α).hasDerivAt.add_const s
  have h1 : HasDerivAt (fun α => (α + ι * (c α + s), c α + s)) (1 + ι * deriv c α, deriv c α) α :=
    ((hasDerivAt_id' α).fun_add (hcd.const_mul ι)).prodMk hcd
  rw [combination_deriv_eq_fderiv hf]
  exact HasFDerivAt.comp_hasDerivAt (f := fun α => (α + ι * (c α + s), c α + s)) α
    (hf _).hasFDerivAt h1

/-- The second directional derivatives of a function of class `C²` are symmetric. -/
private lemma fderiv_fderiv_apply_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p x y : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ f p x) p y = fderiv ℝ (fun p => fderiv ℝ f p y) p x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have h2 := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply h1 (differentiableAt_const x),
    fderiv_clm_apply h1 (differentiableAt_const y)]
  simpa using h2 y x

/-- The derivative of `B` in a fixed direction `(x, y)`, differentiated along the field line
through `(a + ι c, c)`, is the derivative of `(∂_ζ + ι ∂_θ) B` in the direction `(x, y)`. -/
private lemma hasDerivAt_combination_deriv {B : ℝ → ℝ → ℝ} (hB : ContDiff ℝ 2 (Function.uncurry B))
    (ι x y a c s : ℝ) :
    HasDerivAt (fun s => x * deriv (fun θ => B θ (c + s)) (a + ι * (c + s)) +
        y * deriv (B (a + ι * (c + s))) (c + s))
      (x * deriv (fun θ => fieldLineDerivative ι B θ (c + s)) (a + ι * (c + s)) +
        y * deriv (fieldLineDerivative ι B (a + ι * (c + s))) (c + s)) s := by
  have hBd := hB.differentiable two_ne_zero
  simp only [combination_deriv_eq_fderiv hBd, combination_deriv_eq_fderiv
    ((contDiff_fieldLineDerivative hB ι).differentiable one_ne_zero)]
  rw [uncurry_fieldLineDerivative hBd, fderiv_fderiv_apply_comm hB]
  have h4 : HasDerivAt (fun s => (a + ι * (c + s), c + s)) (ι, (1 : ℝ)) s := by
    refine HasDerivAt.prodMk ?_ ((hasDerivAt_id' s).const_add _)
    exact ((((hasDerivAt_id' s).const_add c).const_mul ι).const_add a).congr_deriv (mul_one ι)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s => (a + ι * (c + s), c + s)) s
    (((contDiff_fderiv_apply hB (x, y)).differentiable one_ne_zero _).hasFDerivAt) h4

/-- Under the triple-product condition a field strength `B` that is constant on the curve
`ζ = c(α)` depends only on the distance `s` from this curve along the field line. -/
private lemma eq_shift_of_triple_product {B : ℝ → ℝ → ℝ} {ι b₀ : ℝ} {c : ℝ → ℝ}
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (htriple : ∀ θ ζ, deriv (fun θ => B θ ζ) θ * deriv (fieldLineDerivative ι B θ) ζ =
      deriv (B θ) ζ * deriv (fun θ => fieldLineDerivative ι B θ ζ) θ)
    (hextr : ∀ θ ζ, fieldLineDerivative ι B θ ζ = 0 →
      fieldLineDerivative ι (fieldLineDerivative ι B) θ ζ ≠ 0)
    (hc : ContDiff ℝ 1 c) (hcontour : ∀ α, B (α + ι * c α) (c α) = b₀) (α s : ℝ) :
    B (α + ι * (c α + s)) (c α + s) = B (0 + ι * (c 0 + s)) (c 0 + s) := by
  have hcd := hc.differentiable one_ne_zero
  have hc'c : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcc := hc.continuous
  have hBd := hB.differentiable two_ne_zero
  have hD1 := contDiff_fieldLineDerivative hB ι
  have hDd := hD1.differentiable one_ne_zero
  have hdα (α s : ℝ) := hasDerivAt_label (ι := ι) hcd hBd α s
  have hzero (α s : ℝ) : (1 + ι * deriv c α) * deriv (fun θ => B θ (c α + s)) (α + ι * (c α + s)) +
      deriv c α * deriv (B (α + ι * (c α + s))) (c α + s) = 0 := by
    refine shift_eq_zero
      (fun α s => hasDerivAt_combination_deriv hB ι (1 + ι * deriv c α) (deriv c α) α (c α) s)
      (hasDerivAt_shift hDd) (hasDerivAt_label hcd hDd) ?_ ?_ ?_ (fun α s => ?_)
      (fun α s => hextr _ _) (fun α => ?_) α s
    · exact continuous_combination_deriv (hB.of_le (by norm_num)) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)
    · exact hD1.continuous.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ => (q.1 + ι * (c q.1 + q.2), c q.1 + q.2))
    · exact (continuous_combination_deriv hD1 (x := fun _ => ι) (y := fun _ => 1)
        (θ := fun q => q.1 + ι * (c q.1 + q.2)) (ζ := fun q => c q.1 + q.2) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)).congr fun q => by
          simp [fieldLineDerivative, Function.uncurry_def]
    · have h1 := htriple (α + ι * (c α + s)) (c α + s)
      have h2 (θ ζ : ℝ) : fieldLineDerivative ι B θ ζ = ι * deriv (fun θ => B θ ζ) θ +
        deriv (B θ) ζ := rfl
      rw [fieldLineDerivative, h2 (α + ι * (c α + s)) (c α + s)]
      linear_combination h1
    · refine (hdα α 0).unique ?_
      simp only [add_zero, hcontour]
      exact hasDerivAt_const _ _
  have h1 (α : ℝ) := (hdα α s).congr_deriv (hzero α s)
  exact is_const_of_deriv_eq_zero (fun α => (h1 α).differentiableAt) (fun α => (h1 α).deriv) α 0

/-- If a function `β` that is not constant has the periods `k + c(α) - c(α + a)` for all `α`, then
`c(α + a) - c(α)` does not depend on `α`. -/
private lemma add_const_of_periods {β c : ℝ → ℝ} {a k : ℝ} (hβ : ¬ ∀ x, β x = β 0)
    (hc : Continuous c) (h : ∀ α x, β (x + (k + c α - c (α + a))) = β x) (α : ℝ) :
    c (α + a) = c α + (c (0 + a) - c 0) := by
  have h1 : k + c α - c (α + a) = k + c 0 - c (0 + a) := by
    by_contra hne
    exact hβ fun x => const_of_periods (P := fun α => k + c α - c (α + a)) (by fun_prop) h hne x
  linarith

/-- A function of class `C¹` that changes by constants under the translations by `2 π` and by
`-2 π ι`, with `ι` irrational, is affine. -/
private lemma eq_affine_of_add_const {c : ℝ → ℝ} {ι k₁ k₂ : ℝ} (hι : Irrational ι)
    (hc : ContDiff ℝ 1 c) (h₁ : ∀ α, c (α + 2 * Real.pi) = c α + k₁)
    (h₂ : ∀ α, c (α + -(ι * (2 * Real.pi))) = c α + k₂) (x : ℝ) :
    c x = c 0 + deriv c 0 * x := by
  have hper (a k : ℝ) (h : ∀ α, c (α + a) = c α + k) (α : ℝ) :
      deriv c (α + a) = deriv c α := by
    rw [← deriv_comp_add_const, funext h, deriv_add_const]
  have hconst (x : ℝ) : deriv c x = deriv c 0 := by
    have h1 := eq_const_of_transport_eq_zero hι (h := fun θ ζ => deriv c (θ - ι * ζ))
      ((hc.continuous_deriv le_rfl).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - ι * p.2))
      (fun θ ζ => by rw [add_sub_right_comm, hper _ _ h₁])
      (fun θ ζ => by rw [← hper _ _ h₂ (θ - ι * ζ)]; congr 1; ring)
      (fun θ ζ => by
        simp only [show ∀ t : ℝ, θ + ι * t - ι * (ζ + t) = θ - ι * ζ from fun t => by ring]
        exact hasDerivAt_const _ _) x 0
    simpa using h1
  have h1 (x : ℝ) : HasDerivAt (fun x => c x - deriv c 0 * x) 0 x := by
    refine ((hc.differentiable one_ne_zero x).hasDerivAt.fun_sub
      ((hasDerivAt_id' x).const_mul _)).congr_deriv ?_
    rw [hconst, mul_one, sub_self]
  have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
    (fun x => (h1 x).deriv) x 0
  simp only [mul_zero, sub_zero] at h2
  linarith

/-- If a field strength with the periods `2 π` is a function `β`, not constant, of the distance
from the curve `ζ = c(α)` along the field line, and the rotational transform `ι` is irrational, then
the curve is a straight line. -/
private lemma eq_affine_of_eq_shift {B : ℝ → ℝ → ℝ} {β c : ℝ → ℝ} {ι : ℝ} (hι : Irrational ι)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (hc : ContDiff ℝ 1 c) (hβ : ¬ ∀ x, β x = β 0) (hB : ∀ θ ζ, B θ ζ = β (ζ - c (θ - ι * ζ)))
    (x : ℝ) : c x = c 0 + deriv c 0 * x := by
  have hp1 (α x : ℝ) : β (x + (0 + c α - c (α + 2 * Real.pi))) = β x := by
    have h1 := hθ (α + ι * (x + c α)) (x + c α)
    rw [hB, hB] at h1
    rw [show α + ι * (x + c α) + 2 * Real.pi - ι * (x + c α) = α + 2 * Real.pi by ring,
      show α + ι * (x + c α) - ι * (x + c α) = α by ring, add_sub_cancel_right] at h1
    rw [← h1]
    congr 1
    ring
  have hp2 (α x : ℝ) : β (x + (2 * Real.pi + c α - c (α + -(ι * (2 * Real.pi))))) = β x := by
    have h1 := hζ (α + ι * (x + c α)) (x + c α)
    rw [hB, hB] at h1
    rw [show α + ι * (x + c α) - ι * (x + c α + 2 * Real.pi) = α + -(ι * (2 * Real.pi)) by ring,
      show α + ι * (x + c α) - ι * (x + c α) = α by ring, add_sub_cancel_right] at h1
    rw [← h1]
    congr 1
    ring
  exact eq_affine_of_add_const hι hc (add_const_of_periods hβ hc.continuous hp1)
    (add_const_of_periods hβ hc.continuous hp2) x

/-- **The converse of the triple-product condition.** On a surface with an irrational rotational
transform `ι` the field strength `B` satisfies the triple-product condition, its extrema on each
field line are not degenerate, and `B` has the value `b₀` on a curve that meets the field line with
the label `α` at `ζ = c(α)`. Then `B` is quasisymmetric. -/
lemma exists_isQuasisymmetric_of_triple_product {B : ℝ → ℝ → ℝ} {ι b₀ : ℝ} {c : ℝ → ℝ}
    (hB : ContDiff ℝ 2 (Function.uncurry B)) (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (hι : Irrational ι)
    (htriple : ∀ θ ζ, deriv (fun θ => B θ ζ) θ * deriv (fieldLineDerivative ι B θ) ζ =
      deriv (B θ) ζ * deriv (fun θ => fieldLineDerivative ι B θ ζ) θ)
    (hextr : ∀ θ ζ, fieldLineDerivative ι B θ ζ = 0 →
      fieldLineDerivative ι (fieldLineDerivative ι B) θ ζ ≠ 0)
    (hc : ContDiff ℝ 1 c) (hcontour : ∀ α, B (α + ι * c α) (c α) = b₀) :
    ∃ M N : ℤ, IsCoprime M N ∧ IsQuasisymmetric M N B := by
  have hBd := hB.differentiable two_ne_zero
  have hDd := (contDiff_fieldLineDerivative hB ι).differentiable one_ne_zero
  -- the field strength as a function of the distance from the curve
  set β : ℝ → ℝ := fun s => B (0 + ι * (c 0 + s)) (c 0 + s) with hβ
  have hBβ (θ ζ : ℝ) : B θ ζ = β (ζ - c (θ - ι * ζ)) := by
    simp only [hβ]
    rw [← eq_shift_of_triple_product hB htriple hextr hc hcontour (θ - ι * ζ)]
    congr 1 <;> ring
  have hβne : ¬ ∀ x, β x = β 0 := by
    intro h
    have h1 (s : ℝ) : fieldLineDerivative ι B (0 + ι * (c 0 + s)) (c 0 + s) = 0 := by
      refine (hasDerivAt_shift hBd 0 s).unique ?_
      rw [show (fun s => B (0 + ι * (c 0 + s)) (c 0 + s)) = fun _ => β 0 from funext h]
      exact hasDerivAt_const _ _
    refine hextr _ _ (h1 0) ?_
    refine (hasDerivAt_shift hDd 0 0).unique ?_
    rw [funext h1]
    exact hasDerivAt_const _ _
  -- the curve is a straight line because of the periods in the two angles
  have hlin := eq_affine_of_eq_shift hι hθ hζ hc hβne hBβ
  set κ := deriv c 0 with hκ
  obtain ⟨M, N, h1, h2, -⟩ := exists_isQuasisymmetric_of_parallel (u := 1 + κ * ι) (v := κ)
    hB.continuous hθ hζ (by
      rcases eq_or_ne κ 0 with h | h
      · left; rw [h]; simp
      · exact .inr h) fun θ ζ s => by
        rw [hBβ, hBβ θ ζ, hlin, hlin (θ - ι * ζ)]
        congr 1
        ring
  exact ⟨M, N, h1, h2⟩

end Plasma
