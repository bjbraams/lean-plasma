/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import Plasma.MagneticSurface.Quasisymmetry
public import Plasma.MagneticSurface.QuasisymmetryConditions
import ForMathlib.MixedPartials
import ForMathlib.TorusTransport
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!

# Sufficient conditions for quasisymmetry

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
- `Plasma.exists_isQuasisymmetric_of_triple_product` : The converse of the triple-product
  condition.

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
theorem exists_isQuasisymmetric_of_parallel {B : ℝ → ℝ → ℝ} {u v : ℝ}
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

/-- The partial derivatives of a differentiable function of two angles. -/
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
theorem exists_isQuasisymmetric_of_two_term {B : ℝ → ℝ → ℝ} {ι I G F : ℝ}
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
theorem two_term_iff_inner {ι β I G F Bp Bθ Bζ : ℝ} {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)}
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
theorem triple_product_iff_inner {Bp Bθ Bζ Dp Dθ Dζ a b c : ℝ}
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
  have hKc : IsCompact K := isCompact_Icc
  -- an open condition on a segment holds in a strip
  have htube (s₁ : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
      (hne : ∀ a ∈ K, f a s₁ ≠ 0) : ∀ᶠ s in 𝓝 s₁, ∀ a ∈ K, f a s ≠ 0 := by
    have h1 := hKc.eventually_forall_of_forall_eventually (x₀ := s₁)
      (P := fun s a => f a s ≠ 0) fun a ha => by
        have h2 : Continuous fun q : ℝ × ℝ => f q.2 q.1 := hf.comp continuous_swap
        exact h2.continuousAt.eventually_ne (hne a ha)
    exact h1
  set T : Set ℝ := {s | ∀ a ∈ K, u a s = 0} with hT
  have hTc : IsClosed T := by
    have : T = ⋂ a ∈ K, {s | u a s = 0} := by ext; simp [hT]
    rw [this]
    exact isClosed_biInter fun a _ => isClosed_eq
      (huc.comp (by fun_prop : Continuous fun s : ℝ => (a, s))) continuous_const
  -- the quotient of `u` and `v` does not depend on `s` where `v` is not zero
  have hquot (a s : ℝ) (hne : v a s ≠ 0) : HasDerivAt (fun s => u a s / v a s) 0 s := by
    refine ((hu a s).div (hv a s) hne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination -hJ a s
  have hstep : ∀ s₁ ∈ T, T ∈ 𝓝[>] s₁ := by
    intro s₁ hs₁
    -- the square of `v` is constant on the segment
    have hsq : ∀ a ∈ K, ∀ b ∈ K, v a s₁ ^ 2 = v b s₁ ^ 2 := by
      have h1 (a : ℝ) (ha : a ∈ K) : HasDerivAt (fun a => v a s₁ ^ 2) 0 a := by
        refine ((hvα a s₁).fun_pow 2).congr_deriv ?_
        have h2 := hJ a s₁
        rw [hs₁ a ha, zero_mul] at h2
        rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_assoc, ← h2, mul_zero]
      intro a ha b hb
      exact (convex_Icc _ _).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun a => v a s₁ ^ 2)
        (fun a ha => (h1 a ha).differentiableAt.differentiableWithinAt)
        (fun a ha => by
          have h3 := (h1 a ha).hasFDerivAt.hasFDerivWithinAt (s := K)
          rw [h3.fderivWithin (uniqueDiffOn_Icc hα a ha)]
          simp) ha hb
    have hαK : α ∈ K := ⟨by linarith, by linarith⟩
    rcases eq_or_ne (v α s₁) 0 with hz | hz
    · -- an extremum on each field line
      have hz' : ∀ a ∈ K, v a s₁ = 0 := fun a ha => by
        have h1 := hsq a ha α hαK
        rw [hz] at h1
        simpa using h1
      have hvα0 : ∀ a ∈ K, vα a s₁ = 0 := fun a ha => by
        have h1 : HasDerivWithinAt (fun a => v a s₁) 0 K a :=
          (hasDerivWithinAt_const a K (0 : ℝ)).congr (fun b hb => hz' b hb) (hz' a ha)
        exact (uniqueDiffOn_Icc hα a ha).eq_deriv _ (hvα a s₁).hasDerivWithinAt h1
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
        (htube s₁ vs hvsc fun a ha => hM a s₁ (hz' a ha))
      have hne : ∀ a ∈ K, ∀ s ∈ Ioo s₁ (s₁ + ρ), v a s ≠ 0 := by
        intro a ha s hs hcon
        obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero hs.1
          (fun x _ => (hv a x).continuousAt.continuousWithinAt)
          ((hz' a ha).trans hcon.symm) fun x _ => hv a x
        refine hball ?_ a ha hc'
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hc.1, hc.2, hs.2]
      filter_upwards [Ioo_mem_nhdsGT (by linarith : s₁ < s₁ + ρ)] with s hs a ha
      have hconst : ∀ x ∈ Ioo s₁ (s₁ + ρ), u a x / v a x = u a s / v a s := fun x hx =>
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun y hy => (hquot a y (hne a ha y hy)).differentiableAt.differentiableWithinAt)
          (fun y hy => (hquot a y (hne a ha y hy)).deriv) hx hs
      have hlim : Tendsto (fun x => u a x / v a x) (𝓝[>] s₁) (𝓝 0) := by
        have h1 := (hasDerivAt_iff_tendsto_slope.mp (hu a s₁)).mono_left
          (nhdsWithin_mono s₁ (s := Ioi s₁) (t := {s₁}ᶜ) fun x hx => ne_of_gt hx)
        have h2 := (hasDerivAt_iff_tendsto_slope.mp (hv a s₁)).mono_left
          (nhdsWithin_mono s₁ (s := Ioi s₁) (t := {s₁}ᶜ) fun x hx => ne_of_gt hx)
        have h3 := h1.div h2 (hM a s₁ (hz' a ha))
        rw [hvα0 a ha, zero_div] at h3
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x - s₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
        rw [Pi.div_apply, slope_def_field, slope_def_field, hs₁ a ha, hz' a ha, sub_zero, sub_zero,
          div_div_div_cancel_right₀ hx']
      have h4 : u a s / v a s = 0 := by
        refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
        filter_upwards [Ioo_mem_nhdsGT (by linarith : s₁ < s₁ + ρ)] with x hx
        exact (hconst x hx).symm
      exact (div_eq_zero_iff.mp h4).resolve_right (hne a ha s hs)
    · have hz' : ∀ a ∈ K, v a s₁ ≠ 0 := fun a ha h => by
        have h1 := hsq a ha α hαK
        rw [h] at h1
        exact hz (by simpa using h1.symm)
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (htube s₁ v hvc hz')
      have hne : ∀ a ∈ K, ∀ s ∈ Ioo (s₁ - ρ) (s₁ + ρ), v a s ≠ 0 := fun a ha s hs =>
        hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]) a ha
      filter_upwards [Ioo_mem_nhdsGT (by linarith : s₁ < s₁ + ρ)] with s hs a ha
      have hs' : s ∈ Ioo (s₁ - ρ) (s₁ + ρ) := ⟨by linarith [hs.1], hs.2⟩
      have h1 : u a s / v a s = u a s₁ / v a s₁ :=
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun y hy => (hquot a y (hne a ha y hy)).differentiableAt.differentiableWithinAt)
          (fun y hy => (hquot a y (hne a ha y hy)).deriv) hs'
          ⟨by linarith, by linarith⟩
      rw [hs₁ a ha, zero_div] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right (hne a ha s hs')
  have hsub : Icc 0 s ⊆ T :=
    (hTc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (fun a _ => h0 a)
      fun x hx => hstep x hx.1
  exact hsub ⟨hs, le_rfl⟩ α ⟨by linarith, by linarith⟩

/-- The statement for both signs of `s`. -/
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
  -- the periods contain an interval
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

/-- **The converse of the triple-product condition.** On a surface with an irrational rotational
transform `ι` the field strength `B` satisfies the triple-product condition, its extrema on each
field line are not degenerate, and `B` has the value `b₀` on a curve that meets the field line with
the label `α` at `ζ = c(α)`. Then `B` is quasisymmetric. -/
theorem exists_isQuasisymmetric_of_triple_product {B : ℝ → ℝ → ℝ} {ι b₀ : ℝ} {c : ℝ → ℝ}
    (hB : ContDiff ℝ 2 (Function.uncurry B)) (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (hι : Irrational ι)
    (htriple : ∀ θ ζ, deriv (fun θ => B θ ζ) θ * deriv (fieldLineDerivative ι B θ) ζ =
      deriv (B θ) ζ * deriv (fun θ => fieldLineDerivative ι B θ ζ) θ)
    (hextr : ∀ θ ζ, fieldLineDerivative ι B θ ζ = 0 →
      fieldLineDerivative ι (fieldLineDerivative ι B) θ ζ ≠ 0)
    (hc : ContDiff ℝ 1 c) (hcontour : ∀ α, B (α + ι * c α) (c α) = b₀) :
    ∃ M N : ℤ, IsCoprime M N ∧ IsQuasisymmetric M N B := by
  set D := fieldLineDerivative ι B with hD
  have hpart {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f)) (θ ζ : ℝ) :
      deriv (fun θ => f θ ζ) θ = fderiv ℝ (Function.uncurry f) (θ, ζ) (1, 0) ∧
        deriv (f θ) ζ = fderiv ℝ (Function.uncurry f) (θ, ζ) (0, 1) :=
    ⟨(hasDerivAt_fst_of_uncurry hf θ ζ).deriv, (hasDerivAt_snd_of_uncurry hf θ ζ).deriv⟩
  have hBd : Differentiable ℝ (Function.uncurry B) := hB.differentiable two_ne_zero
  have hBf (v : ℝ × ℝ) : ContDiff ℝ 1 fun p => fderiv ℝ (Function.uncurry B) p v :=
    (hB.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDe : Function.uncurry D = fun p => fderiv ℝ (Function.uncurry B) p (ι, 1) := by
    funext ⟨θ, ζ⟩
    change ι * deriv (fun θ => B θ ζ) θ + deriv (B θ) ζ = _
    rw [(hpart hBd θ ζ).1, (hpart hBd θ ζ).2,
      show ((ι, 1) : ℝ × ℝ) = ι • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, smul_eq_mul]
  have hD1 : ContDiff ℝ 1 (Function.uncurry D) := by rw [hDe]; exact hBf _
  have hDd : Differentiable ℝ (Function.uncurry D) := hD1.differentiable one_ne_zero
  -- continuity of the partial derivatives
  have hcθ {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
      Continuous fun p : ℝ × ℝ => deriv (fun θ => f θ p.2) p.1 := by
    simp only [(hpart (hf.differentiable one_ne_zero) _ _).1]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcζ {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
      Continuous fun p : ℝ × ℝ => deriv (f p.1) p.2 := by
    simp only [(hpart (hf.differentiable one_ne_zero) _ _).2]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hB1 : ContDiff ℝ 1 (Function.uncurry B) := hB.of_le (by norm_num)
  -- coordinates with the label of the field line and the distance from the curve
  set Θ : ℝ → ℝ → ℝ := fun α s => α + ι * (c α + s) with hΘ
  set Z : ℝ → ℝ → ℝ := fun α s => c α + s with hZ
  have hcc := hc.continuous
  have hc'c : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcd (α : ℝ) : HasDerivAt c (deriv c α) α :=
    (hc.differentiable one_ne_zero α).hasDerivAt
  have hΨ : Continuous fun q : ℝ × ℝ => (Θ q.1 q.2, Z q.1 q.2) := by
    simp only [hΘ, hZ]
    fun_prop
  -- the derivatives in the new coordinates
  have hds {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f)) (α s : ℝ) :
      HasDerivAt (fun s => f (Θ α s) (Z α s)) (fieldLineDerivative ι f (Θ α s) (Z α s)) s := by
    have h1 := hasDerivAt_line_two hf (α + ι * c α) (c α) ι 1 s
    simp only [one_mul] at h1
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp only [fieldLineDerivative, hΘ, hZ, mul_add, add_assoc]
    · simp only [hΘ, hZ, mul_add, add_assoc]
  have hdα {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f)) (α s : ℝ) :
      HasDerivAt (fun α => f (Θ α s) (Z α s))
        ((1 + ι * deriv c α) * deriv (fun θ => f θ (Z α s)) (Θ α s) +
          deriv c α * deriv (f (Θ α s)) (Z α s)) α := by
    have h1 : HasDerivAt (fun α => (Θ α s, Z α s)) (1 + ι * deriv c α, deriv c α) α :=
      ((hasDerivAt_id' α).fun_add (((hcd α).add_const s).const_mul ι)).prodMk
        ((hcd α).add_const s)
    refine (HasFDerivAt.comp_hasDerivAt (f := fun α => (Θ α s, Z α s)) α
      (hf _).hasFDerivAt h1).congr_deriv ?_
    rw [(hpart hf _ _).1, (hpart hf _ _).2, show ((1 + ι * deriv c α, deriv c α) : ℝ × ℝ) =
      (1 + ι * deriv c α) • ((1 : ℝ), (0 : ℝ)) + deriv c α • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set u : ℝ → ℝ → ℝ := fun α s => (1 + ι * deriv c α) * deriv (fun θ => B θ (Z α s)) (Θ α s) +
    deriv c α * deriv (B (Θ α s)) (Z α s) with hu
  set vα : ℝ → ℝ → ℝ := fun α s => (1 + ι * deriv c α) * deriv (fun θ => D θ (Z α s)) (Θ α s) +
    deriv c α * deriv (D (Θ α s)) (Z α s) with hvα
  -- the mixed derivatives are equal
  have hsymm (p x y : ℝ × ℝ) : fderiv ℝ (fun p => fderiv ℝ (Function.uncurry B) p x) p y =
      fderiv ℝ (fun p => fderiv ℝ (Function.uncurry B) p y) p x := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry B)) p :=
      (hB.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have h2 := (hB.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    rw [fderiv_clm_apply h1 (differentiableAt_const x),
      fderiv_clm_apply h1 (differentiableAt_const y)]
    simpa using h2 y x
  have hus (α s : ℝ) : HasDerivAt (u α) (vα α s) s := by
    set e : ℝ × ℝ := (1 + ι * deriv c α, deriv c α) with he
    have h1 (f : ℝ → ℝ → ℝ) (hf : Differentiable ℝ (Function.uncurry f)) (s : ℝ) :
        (1 + ι * deriv c α) * deriv (fun θ => f θ (Z α s)) (Θ α s) +
          deriv c α * deriv (f (Θ α s)) (Z α s) =
            fderiv ℝ (Function.uncurry f) (Θ α s, Z α s) e := by
      rw [(hpart hf _ _).1, (hpart hf _ _).2, he,
        show ((1 + ι * deriv c α, deriv c α) : ℝ × ℝ) = (1 + ι * deriv c α) • ((1 : ℝ), (0 : ℝ)) +
          deriv c α • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
    have h2 : u α = fun s => fderiv ℝ (Function.uncurry B) (Θ α s, Z α s) e :=
      funext fun s => h1 B hBd s
    have h3 : vα α s = fderiv ℝ (fun p => fderiv ℝ (Function.uncurry B) p e) (Θ α s, Z α s)
        (ι, 1) := by
      rw [hsymm, ← hDe]
      exact h1 D hDd s
    rw [h2, h3]
    have h4 : HasDerivAt (fun s => (Θ α s, Z α s)) (ι, (1 : ℝ)) s := by
      refine HasDerivAt.prodMk ?_ ((hasDerivAt_id' s).const_add _)
      exact ((((hasDerivAt_id' s).const_add (c α)).const_mul ι).const_add α).congr_deriv
        (mul_one ι)
    exact HasFDerivAt.comp_hasDerivAt (f := fun s => (Θ α s, Z α s)) s
      (((hBf e).differentiable one_ne_zero _).hasFDerivAt) h4
  have hzero : ∀ α s, u α s = 0 := by
    refine shift_eq_zero (u := u) (v := fun α s => D (Θ α s) (Z α s)) (vα := vα)
      (vs := fun α s => fieldLineDerivative ι D (Θ α s) (Z α s)) hus (hds hDd) (hdα hDd)
      ?_ (hD1.continuous.comp hΨ) ?_ (fun α s => ?_) (fun α s => hextr _ _) fun α => ?_
    · have h1 := (hcθ hB1).comp hΨ
      have h2 := (hcζ hB1).comp hΨ
      have h3 : Continuous fun q : ℝ × ℝ => deriv c q.1 := hc'c.comp continuous_fst
      exact ((continuous_const.add (continuous_const.mul h3)).mul h1).add (h3.mul h2)
    · exact (continuous_const.mul ((hcθ hD1).comp hΨ)).add ((hcζ hD1).comp hΨ)
    · have h1 := htriple (Θ α s) (Z α s)
      have h2 : D (Θ α s) (Z α s) = ι * deriv (fun θ => B θ (Z α s)) (Θ α s) +
        deriv (B (Θ α s)) (Z α s) := rfl
      rw [h2]
      simp only [hu, hvα, fieldLineDerivative]
      linear_combination h1
    · have h1 : HasDerivAt (fun α => B (Θ α 0) (Z α 0)) 0 α := by
        have h2 : (fun α => B (Θ α 0) (Z α 0)) = fun _ => b₀ := by
          funext α
          simp only [hΘ, hZ, add_zero]
          exact hcontour α
        rw [h2]
        exact hasDerivAt_const _ _
      exact (hdα hBd α 0).unique h1
  -- the field strength as a function of the distance from the curve
  set β : ℝ → ℝ := fun s => B (Θ 0 s) (Z 0 s) with hβ
  have hBβ (θ ζ : ℝ) : B θ ζ = β (ζ - c (θ - ι * ζ)) := by
    have h1 (α s : ℝ) : HasDerivAt (fun α => B (Θ α s) (Z α s)) 0 α :=
      (hdα hBd α s).congr_deriv (hzero α s)
    have h2 (α s : ℝ) : B (Θ α s) (Z α s) = β s :=
      is_const_of_deriv_eq_zero (fun α => (h1 α s).differentiableAt) (fun α => (h1 α s).deriv) α 0
    rw [← h2 (θ - ι * ζ)]
    simp only [hΘ, hZ]
    congr 1 <;> ring
  have hβne : ¬ ∀ x, β x = β 0 := by
    intro h
    have h1 (s : ℝ) : D (Θ 0 s) (Z 0 s) = 0 := by
      refine (hds hBd 0 s).unique ?_
      rw [show (fun s => B (Θ 0 s) (Z 0 s)) = fun _ => β 0 from funext h]
      exact hasDerivAt_const _ _
    refine hextr _ _ (h1 0) ?_
    refine (hds hDd 0 0).unique ?_
    rw [funext h1]
    exact hasDerivAt_const _ _
  -- the curve is a straight line because of the periods in the two angles
  have hp1 (α x : ℝ) : β (x + (c α - c (α + 2 * Real.pi))) = β x := by
    have h1 := hθ (α + ι * (x + c α)) (x + c α)
    rw [hBβ, hBβ] at h1
    rw [show α + ι * (x + c α) + 2 * Real.pi - ι * (x + c α) = α + 2 * Real.pi by ring,
      show α + ι * (x + c α) - ι * (x + c α) = α by ring, add_sub_cancel_right] at h1
    rw [← h1]
    congr 1
    ring
  have hp2 (α x : ℝ) : β (x + (2 * Real.pi + c α - c (α - ι * (2 * Real.pi)))) = β x := by
    have h1 := hζ (α + ι * (x + c α)) (x + c α)
    rw [hBβ, hBβ] at h1
    rw [show α + ι * (x + c α) - ι * (x + c α + 2 * Real.pi) = α - ι * (2 * Real.pi) by ring,
      show α + ι * (x + c α) - ι * (x + c α) = α by ring, add_sub_cancel_right] at h1
    rw [← h1]
    congr 1
    ring
  have hP1 (α : ℝ) : c α - c (α + 2 * Real.pi) = c 0 - c (0 + 2 * Real.pi) := by
    by_contra hne
    exact hβne fun x => const_of_periods (P := fun α => c α - c (α + 2 * Real.pi))
      (by fun_prop) hp1 hne x
  have hP2 (α : ℝ) : 2 * Real.pi + c α - c (α - ι * (2 * Real.pi)) =
      2 * Real.pi + c 0 - c (0 - ι * (2 * Real.pi)) := by
    by_contra hne
    exact hβne fun x => const_of_periods
      (P := fun α => 2 * Real.pi + c α - c (α - ι * (2 * Real.pi))) (by fun_prop) hp2 hne x
  have hper (a : ℝ) (k : ℝ) (h : ∀ α, c (α + a) = c α + k) (α : ℝ) :
      deriv c (α + a) = deriv c α := by
    rw [← deriv_comp_add_const, funext h, deriv_add_const]
  have hd1 := hper (2 * Real.pi) (-(c 0 - c (0 + 2 * Real.pi))) fun α => by linarith [hP1 α]
  have hd2 := hper (-(ι * (2 * Real.pi))) (-(c 0 - c (0 - ι * (2 * Real.pi)))) fun α => by
    rw [← sub_eq_add_neg]
    linarith [hP2 α]
  have hconst (x : ℝ) : deriv c x = deriv c 0 := by
    have h1 := eq_const_of_transport_eq_zero hι (h := fun θ ζ => deriv c (θ - ι * ζ))
      (hc'c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - ι * p.2))
      (fun θ ζ => by rw [add_sub_right_comm, hd1])
      (fun θ ζ => by rw [← hd2 (θ - ι * ζ)]; congr 1; ring)
      (fun θ ζ => by
        simp only [show ∀ t : ℝ, θ + ι * t - ι * (ζ + t) = θ - ι * ζ from fun t => by ring]
        exact hasDerivAt_const _ _) x 0
    simpa using h1
  set κ := deriv c 0 with hκ
  have hlin (x : ℝ) : c x = c 0 + κ * x := by
    have h1 (x : ℝ) : HasDerivAt (fun x => c x - κ * x) 0 x := by
      refine ((hcd x).fun_sub ((hasDerivAt_id' x).const_mul κ)).congr_deriv ?_
      rw [hconst, mul_one, sub_self]
    have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).deriv) x 0
    simp only [mul_zero, sub_zero] at h2
    linarith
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
