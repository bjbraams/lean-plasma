/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.VectorCalculus.CrossProduct
import Plasma.VectorCalculus.BoxEvolution
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.ODE.Straightening
/-!

# Local Clebsch coordinates of a magnetic field

## i. Overview

Near a point where a magnetic field `B` does not vanish it has the form `B = ∇α ⨯ ∇β`. The functions
`α` and `β` are constant along field lines, so that they label the field lines near this point.

The field lines become parallel straight lines in suitable local coordinates. Two coordinates `a`
and `b` across these lines satisfy `B ⬝ ∇a = B ⬝ ∇b = 0`, and therefore `B = λ ∇a ⨯ ∇b` with a
function `λ`. As the divergence of `B` vanishes, `λ` is constant along field lines. It is a function
of `a` and `b`, and its primitive with respect to `a` gives `α`, while `β = b`.

The result is local. It gives no statement on surfaces or on the global structure of field lines.

## ii. Key results

- `Plasma.exists_clebsch_chart` : The functions `α` and `β` near a regular point.
- `Plasma.inner_grad_clebsch` : These functions are constant along field lines.

## iii. Table of contents

- A. Algebraic identities
- B. Coordinates across the field lines
- C. The Clebsch representation

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_et_al_1991]
-/

@[expose] public section

namespace Plasma

open Filter InnerProductSpace Matrix Space Topology
open scoped ContDiff

/-!

## A. Algebraic identities

-/

/-- In a Clebsch representation `B = ∇α ⨯ ∇β` the functions `α` and `β` are constant along field
lines. -/
lemma inner_grad_clebsch {B : Space → EuclideanSpace ℝ (Fin 3)} {α β : Space → ℝ} {x : Space}
    (h : B x = ∇ α x ⨯ₑ₃ ∇ β x) : ⟪B x, ∇ α x⟫_ℝ = 0 ∧ ⟪B x, ∇ β x⟫_ℝ = 0 := by
  rw [h]
  exact ⟨inner_cross_left_self _ _, inner_cross_right_self _ _⟩

/-- Every vector that is not zero is the cross product of two orthogonal vectors, and it is
orthogonal to both. -/
private lemma exists_frame {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) :
    ∃ u v : EuclideanSpace ℝ (Fin 3), ⟪u, u⟫_ℝ = 1 ∧ ⟪v, v⟫_ℝ ≠ 0 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 ∧
      ⟪v, b⟫_ℝ = 0 ∧ u ⨯ₑ₃ v = b := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ {b})ᗮ = 2 := by
    have h1 := (Submodule.span ℝ {b}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hb, finrank_euclideanSpace_fin] at h1
    omega
  have hnt : Nontrivial (Submodule.span ℝ {b})ᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨y, hy⟩, hy0⟩ := exists_ne (0 : (Submodule.span ℝ {b})ᗮ)
  have hy0' : y ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hyb : ⟪y, b⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0'
  set u := ‖y‖⁻¹ • y with hu
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hub : ⟪u, b⟫_ℝ = 0 := by rw [hu, real_inner_smul_left, hyb, mul_zero]
  have huvb : u ⨯ₑ₃ (b ⨯ₑ₃ u) = b := by
    rw [cross_anticomm, cross_cross_eq, huu, real_inner_comm, hub, one_smul, zero_smul, zero_sub,
      neg_neg]
  refine ⟨u, b ⨯ₑ₃ u, huu, ?_, ?_, hub, inner_cross_left_self _ _, huvb⟩
  · intro h
    rw [inner_self_eq_zero] at h
    rw [h] at huvb
    refine hb (huvb.symm.trans ?_)
    ext i
    fin_cases i <;> simp [crossProduct]
  · rw [real_inner_comm]
    exact inner_cross_right_self _ _

/-- A vector that is orthogonal to two vectors is a multiple of their cross product. -/
private lemma eq_smul_cross {b v w : EuclideanSpace ℝ (Fin 3)} (hv : ⟪b, v⟫_ℝ = 0)
    (hw : ⟪b, w⟫_ℝ = 0) (hne : v ⨯ₑ₃ w ≠ 0) :
    b = (⟪b, v ⨯ₑ₃ w⟫_ℝ / ⟪v ⨯ₑ₃ w, v ⨯ₑ₃ w⟫_ℝ) • (v ⨯ₑ₃ w) := by
  set c := v ⨯ₑ₃ w with hc
  have hcc : ⟪c, c⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hne
  have h1 : c ⨯ₑ₃ b = 0 := by
    rw [hc, cross_cross_eq, real_inner_comm, hv, real_inner_comm, hw, zero_smul, zero_smul,
      sub_self]
  have h2 := cross_cross_eq c b c
  rw [h1] at h2
  have h3 : (0 : EuclideanSpace ℝ (Fin 3)) ⨯ₑ₃ c = 0 := by
    ext i
    fin_cases i <;> simp [crossProduct]
  rw [h3, eq_comm, sub_eq_zero] at h2
  rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hcc, one_smul]

/-!

## B. Coordinates across the field lines

-/

/-- The gradient of a function that is differentiable in terms of two other functions. -/
private lemma grad_comp_pair {A : ℝ × ℝ → ℝ} {a b : Space → ℝ} {x : Space}
    (hA : DifferentiableAt ℝ A (a x, b x)) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    ∇ (fun x => A (a x, b x)) x =
      fderiv ℝ A (a x, b x) (1, 0) • ∇ a x + fderiv ℝ A (a x, b x) (0, 1) • ∇ b x := by
  have h1 : HasFDerivAt (fun x => A (a x, b x)) _ x :=
    HasFDerivAt.comp x (f := fun x => (a x, b x)) hA.hasFDerivAt
      (ha.hasFDerivAt.prodMk hb.hasFDerivAt)
  ext i
  simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Space.deriv_eq, Space.deriv_eq, Space.deriv_eq, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have e (s t : ℝ) : ((s, t) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e (fderiv ℝ a x (basis i)), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The factor `λ` in `B = λ ∇a ⨯ ∇b` is constant along field lines if the divergence of `B`
vanishes. -/
private lemma inner_grad_factor {B : Space → EuclideanSpace ℝ (Fin 3)} {a b l : Space → ℝ}
    {x : Space} (hdiv : (∇ ⬝ B) x = 0) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hl : ContDiff ℝ 1 l) (hB : B =ᶠ[𝓝 x] fun y => l y • (∇ a y ⨯ₑ₃ ∇ b y)) :
    ⟪∇ l x, B x⟫_ℝ = 0 := by
  have ga := contDiff_space_grad (n := 1) ha
  have gb := contDiff_space_grad (n := 1) hb
  have hc : ContDiff ℝ 1 fun y => ∇ a y ⨯ₑ₃ ∇ b y := contDiff_fun_cross ga gb
  have h1 : (∇ ⬝ fun y => l y • (∇ a y ⨯ₑ₃ ∇ b y)) x = 0 := by
    rw [← hdiv]
    simp only [Space.div, Space.deriv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (fun y => (l y • (∇ a y ⨯ₑ₃ ∇ b y)) i) =ᶠ[𝓝 x] fun y => B y i :=
      hB.mono fun y hy => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hy.symm
    rw [h2.fderiv_eq]
  rw [div_fun_smul _ _ (hl.differentiable one_ne_zero) (hc.differentiable one_ne_zero),
    div_cross _ _ (ga.differentiable one_ne_zero) (gb.differentiable one_ne_zero),
    curl_of_grad_eq_zero a ha, curl_of_grad_eq_zero b hb] at h1
  simp only [Pi.zero_apply, inner_zero_right, sub_zero, mul_zero, add_zero] at h1
  rw [hB.self_of_nhds, real_inner_smul_right, h1, mul_zero]

/-!

## C. The Clebsch representation

-/

/-- **Local Clebsch coordinates.** Let `B` be a smooth magnetic field without divergence, and let
`B p ≠ 0`. Then there are smooth functions `α` and `β` such that `B = ∇α ⨯ ∇β` in a neighborhood of
the point `p`. -/
lemma exists_clebsch_chart {B : Space → EuclideanSpace ℝ (Fin 3)} (hB : ContDiff ℝ ∞ B)
    (hdiv : ∀ x, (∇ ⬝ B) x = 0) {p : Space} (hp : B p ≠ 0) :
    ∃ α β : Space → ℝ, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      ∀ᶠ x in 𝓝 p, B x = ∇ α x ⨯ₑ₃ ∇ β x := by
  set e : Space ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Space.basis.repr with he
  set w : Space → Space := fun x => e.symm (B x) with hw
  have hwc : ContDiff ℝ ∞ w := e.symm.contDiff.comp hB
  have hew (x : Space) : e (w x) = B x := e.apply_symm_apply _
  -- Coordinates in which the field lines are straight.
  obtain ⟨φ, hpφ, hφ, hφs, hφw⟩ := TauCeti.exists_openPartialHomeomorph_fderiv_eq_const
    (n := ⊤) (w := w) le_top hwc.contDiffOn (s := Set.univ) (a := p) univ_mem
    (fun h => hp (by rw [← hew, h, map_zero]))
  obtain ⟨u, v, huu, hvv, huv, hub, hvb, hcross⟩ := exists_frame hp
  have hsource : ∀ᶠ x in 𝓝 p, x ∈ φ.source := φ.open_source.mem_nhds hpφ
  -- The two coordinates across the field lines.
  let L (c : EuclideanSpace ℝ (Fin 3)) : Space →L[ℝ] ℝ :=
    (innerSL ℝ c).comp (e.toContinuousLinearEquiv : Space →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hL (c : EuclideanSpace ℝ (Fin 3)) (z : Space) : L c z = ⟪c, e z⟫_ℝ := rfl
  have hcoord (c : EuclideanSpace ℝ (Fin 3)) : ∃ a : Space → ℝ, ContDiff ℝ ∞ a ∧
      a =ᶠ[𝓝 p] fun x => L c (φ x) := by
    have h1 : ContDiffOn ℝ ∞ (fun x => L c (φ x)) φ.source := fun x hx =>
      ((L c).contDiff.contDiffAt.comp x (hφ x hx)).contDiffWithinAt
    obtain ⟨a, ha, -, ha'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional
      hsource
    exact ⟨a, ha, ha'⟩
  obtain ⟨a, ha, ha'⟩ := hcoord u
  obtain ⟨b, hb, hb'⟩ := hcoord v
  have hgrad {f : Space → ℝ} {c : EuclideanSpace ℝ (Fin 3)} (hf : f =ᶠ[𝓝 p] fun x => L c (φ x)) :
      ∀ᶠ x in 𝓝 p, ∀ y : Space, ⟪∇ f x, e y⟫_ℝ = L c (fderiv ℝ φ x y) := by
    filter_upwards [hf.eventually_nhds, hsource] with x h1 h2 y
    have h3 : HasFDerivAt (fun x => L c (φ x)) ((L c).comp (fderiv ℝ φ x)) x :=
      (L c).hasFDerivAt.comp x ((hφ x h2).differentiableAt (by simp)).hasFDerivAt
    rw [he, grad_inner_repr_eq, Filter.EventuallyEq.fderiv_eq h1, h3.fderiv,
      ContinuousLinearMap.comp_apply]
  have hga := hgrad ha'
  have hgb := hgrad hb'
  have horth : ∀ᶠ x in 𝓝 p, ⟪B x, ∇ a x⟫_ℝ = 0 ∧ ⟪B x, ∇ b x⟫_ℝ = 0 := by
    filter_upwards [hga, hgb, hsource] with x h1 h2 h3
    rw [real_inner_comm, ← hew x, h1, hφw x h3, hL, hew, hub, real_inner_comm, h2, hφw x h3, hL,
      hew, hvb]
    exact ⟨rfl, rfl⟩
  -- The derivatives of the chart and of its inverse.
  have hinv {x : Space} (hx : x ∈ φ.source) (y : Space) :
      fderiv ℝ φ x (fderiv ℝ φ.symm (φ x) y) = y := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) (φ.symm (φ x)) := by
      rw [φ.left_inv hx]
      exact ((hφ x hx).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hφs _ (φ.map_source hx)).differentiableAt (by simp)).hasFDerivAt
    have h3 := h1.comp (φ x) h2
    have h4 : (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz using φ.right_inv hz
    have h5 := h3.unique ((hasFDerivAt_id (φ x)).congr_of_eventuallyEq h4)
    exact congrArg (fun T => T y) h5
  have hne : ∀ᶠ x in 𝓝 p, ∇ a x ⨯ₑ₃ ∇ b x ≠ 0 := by
    filter_upwards [hga, hgb, hsource] with x h1 h2 h3 h4
    have h5 := inner_cross_cross (u := ∇ a x) (v := ∇ b x)
      (w := e (fderiv ℝ φ.symm (φ x) (e.symm u))) (e (fderiv ℝ φ.symm (φ x) (e.symm v)))
    have h6 : ∇ a x ⨯ₑ₃ ∇ b x = 0 := h4
    rw [h6, inner_zero_left, h1, h1, h2, h2, hinv h3, hinv h3, hL, hL, hL, hL,
      e.apply_symm_apply, e.apply_symm_apply, huu, huv, zero_mul] at h5
    exact hvv (by linarith)
  -- The factor `λ`.
  have hga' (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (∇ f) :=
    contDiff_infty.mpr fun n => contDiff_space_grad (n := n) (contDiff_infty.mp hf _)
  set c : Space → EuclideanSpace ℝ (Fin 3) := fun x => ∇ a x ⨯ₑ₃ ∇ b x with hc
  have hcc : ContDiff ℝ ∞ c := contDiff_fun_cross (hga' a ha) (hga' b hb)
  obtain ⟨l, hl, hl'⟩ : ∃ l : Space → ℝ, ContDiff ℝ ∞ l ∧
      l =ᶠ[𝓝 p] fun x => ⟪B x, c x⟫_ℝ / ⟪c x, c x⟫_ℝ := by
    have hU : IsOpen {x | c x ≠ 0} := isOpen_ne_fun hcc.continuous continuous_const
    have h1 : ContDiffOn ℝ ∞ (fun x => ⟪B x, c x⟫_ℝ / ⟪c x, c x⟫_ℝ) {x | c x ≠ 0} :=
      (hB.inner ℝ hcc).contDiffOn.div (hcc.inner ℝ hcc).contDiffOn fun x hx =>
        inner_self_ne_zero.mpr hx
    obtain ⟨l, hl, -, hl'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional
      (hU.mem_nhds hne.self_of_nhds)
    exact ⟨l, hl, hl'⟩
  have hBl : ∀ᶠ x in 𝓝 p, B x = l x • c x := by
    filter_upwards [horth, hne, hl'] with x h1 h2 h3
    rw [h3]
    exact eq_smul_cross h1.1 h1.2 h2
  have hlB : ∀ᶠ x in 𝓝 p, ⟪∇ l x, B x⟫_ℝ = 0 := by
    filter_upwards [hBl.eventually_nhds] with x hx
    exact inner_grad_factor (hdiv x) (ha.of_le (by simp)) (hb.of_le (by simp)) (hl.of_le (by simp))
      hx
  -- In the chart the factor does not change in the direction of the field.
  have hmaps : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have h1 := φ.continuousAt_symm (φ.map_source hpφ)
    rwa [ContinuousAt, φ.left_inv hpφ] at h1
  have hconst : ∀ᶠ z in 𝓝 (φ p), HasFDerivAt (fun z => l (φ.symm z))
      ((fderiv ℝ l (φ.symm z)).comp (fderiv ℝ φ.symm z)) z ∧
        fderiv ℝ l (φ.symm z) (fderiv ℝ φ.symm z (w p)) = 0 := by
    filter_upwards [hmaps.eventually hlB, φ.open_target.mem_nhds (φ.map_source hpφ)] with z h1 h2
    have h3 := ((hφs z h2).differentiableAt (by simp)).hasFDerivAt
    refine ⟨((hl.differentiable (by simp)) _).hasFDerivAt.comp z h3, ?_⟩
    have h4 := φ.map_target h2
    have h5 : fderiv ℝ φ.symm z (w p) = w (φ.symm z) := by
      have k1 := ((hφ _ h4).differentiableAt (by simp)).hasFDerivAt
      have k2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm z) (φ (φ.symm z)) := by rwa [φ.right_inv h2]
      have k3 := k2.comp (φ.symm z) k1
      have k4 : (φ.symm ∘ φ) =ᶠ[𝓝 (φ.symm z)] id := by
        filter_upwards [φ.open_source.mem_nhds h4] with y hy using φ.left_inv hy
      have k5 := k3.unique ((hasFDerivAt_id _).congr_of_eventuallyEq k4)
      rw [← hφw _ h4]
      exact congrArg (fun T => T (w (φ.symm z))) k5
    rw [h5, ← grad_inner_repr_eq, ← he, hew]
    exact h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hconst
  -- The point with given values of the two coordinates on the plane through `φ p`.
  set q : ℝ × ℝ → Space := fun y => φ p + (y.1 - L u (φ p)) • e.symm u +
    ((y.2 - L v (φ p)) / ⟪v, v⟫_ℝ) • e.symm v with hq
  have hqc : ContDiff ℝ ∞ q := by fun_prop
  have hq0 : q (L u (φ p), L v (φ p)) = φ p := by simp [hq]
  have hdiff (z : Space) : ∃ r : ℝ, z - q (L u z, L v z) = r • w p := by
    set d := e (z - q (L u z, L v z)) with hd
    have hd' : d = e z - e (φ p) - (L u z - L u (φ p)) • u -
        ((L v z - L v (φ p)) / ⟪v, v⟫_ℝ) • v := by
      rw [hd, hq]
      simp only [map_sub, map_add, map_smul, e.apply_symm_apply]
      abel
    have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    have h1 : ⟪d, u⟫_ℝ = 0 := by
      rw [real_inner_comm, hd']
      simp only [inner_sub_right, real_inner_smul_right, huu, huv, hL]
      ring
    have h2 : ⟪d, v⟫_ℝ = 0 := by
      rw [real_inner_comm, hd']
      simp only [inner_sub_right, real_inner_smul_right, hvu, hL]
      field_simp
      ring
    have h3 := eq_smul_cross h1 h2 (by rwa [hcross])
    rw [hcross] at h3
    refine ⟨⟪d, B p⟫_ℝ / ⟪B p, B p⟫_ℝ, e.injective ?_⟩
    rw [map_smul, hew, ← hd]
    exact h3
  -- The factor as a function of the two coordinates.
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ × ℝ → ℝ, ContDiff ℝ ∞ m ∧
      m =ᶠ[𝓝 (L u (φ p), L v (φ p))] fun y => l (φ.symm (q y)) := by
    have hU : IsOpen (q ⁻¹' φ.target) := φ.open_target.preimage hqc.continuous
    have h1 : ContDiffOn ℝ ∞ (fun y => l (φ.symm (q y))) (q ⁻¹' φ.target) := fun y hy =>
      (hl.contDiffAt.comp y ((hφs _ hy).comp y hqc.contDiffAt)).contDiffWithinAt
    obtain ⟨m, hm, -, hm'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional
      (hU.mem_nhds (by rw [Set.mem_preimage, hq0]; exact φ.map_source hpφ))
    exact ⟨m, hm, hm'⟩
  have hpair : Tendsto (fun x => (a x, b x)) (𝓝 p) (𝓝 (L u (φ p), L v (φ p))) := by
    have h1 := (ha.continuous.prodMk hb.continuous).tendsto p
    rwa [ha'.self_of_nhds, hb'.self_of_nhds] at h1
  have hlm : ∀ᶠ x in 𝓝 p, l x = m (a x, b x) := by
    have hqt : Tendsto (fun x => q (a x, b x)) (𝓝 p) (𝓝 (φ p)) := by
      have h1 := (hqc.continuous.tendsto _).comp hpair
      rwa [hq0] at h1
    filter_upwards [hpair.eventually hm', ha', hb', hsource,
      hqt.eventually (Metric.ball_mem_nhds _ hε),
      (φ.continuousAt hpφ).eventually (Metric.ball_mem_nhds _ hε)] with x h1 h2 h3 h4 h5 h6
    rw [h1]
    obtain ⟨r, hr⟩ := hdiff (φ x)
    rw [← h2, ← h3] at hr
    -- The segment between the two points is parallel to the field.
    have h7 : l (φ.symm (φ x)) = l (φ.symm (q (a x, b x))) := by
      have hseg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt
          (fun s : ℝ => l (φ.symm (q (a x, b x) + s • (φ x - q (a x, b x))))) 0 s := by
        obtain ⟨k1, k2⟩ := hball _ ((convex_ball (φ p) ε).add_smul_sub_mem h5 h6 hs)
        have k3 : HasDerivAt (fun s : ℝ => q (a x, b x) + s • (φ x - q (a x, b x)))
            (φ x - q (a x, b x)) s := by
          simpa using ((hasDerivAt_id' s).smul_const (φ x - q (a x, b x))).const_add (q (a x, b x))
        refine (k1.comp_hasDerivAt s k3).congr_deriv ?_
        generalize q (a x, b x) + s • (φ x - q (a x, b x)) = z at k2 ⊢
        rw [hr, map_smul, ContinuousLinearMap.comp_apply, k2, smul_zero]
      have h8 := constant_of_has_deriv_right_zero
        (f := fun s : ℝ => l (φ.symm (q (a x, b x) + s • (φ x - q (a x, b x))))) (a := 0) (b := 1)
        (fun s hs => (hseg s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hseg s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 (by simp)
      simpa using h8
    rw [← h7, φ.left_inv h4]
  -- The primitive of the factor with respect to the first coordinate.
  set A : ℝ × ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y.1, m (s, y.2) with hA
  have hAc : ContDiff ℝ ∞ A := by
    have h1 := intervalIntegral.contDiff_parametric_primitive_of_contDiff (n := ⊤)
      (f := fun (t : ℝ) (s : ℝ) => m (s, t)) (hm.comp (contDiff_snd.prodMk contDiff_fst)) 0
    exact h1.comp (contDiff_snd.prodMk contDiff_fst)
  have hA1 (y : ℝ × ℝ) : fderiv ℝ A y (1, 0) = m y := by
    have h1 : HasDerivAt (fun s => A (s, y.2)) (m (y.1, y.2)) y.1 :=
      (by fun_prop : Continuous fun s => m (s, y.2)).integral_hasStrictDerivAt 0 y.1 |>.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, y.2)) ((1 : ℝ), (0 : ℝ)) y.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h3 := ((hAc.differentiable (by simp)) (y.1, y.2)).hasFDerivAt.comp_hasDerivAt y.1 h2
    exact h3.unique h1
  refine ⟨fun x => A (a x, b x), b, hAc.comp (ha.prodMk hb), hb, ?_⟩
  filter_upwards [hBl, hlm] with x h1 h2
  have h3 := grad_comp_pair ((hAc.differentiable (by simp)) (a x, b x))
    ((ha.differentiable (by simp)) x) ((hb.differentiable (by simp)) x)
  rw [hA1] at h3
  have h4 (r s : ℝ) (g g' : EuclideanSpace ℝ (Fin 3)) :
      (r • g + s • g') ⨯ₑ₃ g' = r • (g ⨯ₑ₃ g') := by
    rw [cross_add_left, cross_smul_left, cross_smul_left, cross_self_eq_zero, smul_zero, add_zero]
  rw [h1, h2, h3]
  exact (h4 _ _ _ _).symm

end Plasma
