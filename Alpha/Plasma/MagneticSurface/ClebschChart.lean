/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.ODE.Straightening
/-!

# Local Clebsch coordinates of a magnetic field

A magnetic field as the cross product of two gradients near a point.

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
- C. The chart and the transverse coordinates
- D. Functions that are constant along lines
- E. The Clebsch representation

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_et_al_1991]
-/

@[expose] public section

namespace Plasma

open TimeAndSpace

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
  have ga := Space.contDiff_grad (n := 1) ha
  have gb := Space.contDiff_grad (n := 1) hb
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

## C. The chart and the transverse coordinates

-/

/-- The derivative of a chart and the derivative of the inverse chart are inverse to each other. -/
private lemma fderiv_fderiv_symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ φ.source) (hφ : DifferentiableAt ℝ φ x) (hφs : DifferentiableAt ℝ φ.symm (φ x))
    (y : F) : fderiv ℝ φ x (fderiv ℝ φ.symm (φ x) y) = y := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact hφ.hasFDerivAt
  have h3 := h1.comp (φ x) hφs.hasFDerivAt
  have h4 : (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz using φ.right_inv hz
  have h5 := h3.unique ((hasFDerivAt_id (φ x)).congr_of_eventuallyEq h4)
  exact congrArg (fun T => T y) h5

/-- For a smooth map `φ` near `p` and a constant vector `c` there is a smooth function `a` on the
whole space that is equal to `c · φ x` near `p`. Its gradient there is given by the derivative of
`φ`. -/
private lemma exists_contDiff_eq_inner {φ : Space → Space} {s : Set Space} {p : Space}
    (hs : IsOpen s) (hp : p ∈ s) (hφ : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : Space → ℝ, ContDiff ℝ ∞ a ∧ ∀ᶠ x in 𝓝 p, a x = ⟪c, Space.basis.repr (φ x)⟫_ℝ ∧
      ∀ y : Space, ⟪∇ a x, Space.basis.repr y⟫_ℝ =
        ⟪c, Space.basis.repr (fderiv ℝ φ x y)⟫_ℝ := by
  let L : Space →L[ℝ] ℝ := (innerSL ℝ c).comp
    (Space.basis (d := 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (z : Space) : L z = ⟪c, Space.basis.repr z⟫_ℝ := rfl
  have h1 : ContDiffOn ℝ ∞ (fun x => L (φ x)) s := fun x hx =>
    (L.contDiff.contDiffAt.comp x (hφ x hx)).contDiffWithinAt
  obtain ⟨a, ha, -, ha'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional (hs.mem_nhds hp)
  refine ⟨a, ha, ?_⟩
  filter_upwards [ha'.eventually_nhds, hs.mem_nhds hp] with x h1 h2
  refine ⟨h1.self_of_nhds, fun y => ?_⟩
  have h3 : HasFDerivAt (fun x => L (φ x)) (L.comp (fderiv ℝ φ x)) x :=
    L.hasFDerivAt.comp x ((hφ x h2).differentiableAt (by simp)).hasFDerivAt
  rw [grad_inner_repr_eq, Filter.EventuallyEq.fderiv_eq h1, h3.fderiv,
    ContinuousLinearMap.comp_apply, hL]

/-- Let `u`, `v` be orthogonal to each other and to `w₀ = u ⨯ v`. The plane through `z₀` that is
spanned by `u` and `v` is a transverse section of the lines with the direction `w₀`. The point of
the plane with given inner products with `u` and `v` depends smoothly on these two numbers. -/
private lemma exists_transverse_section {u v : EuclideanSpace ℝ (Fin 3)} {w₀ : Space}
    (huu : ⟪u, u⟫_ℝ = 1) (hvv : ⟪v, v⟫_ℝ ≠ 0) (huv : ⟪u, v⟫_ℝ = 0) (hw₀ : w₀ ≠ 0)
    (hcross : u ⨯ₑ₃ v = Space.basis.repr w₀) (z₀ : Space) :
    ∃ q : ℝ × ℝ → Space, ContDiff ℝ ∞ q ∧
      q (⟪u, Space.basis.repr z₀⟫_ℝ, ⟪v, Space.basis.repr z₀⟫_ℝ) = z₀ ∧
      ∀ z, ∃ r : ℝ,
        z - q (⟪u, Space.basis.repr z⟫_ℝ, ⟪v, Space.basis.repr z⟫_ℝ) = r • w₀ := by
  set e : Space ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Space.basis.repr with he
  set q : ℝ × ℝ → Space := fun y => z₀ + (y.1 - ⟪u, e z₀⟫_ℝ) • e.symm u +
    ((y.2 - ⟪v, e z₀⟫_ℝ) / ⟪v, v⟫_ℝ) • e.symm v with hq
  refine ⟨q, by fun_prop, by simp [hq], fun z => ?_⟩
  set d := e (z - q (⟪u, e z⟫_ℝ, ⟪v, e z⟫_ℝ)) with hd
  have hd' : d = e z - e z₀ - (⟪u, e z⟫_ℝ - ⟪u, e z₀⟫_ℝ) • u -
      ((⟪v, e z⟫_ℝ - ⟪v, e z₀⟫_ℝ) / ⟪v, v⟫_ℝ) • v := by
    rw [hd, hq]
    simp only [map_sub, map_add, map_smul, e.apply_symm_apply]
    abel
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have h1 : ⟪d, u⟫_ℝ = 0 := by
    rw [real_inner_comm, hd']
    simp only [inner_sub_right, real_inner_smul_right, huu, huv]
    ring
  have h2 : ⟪d, v⟫_ℝ = 0 := by
    rw [real_inner_comm, hd']
    simp only [inner_sub_right, real_inner_smul_right, hvu]
    field_simp
    ring
  have h3 := eq_smul_cross h1 h2 (by rw [hcross]; simpa using hw₀)
  rw [hcross] at h3
  refine ⟨⟪d, e w₀⟫_ℝ / ⟪e w₀, e w₀⟫_ℝ, e.injective ?_⟩
  rw [map_smul, ← hd]
  exact h3

/-!

## D. Functions that are constant along lines

-/

/-- A function on a ball whose derivative in the direction `w₀` is zero takes equal values at two
points of the ball that lie on a line with this direction. -/
private lemma eq_of_fderiv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z₀ w₀ y z : E} {ε r : ℝ}
    (hg : ∀ x ∈ Metric.ball z₀ ε, DifferentiableAt ℝ g x ∧ fderiv ℝ g x w₀ = 0)
    (hy : y ∈ Metric.ball z₀ ε) (hz : z ∈ Metric.ball z₀ ε) (hr : z - y = r • w₀) : g z = g y := by
  have hseg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => g (y + s • (z - y))) 0 s := by
    obtain ⟨k1, k2⟩ := hg _ ((convex_ball z₀ ε).add_smul_sub_mem hy hz hs)
    have k3 : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) s := by
      simpa using ((hasDerivAt_id' s).smul_const (z - y)).const_add y
    refine (k1.hasFDerivAt.comp_hasDerivAt s k3).congr_deriv ?_
    rw [hr] at k2 ⊢
    rw [map_smul, k2, smul_zero]
  have h8 := constant_of_has_deriv_right_zero
    (f := fun s : ℝ => g (y + s • (z - y))) (a := 0) (b := 1)
    (fun s hs => (hseg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hseg s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 (by simp)
  simpa using h8

/-- Let the derivative of a smooth function `g` in the direction `w₀` be zero near `z₀`. Let `L` be
two continuous functions and `q` a smooth section, so that `z` and `q (L z)` are on the same line
with the direction `w₀`. Then `g` is a smooth function of `L` near `z₀`. -/
private lemma exists_contDiff_comp_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {s : Set E} {z₀ w₀ : E} {L : E → ℝ × ℝ} {q : ℝ × ℝ → E}
    (hs : IsOpen s) (hz₀ : z₀ ∈ s) (hg : ContDiffOn ℝ ∞ g s)
    (hgw : ∀ᶠ z in 𝓝 z₀, fderiv ℝ g z w₀ = 0) (hL : Continuous L) (hq : ContDiff ℝ ∞ q)
    (hq0 : q (L z₀) = z₀) (hqL : ∀ z, ∃ r : ℝ, z - q (L z) = r • w₀) :
    ∃ m : ℝ × ℝ → ℝ, ContDiff ℝ ∞ m ∧ ∀ᶠ z in 𝓝 z₀, g z = m (L z) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => g (q y)) (q ⁻¹' s) := hg.comp hq.contDiffOn fun _ h => h
  obtain ⟨m, hm, -, hm'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional
    ((hs.preimage hq.continuous).mem_nhds (by rwa [Set.mem_preimage, hq0]))
  refine ⟨m, hm, ?_⟩
  have hdiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ g z ∧ fderiv ℝ g z w₀ = 0 := by
    filter_upwards [hs.mem_nhds hz₀, hgw] with z h2 h3
    exact ⟨(hg.contDiffAt (hs.mem_nhds h2)).differentiableAt (by simp), h3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
  have hqt : Tendsto (fun z => q (L z)) (𝓝 z₀) (𝓝 z₀) := by
    have h2 := (hq.continuous.comp hL).tendsto z₀
    rwa [Function.comp_apply, hq0] at h2
  filter_upwards [(hL.tendsto z₀).eventually hm', hqt.eventually (Metric.ball_mem_nhds _ hε),
    Metric.ball_mem_nhds _ hε] with z h2 h3 h4
  obtain ⟨r, hr⟩ := hqL z
  rw [h2]
  exact eq_of_fderiv_apply_eq_zero hball h3 h4 hr

/-- A smooth function of two variables has a smooth primitive with respect to the first
variable. -/
private lemma exists_primitive_fst {m : ℝ × ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ y, fderiv ℝ A y (1, 0) = m y := by
  set A : ℝ × ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y.1, m (s, y.2) with hA
  have hAc : ContDiff ℝ ∞ A := by
    have h1 := intervalIntegral.contDiff_parametric_primitive_of_contDiff (n := ⊤)
      (f := fun (t : ℝ) (s : ℝ) => m (s, t)) (hm.comp (contDiff_snd.prodMk contDiff_fst)) 0
    exact h1.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨A, hAc, fun y => ?_⟩
  have h1 : HasDerivAt (fun s => A (s, y.2)) (m (y.1, y.2)) y.1 :=
    (by fun_prop : Continuous fun s => m (s, y.2)).integral_hasStrictDerivAt 0 y.1 |>.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, y.2)) ((1 : ℝ), (0 : ℝ)) y.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h3 := ((hAc.differentiable (by simp)) (y.1, y.2)).hasFDerivAt.comp_hasDerivAt y.1 h2
  exact h3.unique h1

/-!

## E. The Clebsch representation

-/

/-- Let `B` be a smooth field without divergence that is orthogonal to `∇a` and `∇b` near `p`, with
`∇a ⨯ ∇b ≠ 0`. Then `B = λ ∇a ⨯ ∇b` near `p` with a smooth factor `λ` that is constant along the
field lines. -/
private lemma exists_factor {B : Space → EuclideanSpace ℝ (Fin 3)} (hB : ContDiff ℝ ∞ B)
    (hdiv : ∀ x, (∇ ⬝ B) x = 0) {a b : Space → ℝ} {p : Space} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (horth : ∀ᶠ x in 𝓝 p, ⟪B x, ∇ a x⟫_ℝ = 0 ∧ ⟪B x, ∇ b x⟫_ℝ = 0)
    (hne : ∇ a p ⨯ₑ₃ ∇ b p ≠ 0) :
    ∃ l : Space → ℝ, ContDiff ℝ ∞ l ∧ (∀ᶠ x in 𝓝 p, B x = l x • (∇ a x ⨯ₑ₃ ∇ b x)) ∧
      ∀ᶠ x in 𝓝 p, ⟪∇ l x, B x⟫_ℝ = 0 := by
  have hga' (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (∇ f) :=
    contDiff_infty.mpr fun n =>
      Space.contDiff_grad (n := n) (by exact_mod_cast contDiff_infty.mp hf (n + 1))
  set c : Space → EuclideanSpace ℝ (Fin 3) := fun x => ∇ a x ⨯ₑ₃ ∇ b x with hc
  have hcc : ContDiff ℝ ∞ c := contDiff_fun_cross (hga' a ha) (hga' b hb)
  have hU : IsOpen {x | c x ≠ 0} := isOpen_ne_fun hcc.continuous continuous_const
  have h1 : ContDiffOn ℝ ∞ (fun x => ⟪B x, c x⟫_ℝ / ⟪c x, c x⟫_ℝ) {x | c x ≠ 0} :=
    (hB.inner ℝ hcc).contDiffOn.div (hcc.inner ℝ hcc).contDiffOn fun x hx =>
      inner_self_ne_zero.mpr hx
  obtain ⟨l, hl, -, hl'⟩ := h1.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds hne)
  have hBl : ∀ᶠ x in 𝓝 p, B x = l x • c x := by
    filter_upwards [horth, hU.mem_nhds hne, hl'] with x h1 h2 h3
    rw [h3]
    exact eq_smul_cross h1.1 h1.2 h2
  refine ⟨l, hl, hBl, ?_⟩
  filter_upwards [hBl.eventually_nhds] with x hx
  exact inner_grad_factor (hdiv x) (ha.of_le (by simp)) (hb.of_le (by simp)) (hl.of_le (by simp))
    hx

/-- A field `B = m(a, b) ∇a ⨯ ∇b` near `p` with smooth functions `a`, `b` and `m` has Clebsch
coordinates. The first coordinate is the primitive of `m` with respect to `a`. -/
private lemma exists_clebsch_of_factor {B : Space → EuclideanSpace ℝ (Fin 3)} {a b : Space → ℝ}
    {m : ℝ × ℝ → ℝ} {p : Space} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hm : ContDiff ℝ ∞ m)
    (h : ∀ᶠ x in 𝓝 p, B x = m (a x, b x) • (∇ a x ⨯ₑ₃ ∇ b x)) :
    ∃ α β : Space → ℝ, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      ∀ᶠ x in 𝓝 p, B x = ∇ α x ⨯ₑ₃ ∇ β x := by
  obtain ⟨A, hAc, hA1⟩ := exists_primitive_fst hm
  refine ⟨fun x => A (a x, b x), b, hAc.comp (ha.prodMk hb), hb, ?_⟩
  filter_upwards [h] with x h1
  have h3 := grad_comp_pair ((hAc.differentiable (by simp)) (a x, b x))
    ((ha.differentiable (by simp)) x) ((hb.differentiable (by simp)) x)
  rw [hA1] at h3
  have h4 (r s : ℝ) (g g' : EuclideanSpace ℝ (Fin 3)) :
      (r • g + s • g') ⨯ₑ₃ g' = r • (g ⨯ₑ₃ g') := by
    rw [cross_add_left, cross_smul_left, cross_smul_left, cross_self_eq_zero, smul_zero, add_zero]
  rw [h1, h3]
  exact (h4 _ _ _ _).symm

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
  -- The two coordinates across the field lines and the factor `λ`.
  obtain ⟨a, ha, ha'⟩ := exists_contDiff_eq_inner φ.open_source hpφ hφ u
  obtain ⟨b, hb, hb'⟩ := exists_contDiff_eq_inner φ.open_source hpφ hφ v
  have horth : ∀ᶠ x in 𝓝 p, ⟪B x, ∇ a x⟫_ℝ = 0 ∧ ⟪B x, ∇ b x⟫_ℝ = 0 := by
    filter_upwards [ha', hb', hsource] with x h1 h2 h3
    rw [real_inner_comm, ← hew x, h1.2, hφw x h3, ← he, hew, hub, real_inner_comm, h2.2, hφw x h3,
      ← he, hew, hvb]
    exact ⟨rfl, rfl⟩
  have hφd {x : Space} (hx : x ∈ φ.source) : DifferentiableAt ℝ φ x :=
    (hφ x hx).differentiableAt (by simp)
  have hφsd {z : Space} (hz : z ∈ φ.target) : DifferentiableAt ℝ φ.symm z :=
    (hφs z hz).differentiableAt (by simp)
  have hne : ∇ a p ⨯ₑ₃ ∇ b p ≠ 0 := fun h6 => by
    have hinv := fderiv_fderiv_symm φ hpφ (hφd hpφ) (hφsd (φ.map_source hpφ))
    have h5 := inner_cross_cross (u := ∇ a p) (v := ∇ b p)
      (w := e (fderiv ℝ φ.symm (φ p) (e.symm u))) (e (fderiv ℝ φ.symm (φ p) (e.symm v)))
    rw [h6, inner_zero_left, ha'.self_of_nhds.2, ha'.self_of_nhds.2, hb'.self_of_nhds.2,
      hb'.self_of_nhds.2, hinv, hinv, e.apply_symm_apply, e.apply_symm_apply, huu, huv,
      zero_mul] at h5
    exact hvv (by linarith)
  obtain ⟨l, hl, hBl, hlB⟩ := exists_factor hB hdiv ha hb horth hne
  -- In the chart the factor does not change in the direction of the field.
  have hconst : ∀ᶠ z in 𝓝 (φ p), fderiv ℝ (l ∘ φ.symm) z (w p) = 0 := by
    have hmaps := φ.continuousAt_symm (φ.map_source hpφ)
    rw [ContinuousAt, φ.left_inv hpφ] at hmaps
    filter_upwards [hmaps.eventually hlB, φ.open_target.mem_nhds (φ.map_source hpφ)] with z h1 h2
    have h4 := φ.map_target h2
    have h5 := fderiv_fderiv_symm φ.symm h2 (hφsd h2) (hφd h4) (w (φ.symm z))
    rw [OpenPartialHomeomorph.symm_symm, hφw _ h4] at h5
    rw [fderiv_comp z (hl.differentiable (by simp) _) (hφsd h2), ContinuousLinearMap.comp_apply,
      h5, ← grad_inner_repr_eq, ← he, hew]
    exact h1
  obtain ⟨q, hqc, hq0, hq⟩ := exists_transverse_section huu hvv huv
    (fun h => hp (by rw [← hew, h, map_zero])) (hcross.trans (hew p).symm) (φ p)
  obtain ⟨m, hm, hlm⟩ := exists_contDiff_comp_of_fderiv_eq_zero
    (L := fun z => (⟪u, e z⟫_ℝ, ⟪v, e z⟫_ℝ)) φ.open_target (φ.map_source hpφ)
    (hl.comp_contDiffOn fun z hz => (hφs z hz).contDiffWithinAt) hconst (by fun_prop) hqc hq0 hq
  refine exists_clebsch_of_factor ha hb hm ?_
  filter_upwards [hBl, (φ.continuousAt hpφ).eventually hlm, ha', hb', hsource] with x h1 h2 h3 h4 h5
  rw [h1, h3.1, h4.1, ← h2, Function.comp_apply, φ.left_inv h5]

end Plasma
