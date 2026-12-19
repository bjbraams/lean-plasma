/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.WeakGradient
public import Alpha.Plasma.Collisions.LinearizedLandau
import Alpha.Mathematics.ForMathlib.ParallelIncrementsFamily
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!

# The kernel of the linearized Landau operator for weakly differentiable functions

Only density, momentum and energy perturbations are unaffected by collisions.

## i. Overview

The quadratic form of the linearized collision operator contains only the gradients of the
perturbations `h_a`. It is therefore defined for all functions with weak gradients `G_a` for which
the integrals converge. These functions do not need to be continuous. Functions with a finite norm
`∫ M_a h_a² dv` are locally integrable, so that the form is defined in particular on a subspace of
the Hilbert space with this norm.

The larger domain does not contain new collision invariants. If the form vanishes, then
`G_a(v) / m_a - G_b(v') / m_b` is a multiple of `v - v'` for almost all pairs of velocities. The
averages of `h_a` over small balls with a smooth weight then satisfy the same relation for all
pairs. They are collision invariants by the result for continuously differentiable functions. The
limit for balls of vanishing size is a collision invariant too, since these form a space of finite
dimension.

The closure of the form and the self-adjoint operator that it defines are not considered here.

## ii. Key results

- `Plasma.weakCollisionForm` : The bilinear form in terms of the weak gradients.
- `Plasma.linearizedCollisionForm_eq_weakCollisionForm` : The continuously differentiable case.
- `Plasma.locallyIntegrable_of_integrable_mul_sq` : Functions with a finite norm.
- `Plasma.weakCollisionForm_self_eq_zero_iff` : The kernel.

## iii. Table of contents

- A. The form for weak gradients
- B. Functions with a finite norm
- C. The kernel

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Filter InnerProductSpace MeasureTheory Topology
open scoped ContDiff Convolution

variable {ι : Type*} [Fintype ι] (s : ι → ChargedParticle) (κ : ι → ι → ℝ)
  (M : ι → EuclideanSpace ℝ (Fin 3) → ℝ)

/-!

## A. The form for weak gradients

-/

/-- The difference `G(v) / m_a - G'(v') / m_b` for the gradients `G` and `G'` of the perturbations
of two species. -/
noncomputable def weakCollisionDifference (a b : ChargedParticle)
    (G G' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v v' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / a.mass) • G v - (1 / b.mass) • G' v'

/-- The bilinear form of the linearized collision operator for two families of perturbations with
the weak gradients `G` and `K`. -/
noncomputable def weakCollisionForm
    (G K : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2) * ∑ a, ∑ b, κ a b * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    M a p.1 * M b p.2 * ⟪weakCollisionDifference (s a) (s b) (G a) (G b) p.1 p.2,
      landauTensor (p.1 - p.2) (weakCollisionDifference (s a) (s b) (K a) (K b) p.1 p.2)⟫_ℝ

/-- For continuously differentiable functions the form is the one of the linearized operator. -/
lemma linearizedCollisionForm_eq_weakCollisionForm
    (h k : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : linearizedCollisionForm s κ M h k =
      weakCollisionForm s κ M (fun a => gradient (h a)) fun a => gradient (k a) := by
  simp only [linearizedCollisionForm, weakCollisionForm, collisionDifference,
    weakCollisionDifference]

variable {s κ M}

/-- The form depends only on the classes of the gradients up to sets of measure zero. -/
lemma weakCollisionForm_congr_ae
    {G G' K K' : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : ∀ a, G a =ᵐ[volume] G' a) (hK : ∀ a, K a =ᵐ[volume] K' a) :
    weakCollisionForm s κ M G K = weakCollisionForm s κ M G' K' := by
  simp only [weakCollisionForm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine integral_congr_ae ?_
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hG a),
    Measure.quasiMeasurePreserving_snd.ae (hG b), Measure.quasiMeasurePreserving_fst.ae (hK a),
    Measure.quasiMeasurePreserving_snd.ae (hK b)] with p h1 h2 h3 h4
  simp only [weakCollisionDifference, h1, h2, h3, h4]

/-!

## B. Functions with a finite norm

-/

/-- A function `h` for which `∫ M h² dv` converges, with a continuous and positive weight `M`, is
locally integrable. -/
lemma locallyIntegrable_of_integrable_mul_sq {M h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM : ∀ v, 0 < M v) (hMc : Continuous M) (hh : AEStronglyMeasurable h)
    (hint : Integrable fun v => M v * h v ^ 2) : LocallyIntegrable h := by
  have h1 : LocallyIntegrable fun v => (M v)⁻¹ * (M v * h v ^ 2) := by
    rw [← locallyIntegrableOn_univ]
    exact (hint.locallyIntegrable.locallyIntegrableOn _).continuousOn_mul
      (hMc.inv₀ fun v => (hM v).ne').continuousOn isOpen_univ.isLocallyClosed
  have h2 : LocallyIntegrable fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) :=
    continuous_const.locallyIntegrable
  refine (h1.add h2).mono hh (.of_forall fun v => ?_)
  have h3 : (M v)⁻¹ * (M v * h v ^ 2) = h v ^ 2 := inv_mul_cancel_left₀ (hM v).ne' _
  simp only [Pi.add_apply, h3, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ h v ^ 2 + 1), ← sq_abs (h v)]
  nlinarith [sq_nonneg (|h v| - 1), abs_nonneg (h v)]

/-!

## C. The kernel

-/

/-- Almost all pairs of velocities are different. -/
private lemma ae_fst_ne_snd :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), p.1 ≠ p.2 := by
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae h1).mpr ?_
  refine .of_forall fun v => ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with w hw
  exact fun h => hw h.symm

omit [Fintype ι] in
/-- A limit almost everywhere of collision invariants is a collision invariant. -/
private lemma exists_collisionInvariant_of_tendsto [Finite ι]
    {h : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {H : ℕ → ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hH : ∀ n, H n ∈ LinearMap.range (collisionInvariant s))
    (hlim : ∀ a, ∀ᵐ v, Tendsto (fun n => H n a v) atTop (𝓝 (h a v))) :
    ∃ x, ∀ a, h a =ᵐ[volume] collisionInvariant s x a := by
  set S : Set (ι × EuclideanSpace ℝ (Fin 3)) :=
    {q | Tendsto (fun n => H n q.1 q.2) atTop (𝓝 (h q.1 q.2))} with hS
  let R : (ι → EuclideanSpace ℝ (Fin 3) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f q => f q.1.1 q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcl : IsClosed (LinearMap.range (R ∘ₗ collisionInvariant s) : Set (S → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hmem : R h ∈ LinearMap.range (R ∘ₗ collisionInvariant s) := by
    refine hcl.mem_of_tendsto (f := fun n => R (H n)) (b := atTop)
      (tendsto_pi_nhds.mpr fun q => q.2) (.of_forall fun n => ?_)
    obtain ⟨x, hx⟩ := hH n
    exact ⟨x, by rw [LinearMap.comp_apply, hx]⟩
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, fun a => ?_⟩
  filter_upwards [hlim a] with v hv
  exact (congrFun hx ⟨(a, v), hv⟩).symm

/-- If the quadratic form vanishes, then for each pair of interacting species the difference of the
gradients per unit mass is parallel to the relative velocity for almost all pairs of velocities. -/
private lemma ae_exists_eq_smul_of_weakCollisionForm_eq_zero (hκ : ∀ a b, 0 ≤ κ a b)
    (hM : ∀ a v, 0 < M a v) {g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hint : ∀ a b, Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      M a p.1 * M b p.2 * ⟪weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2,
        landauTensor (p.1 - p.2) (weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2)⟫_ℝ)
    (h0 : weakCollisionForm s κ M g g = 0) {a b : ι} (hab : 0 < κ a b) :
    ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume, ∃ k : ℝ,
      ((1 / (s a).mass) • g a) p.1 - ((1 / (s b).mass) • g b) p.2 = k • (p.1 - p.2) := by
  have hnn (a b : ι) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      0 ≤ M a p.1 * M b p.2 * ⟪weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2,
        landauTensor (p.1 - p.2)
          (weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2)⟫_ℝ :=
    mul_nonneg (mul_pos (hM _ _) (hM _ _)).le (inner_landauTensor_nonneg _ _)
  have hnn' (a b : ι) := mul_nonneg (hκ a b) (integral_nonneg (μ := volume) (hnn a b))
  have h1 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn' a b).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn' a b).mp h1 a
      (Finset.mem_univ a)) b (Finset.mem_univ b)
  have h3 := (integral_eq_zero_iff_of_nonneg (hnn a b) (hint a b)).mp
    ((mul_eq_zero.mp h2).resolve_left hab.ne')
  rw [← Measure.volume_eq_prod]
  filter_upwards [h3, ae_fst_ne_snd] with p hp hne
  have h4 := (mul_eq_zero.mp hp).resolve_left (mul_pos (hM _ _) (hM _ _)).ne'
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    ((inner_landauTensor_eq_zero_iff (sub_ne_zero.mpr hne) _).mp h4)
  exact ⟨k, hk.symm⟩

omit [Fintype ι] in
/-- Let the differences of the gradients per unit mass be parallel to the relative velocity for
almost all pairs of velocities. Then the convolution of the perturbations with a smooth function of
compact support is a collision invariant. -/
private lemma convolution_mem_range_collisionInvariant {G : SimpleGraph ι}
    (hG : G.Connected) {h : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ a, HasWeakGradient (h a) (g a) volume)
    (hpar : ∀ a b, (a = b ∨ G.Adj a b) →
      ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume, ∃ k : ℝ,
        ((1 / (s a).mass) • g a) p.1 - ((1 / (s b).mass) • g b) p.2 = k • (p.1 - p.2))
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (fun a => ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h a) ∈
      LinearMap.range (collisionInvariant s) := by
  set f : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun a =>
    ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ((1 / (s a).mass) • g a) with hf
  have hinc (a b : ι) (hab : a = b ∨ G.Adj a b) (v w : EuclideanSpace ℝ (Fin 3))
      (hvw : v ≠ w) : ∃ k : ℝ, f a v - f b w = k • (v - w) :=
    exists_smul_convolution_sub ((hh a).locallyIntegrable_gradient.smul (1 / (s a).mass))
      ((hh b).locallyIntegrable_gradient.smul (1 / (s b).mass)) (hpar a b hab)
      hψ.continuous hψc hvw
  have hsm (a : ι) : ContDiff ℝ 1 (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h a) :=
    hψc.contDiff_convolution_left (n := 1) _ (hψ.of_le (by exact_mod_cast le_top))
      (hh a).locallyIntegrable
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨p, c, hpc⟩ := exists_eq_add_smul_of_parallel_increments_family hrank hG
    (fun a v w => hinc a a (Or.inl rfl) v w) fun a b hab v w => hinc a b (Or.inr hab) v w
  refine ⟨(fun a => (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h a) 0, p, c / 2), ?_⟩
  funext a v
  have hgrad (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h a) v =
        (s a).mass • p + ((s a).mass * c) • v := by
    rw [(hh a).gradient_convolution hψ hψc]
    have h1 := congrArg (fun x => (s a).mass • x) (hpc a v)
    simp only [hf, convolution_smul, Pi.smul_apply, smul_smul, smul_add,
      mul_one_div_cancel (s a).mass_ne_zero, one_smul] at h1
    exact h1
  rw [eq_quadratic_of_gradient ((hsm a).differentiable one_ne_zero) hgrad v]
  simp only [collisionInvariant, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left]
  ring

/-- The quadratic form of the linearized collision operator vanishes for perturbations that are
equal to a collision invariant almost everywhere. -/
private lemma weakCollisionForm_self_eq_zero {h : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ a, HasWeakGradient (h a) (g a) volume)
    {x : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ}
    (hx : ∀ a, h a =ᵐ[volume] collisionInvariant s x a) : weakCollisionForm s κ M g g = 0 := by
  have hsm (a : ι) : ContDiff ℝ 1 (collisionInvariant s x a) := by
    have h1 : collisionInvariant s x a = fun v =>
        x.1 a + (s a).mass * (⟪x.2.1, v⟫_ℝ + x.2.2 * ‖v‖ ^ 2) := rfl
    rw [h1]
    exact contDiff_const.add (contDiff_const.mul
      ((contDiff_const.inner ℝ contDiff_id).add (contDiff_const.mul (contDiff_norm_sq ℝ))))
  rw [weakCollisionForm_congr_ae (G' := fun a => gradient (collisionInvariant s x a))
    (K' := fun a => gradient (collisionInvariant s x a))
    (fun a => (hh a).ae_eq (.of_contDiff (hsm a)) (hx a))
    fun a => (hh a).ae_eq (.of_contDiff (hsm a)) (hx a)]
  have hd (a b : ι) (v v' : EuclideanSpace ℝ (Fin 3)) :
      weakCollisionDifference (s a) (s b) (gradient (collisionInvariant s x a))
        (gradient (collisionInvariant s x b)) v v' = (2 * x.2.2) • (v - v') := by
    rw [weakCollisionDifference, gradient_collisionInvariant, gradient_collisionInvariant,
      smul_smul, smul_smul, one_div_mul_cancel (s a).mass_ne_zero,
      one_div_mul_cancel (s b).mass_ne_zero, one_smul, one_smul, add_sub_add_left_eq_sub,
      smul_sub]
  simp [weakCollisionForm, hd, landauTensor_apply_self]

/-- Let the interactions of the species, including those of each species with itself, form a
connected graph. Let the perturbations `h_a` have weak gradients `G_a` for which the integrals in
the quadratic form of the linearized collision operator converge. Then the form vanishes exactly if
the perturbations are equal to a collision invariant almost everywhere. -/
lemma weakCollisionForm_self_eq_zero_iff {G : SimpleGraph ι} (hG : G.Connected)
    (hκ : ∀ a b, 0 ≤ κ a b) (hκG : ∀ a b, (a = b ∨ G.Adj a b) → 0 < κ a b)
    (hM : ∀ a v, 0 < M a v) {h : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ a, HasWeakGradient (h a) (g a) volume)
    (hint : ∀ a b, Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      M a p.1 * M b p.2 * ⟪weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2,
        landauTensor (p.1 - p.2) (weakCollisionDifference (s a) (s b) (g a) (g b) p.1 p.2)⟫_ℝ) :
    weakCollisionForm s κ M g g = 0 ↔ ∃ x, ∀ a, h a =ᵐ[volume] collisionInvariant s x a := by
  refine ⟨fun h0 => ?_, fun ⟨x, hx⟩ => weakCollisionForm_self_eq_zero hh hx⟩
  -- The perturbations are limits of convolutions with smooth functions.
  let φ (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨1 / (n + 1), 2 / (n + 1), by positivity, by gcongr; norm_num⟩
  refine exists_collisionInvariant_of_tendsto (H := fun n a =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h a) (fun n => ?_) fun a => ?_
  · exact convolution_mem_range_collisionInvariant hG hh (fun a b hab =>
      ae_exists_eq_smul_of_weakCollisionForm_eq_zero hκ hM hint h0 (hκG a b hab))
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
  · refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_
      (.of_forall fun n => ?_) (hh a).locallyIntegrable
    · exact tendsto_const_div_atTop_nhds_zero_nat 2 |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp [φ]
    · simp only [φ]
      exact le_of_eq (by ring)

end Plasma
