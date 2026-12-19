/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.ClosedForm
public import Alpha.Plasma.Collisions.TrialFunctions
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Alpha.SpaceAndTime.Space.CrossProduct
import Alpha.KineticTheory.VelocityDistribution.RelativeEntropy
/-!

# The self-adjoint operator of the linearized Landau collisions

The linearized collisions as a self-adjoint operator on a Hilbert space.

## i. Overview

The linearized Landau operator for several species with Maxwellians `M_a` of a common temperature
and mean velocity acts on the perturbations `h_a` in `f_a = M_a (1 + h_a)`. Its weak form `Q(h, k)`
is defined for trial functions, which are continuously differentiable and have at most polynomial
growth. The form is symmetric and `-Q` is nonnegative. This alone does not determine a self-adjoint
operator. This module proves that the form is closable and constructs the operator.

The Hilbert space consists of the families of functions `h_a` with the norm `∑ ∫ M_a h_a² dv`. The
trial functions are dense in it. With the relative velocity `w = v - v'` and the Landau tensor
`U(w)` the form is a squared norm, `-Q(h, h) = ‖S h‖²`, where `S h` consists of the vector fields
`√(κ_ab M_a(v) M_b(v') |w| / 2) U(w) (∇h_a(v) / m_a - ∇h_b(v') / m_b)`
on the space of the pairs of velocities, one for each pair of species.

The form is closable if `S h_j → g` and `h_j → 0` imply `g = 0`. To show this, `S h_j` is tested
with smooth fields of compact support that vanish near the pairs of equal velocities. The
singularity of the Landau tensor is then excluded. An integration by parts removes the derivatives
from `h_j`, so that the integrals converge to zero. Almost all pairs of velocities are different,
and it follows that `g = 0`.

The closed form is represented by a self-adjoint nonnegative operator. Here it is called the
dissipation operator. It is the linearized collision operator with the opposite sign. A function is
in its domain if it is in the domain of the closed form and its form with the trial functions is
given by the inner product with an element of the Hilbert space. The collision invariants are in the
kernel.

It is not shown that the operator is given by the differential expression of the Landau operator for
smooth functions, that its kernel contains only the collision invariants, or that the operator is
the only self-adjoint extension. The collision coefficients `κ_ab` are constant.

## ii. Key results

- `Plasma.denseRange_trialEmbedding` : The trial functions are dense.
- `Plasma.inner_dissipationMap` : The form as an inner product of dissipation fields.
- `Plasma.graph_closedExtension_dissipationMap` : The form is closable.
- `Plasma.dissipationOperator` : The operator of the closed form.
- `Plasma.isSelfAdjoint_dissipationOperator` : The operator is self-adjoint.
- `Plasma.mem_graph_dissipationOperator_iff` : The domain of the operator.

## iii. Table of contents

- A. Weighted measures on the velocity space
- B. The Hilbert spaces
- C. The form as a squared norm
- D. The closure of the form
- E. The self-adjoint operator

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open KineticTheory KineticTheory.VelocityDistribution

open Filter InnerProductSpace MeasureTheory Topology
open scoped ContDiff ENNReal

/-!

## A. Weighted measures on the velocity space

-/

section Weight

variable {M M' : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The measure with the density `M` on the velocity space. -/
noncomputable def weightMeasure (M : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin 3)) := volume.withDensity fun v => ENNReal.ofReal (M v)

/-- Integrability for a weighted measure. -/
lemma integrable_weightMeasure_iff (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} :
    Integrable g (weightMeasure M) ↔ Integrable fun v => M v * g v := by
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hM _).le, smul_eq_mul]

/-- Integrals for a weighted measure. -/
lemma integral_weightMeasure (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ∫ v, g v ∂weightMeasure M = ∫ v, M v * g v := by
  rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hM _).le, smul_eq_mul]

/-- The weighted measure of an integrable density is finite. -/
lemma isFiniteMeasure_weightMeasure (hMi : Integrable M) : IsFiniteMeasure (weightMeasure M) :=
  isFiniteMeasure_withDensity_ofReal hMi.2

/-- An integral over two velocities with a continuous function of compact support is bounded by the
norm of the other factor, which depends on the first velocity only. -/
private lemma exists_integral_fst_mul_le (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (hMi : Integrable M) (hM' : ∀ v, 0 < M' v) (hMc' : Continuous M') (hMi' : Integrable M')
    {G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hG : Continuous G)
    (hGc : HasCompactSupport G) : ∃ C : ℝ, ∀ (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hh : MemLp h 2 (weightMeasure M)), |∫ p, h p.1 * G p| ≤ C * ‖hh.toLp h‖ := by
  have := isFiniteMeasure_weightMeasure hMi
  obtain ⟨D, hD⟩ := (hG.div ((hMc.comp continuous_fst).mul (hMc'.comp continuous_snd))
    fun p => (mul_pos (hM p.1) (hM' p.2)).ne').bounded_above_of_compact_support
      (by rw [div_eq_mul_inv]; exact hGc.mul_right)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hGb (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      |G p| ≤ D * (M p.1 * M' p.2) := by
    have h1 := hD p
    have h2 := mul_pos (hM p.1) (hM' p.2)
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, norm_div, Real.norm_eq_abs,
      abs_of_pos h2] at h1
    exact (div_le_iff₀ h2).mp h1
  let c := (memLp_const (μ := weightMeasure M) (p := 2) (1 : ℝ)).toLp
  refine ⟨D * (∫ v, M' v) * ‖c‖, fun h hh => ?_⟩
  have h1 : Integrable fun v => M v * |h v| := by
    have := (hh.integrable one_le_two).abs
    rwa [integrable_weightMeasure_iff hM hMc] at this
  have h2 : ∫ v, M v * |h v| ≤ ‖hh.toLp h‖ * ‖c‖ := by
    rw [← integral_weightMeasure hM hMc fun v => |h v|]
    have h3 : ∫ v, |h v| ∂weightMeasure M = ⟪hh.abs.toLp, c⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.abs.coeFn_toLp,
        (memLp_const (μ := weightMeasure M) (p := 2) (1 : ℝ)).coeFn_toLp] with v hv hv'
      rw [hv, hv']
      simp
    have h4 : ‖hh.abs.toLp‖ = ‖hh.toLp h‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      exact eLpNorm_norm h hh.aestronglyMeasurable
    rw [h3, ← h4]
    exact real_inner_le_norm _ _
  calc |∫ p, h p.1 * G p| ≤ ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        D * ((M p.1 * |h p.1|) * M' p.2) := by
        rw [Measure.volume_eq_prod, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((h1.mul_prod hMi').const_mul D) (.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |h p.1| * |G p| ≤ |h p.1| * (D * (M p.1 * M' p.2)) := by gcongr; exact hGb p
          _ = _ := by ring
    _ = D * ((∫ v, M v * |h v|) * ∫ v, M' v) := by
        rw [integral_const_mul, Measure.volume_eq_prod,
          integral_prod_mul (fun v => M v * |h v|) M']
    _ ≤ D * ((‖hh.toLp h‖ * ‖c‖) * ∫ v, M' v) := by
        gcongr
        exact integral_nonneg fun v => (hM' v).le
    _ = _ := by ring

/-- The components of the gradient of a function of the first velocity are directional derivatives
in the space of pairs of velocities. -/
private lemma fderiv_comp_fst_single {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hh : DifferentiableAt ℝ h p.1)
    (i : Fin 3) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1) p
      (EuclideanSpace.single i 1, 0) = gradient h p.1 i := by
  have h1 : ⟪gradient h p.1, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ h p.1 (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  refine (congrArg (fun L => L (EuclideanSpace.single i 1, 0))
    (hh.hasFDerivAt.comp p hasFDerivAt_fst).fderiv).trans (h1.symm.trans ?_)
  rw [EuclideanSpace.inner_single_right]
  simp

/-- The integral of the gradient of a function of the first velocity with a vector field of compact
support is bounded by the norm of the function. This follows by an integration by parts. -/
private lemma exists_integral_gradient_fst_le (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (hMi : Integrable M) (hM' : ∀ v, 0 < M' v) (hMc' : Continuous M') (hMi' : Integrable M')
    {Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ∃ C : ℝ, ∀ (h : EuclideanSpace ℝ (Fin 3) → ℝ) (_ : ContDiff ℝ 1 h)
      (hh : MemLp h 2 (weightMeasure M)), |∫ p, ⟪gradient h p.1, Ψ p⟫_ℝ| ≤ C * ‖hh.toLp h‖ := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hi (i : Fin 3) : ContDiff ℝ 1 fun p => Ψ p i := by fun_prop
  have hic (i : Fin 3) : HasCompactSupport fun p => Ψ p i :=
    hΨc.comp_left (g := fun w : EuclideanSpace ℝ (Fin 3) => w i) rfl
  have hd (i : Fin 3) : Continuous fun p => fderiv ℝ (fun p => Ψ p i) p (e i, 0) :=
    ((hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc (i : Fin 3) : HasCompactSupport fun p => fderiv ℝ (fun p => Ψ p i) p (e i, 0) :=
    (hic i).fderiv_apply (𝕜 := ℝ) _
  choose C hC using fun i => exists_integral_fst_mul_le hM hMc hMi hM' hMc' hMi' (hd i) (hdc i)
  refine ⟨∑ i, C i, fun h hh1 hh => ?_⟩
  have hf : ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1 :=
    hh1.comp contDiff_fst
  have h1 (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1) p (e i, 0) =
        gradient h p.1 i :=
    fderiv_comp_fst_single (hh1.differentiable one_ne_zero p.1) i
  have h4 (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ⟪gradient h p.1, Ψ p⟫_ℝ = ∑ i, fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1) p (e i, 0) *
          Ψ p i := by
    simp only [h1, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have h5 (i : Fin 3) : Integrable fun p => fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1) p (e i, 0) *
        Ψ p i :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hi i).continuous).integrable_of_hasCompactSupport (hic i).mul_left
  have h6 (i : Fin 3) : ∫ p, fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => h p.1) p (e i, 0) * Ψ p i =
        -∫ p, h p.1 * fderiv ℝ (fun p => Ψ p i) p (e i, 0) := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h5 i), neg_neg]
    · exact (hf.continuous.mul (hd i)).integrable_of_hasCompactSupport (hdc i).mul_left
    · exact (hf.continuous.mul (hi i).continuous).integrable_of_hasCompactSupport (hic i).mul_left
    · exact fun p _ => hf.differentiable one_ne_zero p
    · exact fun p _ => (hi i).differentiable one_ne_zero p
  simp only [h4]
  rw [integral_finsetSum _ fun i _ => h5 i, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [h6, abs_neg]
  exact hC i h hh

/-- The corresponding bound for a function of the second velocity. -/
private lemma exists_integral_gradient_snd_le (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (hMi : Integrable M) (hM' : ∀ v, 0 < M' v) (hMc' : Continuous M') (hMi' : Integrable M')
    {Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ∃ C : ℝ, ∀ (h : EuclideanSpace ℝ (Fin 3) → ℝ) (_ : ContDiff ℝ 1 h)
      (hh : MemLp h 2 (weightMeasure M)), |∫ p, ⟪gradient h p.2, Ψ p⟫_ℝ| ≤ C * ‖hh.toLp h‖ := by
  obtain ⟨C, hC⟩ := exists_integral_gradient_fst_le hM hMc hMi hM' hMc' hMi'
    (Ψ := fun p => Ψ p.swap) (hΨ.comp (contDiff_snd.prodMk contDiff_fst))
    (hΨc.comp_homeomorph (Homeomorph.prodComm _ _))
  refine ⟨C, fun h hh1 hh => ?_⟩
  rw [Measure.volume_eq_prod, ← integral_prod_swap, ← Measure.volume_eq_prod]
  exact hC h hh1 hh

end Weight

/-!

## B. The Hilbert spaces

-/

variable {ι : Type*} [Fintype ι] (s : ι → ChargedParticle) (κ : ι → ι → ℝ) (kB : BoltzmannConstant)
  {T : Temperature} (hT : 0 < (T : ℝ)) {n : ι → ℝ} (hn : ∀ a, 0 < n a)
  (u : EuclideanSpace ℝ (Fin 3))

/-- The Hilbert space of the perturbations `h_a` with the norm `∑ ∫ M_a h_a² dv`, where `M_a` are
Maxwellians of the densities `n_a`, the temperature `T` and the mean velocity `u`. -/
abbrev PerturbationSpace (s : ι → ChargedParticle) (kB : BoltzmannConstant) (T : Temperature)
    (n : ι → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Type _ :=
  PiLp 2 fun a => Lp ℝ 2 (weightMeasure (maxwellian (s a).mass kB T (n a) u))

/-- The Hilbert space of square integrable vector fields on pairs of velocities, one for each pair
of species. -/
abbrev PairFieldSpace (ι : Type*) : Type _ :=
  PiLp 2 fun _ : ι × ι => Lp (EuclideanSpace ℝ (Fin 3)) 2
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))

/-- The Maxwellian is a continuous function of the velocity. -/
private lemma continuous_maxwellian (a : ChargedParticle) (n : ℝ) : Continuous
    (maxwellian a.mass kB T n u) := by
  unfold maxwellian
  fun_prop

include hT in
/-- The Maxwellian is integrable. -/
private lemma integrable_maxwellian (a : ChargedParticle) (n : ℝ) :
    Integrable (maxwellian a.mass kB T n u) := by
  simpa using integrable_maxwellian_mul a kB n u hT (g := fun _ => 1) measurable_const (.const 1)

include hT in
/-- A trial function is square integrable with a Maxwellian weight. -/
lemma memLp_trialFunction (a : ChargedParticle) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : IsTrialFunction h) : MemLp h 2 (weightMeasure (maxwellian a.mass kB T n u)) := by
  rw [memLp_two_iff_integrable_sq hh.contDiff.continuous.aestronglyMeasurable,
    integrable_weightMeasure_iff (maxwellian_pos a.mass_pos kB hT hn)
        (continuous_maxwellian kB u a n)]
  simp only [sq]
  exact integrable_maxwellian_mul a kB n u hT (hh.mul hh).contDiff.continuous.measurable
    (hh.mul hh).growth

/-- The trial functions as elements of the Hilbert space. -/
noncomputable def trialEmbedding : trialSpace ι →ₗ[ℝ] PerturbationSpace s kB T n u where
  toFun h := WithLp.toLp 2 fun a => (memLp_trialFunction kB hT u (s a) (hn a) (h.2 a)).toLp (h.1 a)
  map_add' h k := PiLp.ext fun a => MemLp.toLp_add
    (memLp_trialFunction kB hT u (s a) (hn a) (h.2 a))
    (memLp_trialFunction kB hT u (s a) (hn a) (k.2 a))
  map_smul' c h := PiLp.ext fun a =>
    MemLp.toLp_const_smul c (memLp_trialFunction kB hT u (s a) (hn a) (h.2 a))

/-- The inner product of the Hilbert space is the pairing of the trial functions. -/
lemma inner_trialEmbedding (h k : trialSpace ι) :
    ⟪trialEmbedding s kB hT hn u h, trialEmbedding s kB hT hn u k⟫_ℝ =
      velocityPairing s kB hT n u h k := by
  rw [PiLp.inner_apply, velocityPairing_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_weightMeasure (maxwellian_pos (s a).mass_pos kB hT (hn a))
    (continuous_maxwellian kB u (s a) (n a)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_trialFunction kB hT u (s a) (hn a) (h.2 a)).coeFn_toLp,
    (memLp_trialFunction kB hT u (s a) (hn a) (k.2 a)).coeFn_toLp] with v hv hv'
  change ⟪(memLp_trialFunction kB hT u (s a) (hn a) (h.2 a)).toLp _ v,
    (memLp_trialFunction kB hT u (s a) (hn a) (k.2 a)).toLp _ v⟫_ℝ = _
  rw [hv, hv']
  simp [mul_comm]

/-- A continuously differentiable function of compact support is a trial function. -/
private lemma isTrialFunction_of_hasCompactSupport {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) : IsTrialFunction h where
  contDiff := hh
  growth := by
    obtain ⟨C, hC⟩ := hh.continuous.bounded_above_of_compact_support hc
    exact ⟨0, C, (norm_nonneg _).trans (hC 0), fun v => by simpa using hC v⟩
  gradient_growth := by
    obtain ⟨C, hC⟩ := (hh.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hc.fderiv (𝕜 := ℝ))
    refine ⟨0, C, (norm_nonneg _).trans (hC 0), fun v => ?_⟩
    simpa [gradient] using hC v

/-- The trial functions are dense in the Hilbert space. -/
lemma denseRange_trialEmbedding : DenseRange (trialEmbedding s kB hT hn u) := by
  classical
  have h0 : Dense ((LinearMap.range (trialEmbedding s kB hT hn u) :
      Submodule ℝ (PerturbationSpace s kB T n u)) : Set (PerturbationSpace s kB T n u)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro f hf
    refine PiLp.ext fun a => ?_
    have := isFiniteMeasure_weightMeasure (integrable_maxwellian kB hT u (s a) (n a))
    refine Lp.ext ?_
    have h1 : ∀ᵐ v ∂weightMeasure (maxwellian (s a).mass kB T (n a) u), f a v = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp (f a)).integrable one_le_two).locallyIntegrable fun g hg hgc => ?_
      have hg' := isTrialFunction_of_hasCompactSupport (hg.of_le (by exact_mod_cast le_top)) hgc
      let h : trialSpace ι := ⟨Pi.single a g, fun b => by
        rcases eq_or_ne b a with rfl | hb
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hb]
          exact IsTrialFunction.const 0⟩
      have h2 := (Submodule.mem_orthogonal _ _).mp hf _ ⟨h, rfl⟩
      rw [PiLp.inner_apply, Finset.sum_eq_single a] at h2
      · rw [← h2, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_trialFunction kB hT u (s a) (hn a) (h.2 a)).coeFn_toLp] with v hv
        change _ = ⟪(memLp_trialFunction kB hT u (s a) (hn a) (h.2 a)).toLp _ v, f a v⟫_ℝ
        rw [hv]
        simp [h, mul_comm]
      · intro b _ hb
        have h3 : trialEmbedding s kB hT hn u h b = 0 := by
          change (memLp_trialFunction kB hT u (s b) (hn b) (h.2 b)).toLp _ = 0
          refine (MemLp.toLp_congr _ MemLp.zero (.of_forall fun v => ?_)).trans (MemLp.toLp_zero _)
          simp only [h, Pi.single_eq_of_ne hb]
        rw [h3, inner_zero_left]
      · exact fun h => absurd (Finset.mem_univ a) h
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (weightMeasure (maxwellian (s a).mass kB T (n a) u))]
      with v hv hv'
    exact hv.trans hv'.symm
  exact h0

/-!

## C. The form as a squared norm

-/

/-- The product of two values of the Landau tensor. -/
private lemma norm_mul_inner_landauTensor (g x y : EuclideanSpace ℝ (Fin 3)) :
    ‖g‖ * ⟪landauTensor g x, landauTensor g y⟫_ℝ = ⟪x, landauTensor g y⟫_ℝ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hg' : ‖g‖ ≠ 0 := by simpa using hg
  rw [inner_landauTensor_left, landauTensor_apply g (landauTensor g y), inner_self_landauTensor,
    zero_div, zero_smul, sub_zero, real_inner_smul_right, mul_inv_cancel_left₀ hg']

/-- The vector field `√(κ_ab M_a(v) M_b(v') |w| / 2) U(w) (∇h_a(v) / m_a - ∇h_b(v') / m_b)` with
`w = v - v'` and the Landau tensor `U`. Its squared norm is the density of the dissipation. -/
noncomputable def dissipationField (h : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (n : ι → ℝ) (c : ι × ι)
    (T : Temperature) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (√(κ c.1 c.2 / 2) * √(maxwellian (s c.1).mass kB T (n c.1) u p.1 *
    maxwellian (s c.2).mass kB T (n c.2) u p.2 * ‖p.1 - p.2‖)) •
      landauTensor (p.1 - p.2) (collisionDifference (s c.1) (s c.2) (h c.1) (h c.2) p.1 p.2)

variable {κ} (hκ : ∀ a b, 0 ≤ κ a b)

omit [Fintype ι] in
include hT hn hκ in
/-- The inner product of two dissipation fields. -/
private lemma inner_dissipationField (h k : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (c : ι × ι)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ⟪dissipationField s κ kB u h n c T p, dissipationField s κ kB u k n c T p⟫_ℝ =
      κ c.1 c.2 / 2 * (maxwellian (s c.1).mass kB T (n c.1) u p.1 *
        maxwellian (s c.2).mass kB T (n c.2) u p.2 *
          ⟪collisionDifference (s c.1) (s c.2) (h c.1) (h c.2) p.1 p.2, landauTensor (p.1 - p.2)
            (collisionDifference (s c.1) (s c.2) (k c.1) (k c.2) p.1 p.2)⟫_ℝ) := by
  have h1 := maxwellian_pos (s c.1).mass_pos kB (u := u) hT (hn c.1) p.1
  have h2 := maxwellian_pos (s c.2).mass_pos kB (u := u) hT (hn c.2) p.2
  have h3 := hκ c.1 c.2
  rw [dissipationField, dissipationField, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
    ← norm_mul_inner_landauTensor (p.1 - p.2) (collisionDifference _ _ (h c.1) _ _ _)]
  ring

omit [Fintype ι] in
include hT hn hκ in
/-- The dissipation field of a family of trial functions is square integrable. -/
lemma memLp_dissipationField (h : trialSpace ι) (c : ι × ι) :
    MemLp (dissipationField s κ kB u h.1 n c T) 2 volume := by
  have hm : Measurable (dissipationField s κ kB u h.1 n c T) := by
    have h3 := measurable_collisionDifference (s c.1) (s c.2) (h.2 c.1) (h.2 c.2)
    have h4 : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        landauTensor (p.1 - p.2)
          (collisionDifference (s c.1) (s c.2) (h.1 c.1) (h.1 c.2) p.1 p.2) := by
      simp only [landauTensor_apply]
      fun_prop
    have h1 := (continuous_maxwellian kB u (T := T) (s c.1) (n c.1)).measurable
    have h2 := (continuous_maxwellian kB u (T := T) (s c.2) (n c.2)).measurable
    exact (((((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul
      (measurable_fst.sub measurable_snd).norm).sqrt).const_mul _).smul h4
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [← real_inner_self_eq_norm_sq, inner_dissipationField s kB hT hn u hκ]
  exact (integrable_collision_integrand _ _ kB _ _ u hT (h.2 _) (h.2 _) (h.2 _) (h.2 _)).const_mul _

/-- The map from the trial functions to the dissipation fields. -/
noncomputable def dissipationMap : trialSpace ι →ₗ[ℝ] PairFieldSpace ι where
  toFun h := WithLp.toLp 2 fun c => (memLp_dissipationField s kB hT hn u hκ h c).toLp _
  map_add' h k := PiLp.ext fun c => by
    refine Eq.trans ?_ (MemLp.toLp_add (memLp_dissipationField s kB hT hn u hκ h c)
      (memLp_dissipationField s kB hT hn u hκ k c))
    refine MemLp.toLp_congr (memLp_dissipationField s kB hT hn u hκ (h + k) c)
      ((memLp_dissipationField s kB hT hn u hκ h c).add
        (memLp_dissipationField s kB hT hn u hκ k c)) (.of_forall fun p => ?_)
    have h1 (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : gradient ((h + k).1 a) v =
      gradient (h.1 a) v + gradient (k.1 a) v := (h.2 a).gradient_add (k.2 a) v
    have h2 : collisionDifference (s c.1) (s c.2) ((h + k).1 c.1) ((h + k).1 c.2) p.1 p.2 =
        collisionDifference (s c.1) (s c.2) (h.1 c.1) (h.1 c.2) p.1 p.2 +
          collisionDifference (s c.1) (s c.2) (k.1 c.1) (k.1 c.2) p.1 p.2 := by
      simp only [collisionDifference, h1]
      module
    rw [Pi.add_apply, dissipationField, h2, map_add, smul_add]
    rfl
  map_smul' c h := PiLp.ext fun d => by
    refine Eq.trans ?_ (MemLp.toLp_const_smul c (memLp_dissipationField s kB hT hn u hκ h d))
    refine MemLp.toLp_congr (memLp_dissipationField s kB hT hn u hκ (c • h) d)
      ((memLp_dissipationField s kB hT hn u hκ h d).const_smul c) (.of_forall fun p => ?_)
    have h1 (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : gradient ((c • h).1 a) v =
      c • gradient (h.1 a) v := (h.2 a).gradient_const_mul c v
    have h2 : collisionDifference (s d.1) (s d.2) ((c • h).1 d.1) ((c • h).1 d.2) p.1 p.2 =
        c • collisionDifference (s d.1) (s d.2) (h.1 d.1) (h.1 d.2) p.1 p.2 := by
      simp only [collisionDifference, h1]
      module
    rw [Pi.smul_apply, dissipationField, h2, map_smul, smul_comm]
    rfl

/-- The inner product of the dissipation fields is the form of the linearized operator with the
opposite sign. -/
lemma inner_dissipationMap (h k : trialSpace ι) :
    ⟪dissipationMap s kB hT hn u hκ h, dissipationMap s kB hT hn u hκ k⟫_ℝ =
      -collisionForm s κ kB hT n u h k := by
  rw [PiLp.inner_apply, collisionForm_apply, linearizedCollisionForm, Fintype.sum_prod_type,
    neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ⟪dissipationMap s kB hT hn u hκ h (a, b), dissipationMap s kB hT hn u hκ k (a, b)⟫_ℝ =
      ∫ p, ⟪dissipationField s κ kB u h.1 n (a, b) T p,
        dissipationField s κ kB u k.1 n (a, b) T p⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_dissipationField s kB hT hn u hκ h (a, b)).coeFn_toLp,
      (memLp_dissipationField s kB hT hn u hκ k (a, b)).coeFn_toLp] with p hp hp'
    change ⟪(memLp_dissipationField s kB hT hn u hκ h (a, b)).toLp _ p,
      (memLp_dissipationField s kB hT hn u hκ k (a, b)).toLp _ p⟫_ℝ = _
    rw [hp, hp']
  rw [h1]
  simp only [inner_dissipationField s kB hT hn u hκ]
  rw [integral_const_mul]
  ring

/-!

## D. The closure of the form

-/

/-- The test field `η √(κ_ab M_a M_b |w| / 2) U(w) e` is continuously differentiable if the support
of `η` does not contain pairs of equal velocities. -/
private lemma contDiff_testField (a b : ChargedParticle) {n n' : ℝ} (hT : 0 < (T : ℝ)) (hn : 0 < n)
    (hn' : 0 < n') (K : ℝ) (e : EuclideanSpace ℝ (Fin 3))
    {η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ {p | p.1 ≠ p.2}) :
    ContDiff ℝ 1 fun p =>
        (η p * (K * √(maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
      ‖p.1 - p.2‖))) • landauTensor (p.1 - p.2) e := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hM (a : ChargedParticle) (n : ℝ) : ContDiff ℝ 1 fun v => maxwellian a.mass kB T n u v := by
    unfold maxwellian
    exact contDiff_const.mul
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _).neg.exp)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport η
  · have hw : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (hηs hp)
    have hwn : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hd : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      p.1 - p.2) p := contDiffAt_fst.sub contDiffAt_snd
    have hN := hd.norm ℝ hw
    have hMM : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 * ‖p.1 - p.2‖) p :=
      (((hM a n).contDiffAt.comp p contDiffAt_fst).mul
        ((hM b n').contDiffAt.comp p contDiffAt_snd)).mul hN
    have h0 : maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 * ‖p.1 - p.2‖ ≠ 0 :=
      mul_ne_zero
          (mul_pos (maxwellian_pos a.mass_pos kB hT hn _)
              (maxwellian_pos b.mass_pos kB hT hn' _)).ne' hwn
    refine (hη1.contDiffAt.mul (contDiffAt_const.mul (hMM.sqrt h0))).smul ?_
    simp only [landauTensor_apply]
    exact (hN.inv hwn).smul (contDiffAt_const.sub
      (((hd.inner ℝ contDiffAt_const).div (hN.pow 2) (pow_ne_zero 2 hwn)).smul hd))
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_mul, zero_smul]

/-- The inner product of a dissipation field with a test field of compact support that vanishes near
pairs of equal velocities is bounded by the norm of the perturbation. -/
private lemma exists_integral_dissipationField_le (c : ι × ι) (e : EuclideanSpace ℝ (Fin 3))
    {η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ {p | p.1 ≠ p.2}) :
    ∃ C : ℝ, ∀ h : trialSpace ι, |∫ p, ⟪dissipationField s κ kB u h.1 n c T p, η p • e⟫_ℝ| ≤
      C * ‖trialEmbedding s kB hT hn u h‖ := by
  set Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => (η p * (√(κ c.1 c.2 / 2) * √(maxwellian (s c.1).mass kB T (n c.1) u p.1 *
      maxwellian (s c.2).mass kB T (n c.2) u p.2 * ‖p.1 - p.2‖))) • landauTensor (p.1 - p.2) e with
          hΨdef
  have hΨ : ContDiff ℝ 1 Ψ :=
    contDiff_testField kB u (s c.1) (s c.2) hT (hn c.1) (hn c.2) _ e hη hηs
  have hΨc : HasCompactSupport Ψ := hηc.mul_right.smul_right
  have hp (i : ι) := maxwellian_pos (s i).mass_pos kB (u := u) hT (hn i)
  have hc (i : ι) := continuous_maxwellian kB u (T := T) (s i) (n i)
  have hi (i : ι) := integrable_maxwellian kB hT u (s i) (n i)
  obtain ⟨C₁, h₁⟩ := exists_integral_gradient_fst_le (hp c.1) (hc c.1) (hi c.1) (hp c.2) (hc c.2)
    (hi c.2) hΨ hΨc
  obtain ⟨C₂, h₂⟩ := exists_integral_gradient_snd_le (hp c.2) (hc c.2) (hi c.2) (hp c.1) (hc c.1)
    (hi c.1) hΨ hΨc
  refine ⟨|1 / (s c.1).mass| * |C₁| + |1 / (s c.2).mass| * |C₂|, fun h => ?_⟩
  have h3 (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ⟪dissipationField s κ kB u h.1 n c T p, η p • e⟫_ℝ =
        1 / (s c.1).mass * ⟪gradient (h.1 c.1) p.1, Ψ p⟫_ℝ -
          1 / (s c.2).mass * ⟪gradient (h.1 c.2) p.2, Ψ p⟫_ℝ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_sub_left]
    change _ = ⟪collisionDifference (s c.1) (s c.2) (h.1 c.1) (h.1 c.2) p.1 p.2, Ψ p⟫_ℝ
    rw [dissipationField, hΨdef]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_landauTensor_left]
    ring
  have hg (i : ι) := (h.2 i).contDiff.continuous_gradient one_ne_zero
  have h4 : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪gradient (h.1 c.1) p.1, Ψ p⟫_ℝ :=
    (((hg c.1).comp continuous_fst).inner hΨ.continuous).integrable_of_hasCompactSupport
      (hΨc.mono fun p hp h0 => hp (by simp [h0]))
  have h5 : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ⟪gradient (h.1 c.2) p.2, Ψ p⟫_ℝ :=
    (((hg c.2).comp continuous_snd).inner hΨ.continuous).integrable_of_hasCompactSupport
      (hΨc.mono fun p hp h0 => hp (by simp [h0]))
  simp only [h3]
  rw [integral_sub (h4.const_mul _) (h5.const_mul _), integral_const_mul, integral_const_mul]
  have hN (i : ι) : ‖(memLp_trialFunction kB hT u (s i) (hn i) (h.2 i)).toLp (h.1 i)‖ ≤
      ‖trialEmbedding s kB hT hn u h‖ := PiLp.norm_apply_le (trialEmbedding s kB hT hn u h) i
  have h6 := (h₁ _ (h.2 c.1).contDiff
    (memLp_trialFunction kB hT u (s c.1) (hn c.1) (h.2 c.1))).trans
    (mul_le_mul (le_abs_self C₁) (hN c.1) (norm_nonneg _) (abs_nonneg _))
  have h7 := (h₂ _ (h.2 c.2).contDiff
    (memLp_trialFunction kB hT u (s c.2) (hn c.2) (h.2 c.2))).trans
    (mul_le_mul (le_abs_self C₂) (hN c.2) (norm_nonneg _) (abs_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  gcongr

/-- Almost all pairs of velocities are different. -/
private lemma ae_fst_ne_snd' :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
    p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  refine .of_forall fun v => ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with w hw
  exact fun h => hw h.symm

/-- The form of the linearized collision operator is closable. A sequence of trial functions that
converges to zero in the Hilbert space, and whose dissipation fields converge, has dissipation
fields that converge to zero. -/
lemma graph_closedExtension_dissipationMap :
    (closedExtension (trialEmbedding s kB hT hn u) (dissipationMap s kB hT hn u hκ)).graph =
      (LinearMap.range ((trialEmbedding s kB hT hn u).prod
        (dissipationMap s kB hT hn u hκ))).topologicalClosure := by
  classical
  refine graph_closedExtension fun g hg => PiLp.ext fun c => Lp.ext ?_
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.1 ≠ p.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  have hli : LocallyIntegrable (g c) volume := (Lp.memLp (g c)).locallyIntegrable one_le_two
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hli.locallyIntegrableOn _) fun η hη hηc hηs => ?_
  · filter_upwards [h1, ae_fst_ne_snd', Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (volume :
      Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))] with p hp hp' h0
    exact (hp hp').trans h0.symm
  · have hint : Integrable fun p => η p • g c p := hli.integrable_smul_left_of_hasCompactSupport
      hη.continuous hηc
    refine ext_inner_left ℝ fun e => ?_
    rw [inner_zero_right, ← integral_inner hint]
    have hm : MemLp (fun p => η p • e) 2 (volume :
        Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
      (hη.continuous.smul continuous_const).memLp_of_hasCompactSupport hηc.smul_right
    have hs (f : PairFieldSpace ι) : ⟪f, PiLp.single 2 c hm.toLp⟫_ℝ = ∫ p, ⟪f c p, η p • e⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single c]
      · rw [PiLp.single_eq_same, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp] with p hp
        rw [hp]
      · intro d _ hd
        rw [PiLp.single_eq_of_ne _ hd, inner_zero_right]
      · exact fun h => absurd (Finset.mem_univ c) h
    obtain ⟨C, hC⟩ := exists_integral_dissipationField_le s kB hT hn u (κ := κ) c e hη hηc hηs
    have h2 := hg (PiLp.single 2 c hm.toLp) ⟨C, fun h => ?_⟩
    · rw [hs] at h2
      rw [← h2]
      refine integral_congr_ae (.of_forall fun p => ?_)
      change ⟪e, η p • g c p⟫_ℝ = ⟪g c p, η p • e⟫_ℝ
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    · rw [hs]
      refine le_of_eq_of_le ?_ (hC h)
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(memLp_dissipationField s kB hT hn u hκ h c).coeFn_toLp] with p hp
      change ⟪(memLp_dissipationField s kB hT hn u hκ h c).toLp _ p, _⟫_ℝ = _
      rw [hp]

/-!

## E. The self-adjoint operator

-/

/-- The dissipation map on the domain of the closed form. The closed form is
`⟪S h, S k⟫` with this map `S`. -/
noncomputable def closedDissipationMap : PerturbationSpace s kB T n u →ₗ.[ℝ] PairFieldSpace ι :=
  closedExtension (trialEmbedding s kB hT hn u) (dissipationMap s kB hT hn u hκ)

/-- The operator of the closed form of the dissipation. It is the linearized collision operator for
the perturbations `h_a`, with the opposite sign. -/
noncomputable def dissipationOperator :
    PerturbationSpace s kB T n u →ₗ.[ℝ] PerturbationSpace s kB T n u :=
  (closedDissipationMap s kB hT hn u hκ).adjointComp

/-- The closed form extends the form of the linearized collision operator for trial functions. -/
lemma mem_graph_closedDissipationMap (h : trialSpace ι) :
    (trialEmbedding s kB hT hn u h, dissipationMap s kB hT hn u hκ h) ∈
      (closedDissipationMap s kB hT hn u hκ).graph :=
  mem_graph_closedExtension (graph_closedExtension_dissipationMap s kB hT hn u hκ) h

/-- The closed dissipation map is closed. -/
lemma isClosed_closedDissipationMap : (closedDissipationMap s kB hT hn u hκ).IsClosed :=
  isClosed_closedExtension (graph_closedExtension_dissipationMap s kB hT hn u hκ)

/-- The domain of the closed form is dense. -/
lemma dense_domain_closedDissipationMap :
    Dense ((closedDissipationMap s kB hT hn u hκ).domain : Set (PerturbationSpace s kB T n u)) :=
  dense_domain_closedExtension (graph_closedExtension_dissipationMap s kB hT hn u hκ)
    (denseRange_trialEmbedding s kB hT hn u)

/-- The operator that is defined by the closed form of the linearized collision operator is
self-adjoint. -/
lemma isSelfAdjoint_dissipationOperator : IsSelfAdjoint (dissipationOperator s kB hT hn u hκ) :=
  LinearPMap.isSelfAdjoint_adjointComp _ (isClosed_closedDissipationMap s kB hT hn u hκ)
    (dense_domain_closedDissipationMap s kB hT hn u hκ)

/-- The operator is nonnegative. -/
lemma dissipationOperator_nonneg (h : (dissipationOperator s kB hT hn u hκ).domain) :
    0 ≤ ⟪dissipationOperator s kB hT hn u hκ h, (h : PerturbationSpace s kB T n u)⟫_ℝ :=
  LinearPMap.re_inner_adjointComp_nonneg (dense_domain_closedDissipationMap s kB hT hn u hκ) h

/-- A vector `h` is in the domain of the operator with the value `f` exactly if it is in the domain
of the closed form and the value of the form with every trial function `k` is `⟪f, k⟫`. -/
lemma mem_graph_dissipationOperator_iff {h f : PerturbationSpace s kB T n u} :
    (h, f) ∈ (dissipationOperator s kB hT hn u hκ).graph ↔
      ∃ D, (h, D) ∈ (closedDissipationMap s kB hT hn u hκ).graph ∧
        ∀ k, ⟪D, dissipationMap s kB hT hn u hκ k⟫_ℝ = ⟪f, trialEmbedding s kB hT hn u k⟫_ℝ :=
  mem_graph_adjointComp_closedExtension_iff
    (graph_closedExtension_dissipationMap s kB hT hn u hκ) (denseRange_trialEmbedding s kB hT hn u)

/-- If the collision form of a trial function `h` is represented by a vector `-f` of the Hilbert
space, then `h` is in the domain of the operator and has the value `f`. -/
lemma mem_graph_dissipationOperator {h : trialSpace ι} {f : PerturbationSpace s kB T n u}
    (hf : ∀ k, collisionForm s κ kB hT n u h k = -⟪f, trialEmbedding s kB hT hn u k⟫_ℝ) :
    (trialEmbedding s kB hT hn u h, f) ∈ (dissipationOperator s kB hT hn u hκ).graph :=
  mem_graph_adjointComp_of_forall (graph_closedExtension_dissipationMap s kB hT hn u hκ)
    (denseRange_trialEmbedding s kB hT hn u)
    fun k => by rw [inner_dissipationMap, hf, neg_neg]

/-- The collision invariants are in the kernel of the operator. -/
lemma dissipationOperator_invariant {h : trialSpace ι} (hh : h ∈ invariantSpace s) :
    (trialEmbedding s kB hT hn u h, (0 : PerturbationSpace s kB T n u)) ∈
      (dissipationOperator s kB hT hn u hκ).graph :=
  mem_graph_dissipationOperator s kB hT hn u hκ fun k => by
    rw [collisionForm_comm, collisionForm_invariant s κ kB hT n u hh, inner_zero_left, neg_zero]

/-- The kernel of the operator consists of the vectors in the domain of the closed form without
dissipation. -/
lemma mem_ker_dissipationOperator_iff {h : PerturbationSpace s kB T n u} :
    (h, (0 : PerturbationSpace s kB T n u)) ∈ (dissipationOperator s kB hT hn u hκ).graph ↔
      (h, (0 : PairFieldSpace ι)) ∈ (closedDissipationMap s kB hT hn u hκ).graph :=
  LinearPMap.mem_graph_adjointComp_zero_iff (dense_domain_closedDissipationMap s kB hT hn u hκ)

/-- For every `f` the equation `h - C h = f` with the linearized collision operator `C` has a
solution `h` in the domain of the operator. -/
lemma exists_add_dissipationOperator_eq (f : PerturbationSpace s kB T n u) :
    ∃ h : (dissipationOperator s kB hT hn u hκ).domain,
      (h : PerturbationSpace s kB T n u) + dissipationOperator s kB hT hn u hκ h = f :=
  LinearPMap.surjective_add_adjointComp _ (isClosed_closedDissipationMap s kB hT hn u hκ)
    (dense_domain_closedDissipationMap s kB hT hn u hκ) f

end Plasma
