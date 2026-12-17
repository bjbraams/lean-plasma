/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import Plasma.Species.Basic
public import Plasma.VectorCalculus.BoxIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Energy and Casimir functionals at a stationary state

A conserved functional that measures the distance to a stationary state.

## i. Overview

In a collisionless plasma the energy and the integrals of functions of the distribution function are
conserved. A stationary state in which the distribution function `f₀ = G(ε)` is a decreasing
function of the particle energy `ε = m v² / 2 + q φ` is a critical point of the sum of the energy
and one of these Casimir integrals. The density `c` of the Casimir integral satisfies
`c'(f₀) = -ε` and therefore `c''(f₀) = -1 / G'(ε) > 0`. The second variation is

`∫∫ g² / |G'(ε)| dx dv + ε₀ ∫ |∇χ|² dx`,

where `g` is the perturbation of the distribution function and `χ` that of the potential. It is
positive, which is the formal stability of the stationary state.

The plasma has periods `L j` along the axes. The potential in `ε` is the sum of the potential `φ` of
the plasma and a prescribed potential `φe` of external charges, which can include a background. With
both potentials zero the stationary state is uniform. The perturbation is continuous and vanishes
for speeds above some bound, and only the difference of the functional from its value in the
stationary state is used, so that all integrals are finite.

## ii. Key results

- `Plasma.casimirDensity` : The density of the Casimir integral.
- `Plasma.hasDerivAt_casimirDensity` : The first derivative of the density.
- `Plasma.hasDerivAt_inverse_distribution` : The second derivative of the density.
- `Plasma.energyCasimir_variations` : The first and the second variation.
- `Plasma.secondVariation_pos` : The second variation is positive.

## iii. Table of contents

- A. The density of the Casimir integral
- B. Derivatives of integrals along a line
- C. The field energy
- D. The variations

## iv. References

* D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein, Nonlinear stability of fluid and plasma
  equilibria, Physics Reports 123, 1 (1985). [ref: holm_marsden_ratiu_weinstein_1985]
-/

@[expose] public section

namespace Plasma

open Space MeasureTheory Electromagnetism Filter Topology InnerProductSpace Set

/-!

## A. The density of the Casimir integral

-/

/-- The function `c` with `c' = -G⁻¹` for an injective function `G`, with the value zero
at `G 0`. -/
noncomputable def casimirDensity (G : ℝ → ℝ) (f : ℝ) : ℝ :=
  -∫ y in G 0..f, Function.invFun G y

variable {G G' : ℝ → ℝ}

/-- A function with a negative derivative is strictly decreasing. -/
private lemma strictAnti_of_deriv_neg' (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0) :
    StrictAnti G :=
  strictAnti_of_deriv_neg fun e => (hG e).deriv ▸ hG' e

/-- A function with a negative derivative has all values close to one of its values. -/
private lemma range_mem_nhds (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0) (e : ℝ) :
    range G ∈ 𝓝 (G e) := by
  have hanti := strictAnti_of_deriv_neg' hG hG'
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun e => (hG e).continuousAt
  have h := intermediate_value_Icc' (by linarith : e - 1 ≤ e + 1) hcont.continuousOn
  exact mem_of_superset (Icc_mem_nhds (hanti (by linarith)) (hanti (by linarith)))
    (h.trans (image_subset_range _ _))

/-- The derivative of the inverse of a distribution function of the energy. Since `c' = -G⁻¹`, the
second derivative of the density `c` of the Casimir integral at `G e` is `-1 / G' e`. -/
lemma hasDerivAt_inverse_distribution (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0)
    (e : ℝ) : HasDerivAt (Function.invFun G) (G' e)⁻¹ (G e) := by
  have hanti := strictAnti_of_deriv_neg' hG hG'
  have hinv := Function.leftInverse_invFun hanti.injective
  have hcont : ContinuousAt (Function.invFun G) (G e) := by
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have h1 := Ioo_mem_nhds (hanti (by linarith : e < e + δ)) (hanti (by linarith : e - δ < e))
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem h1 (range_mem_nhds hG hG' e))
    refine ⟨η, hη, fun y hy => ?_⟩
    obtain ⟨hy1, x, rfl⟩ := hsub hy
    rw [hinv, hinv, Real.dist_eq, abs_lt]
    have h2 := hanti.lt_iff_gt.mp hy1.1
    have h3 := hanti.lt_iff_gt.mp hy1.2
    constructor <;> linarith
  refine HasDerivAt.of_local_left_inverse hcont (by rw [hinv]; exact hG e) (hG' e).ne ?_
  filter_upwards [range_mem_nhds hG hG' e] with y hy
  exact Function.invFun_eq hy

/-- The inverse of a function with a negative derivative is continuous on the range of the function.
-/
private lemma continuousOn_invFun (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0) :
    ContinuousOn (Function.invFun G) (range G) := by
  rintro _ ⟨e, rfl⟩
  exact (hasDerivAt_inverse_distribution hG hG' e).continuousAt.continuousWithinAt

/-- The derivative of the density of the Casimir integral at `G e` is `-e`. -/
lemma hasDerivAt_casimirDensity (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0) (e : ℝ) :
    HasDerivAt (casimirDensity G) (-e) (G e) := by
  have hanti := strictAnti_of_deriv_neg' hG hG'
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun e => (hG e).continuousAt
  have hc := continuousOn_invFun hG hG'
  have hord : (range G).OrdConnected := (isPreconnected_range hcont).ordConnected
  have hopen : IsOpen (range G) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨e, rfl⟩
    exact range_mem_nhds hG hG' e)
  have hi : IntervalIntegrable (Function.invFun G) volume (G 0) (G e) :=
    (hc.mono (hord.uIcc_subset ⟨0, rfl⟩ ⟨e, rfl⟩)).intervalIntegrable
  have h := (intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter hopen _ ⟨e, rfl⟩)
    (hasDerivAt_inverse_distribution hG hG' e).continuousAt).fun_neg
  rwa [Function.leftInverse_invFun hanti.injective e] at h

/-!

## B. Derivatives of integrals along a line

-/

/-- If the continuous function `f₀` has values in an open set `U`, then `f₀ + s g` has values in `U`
on a compact set for small `s`. -/
private lemma eventually_forall_add_mul_mem {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f₀ g : X → ℝ} (hf₀ : Continuous f₀) (hg : Continuous g) {U : Set ℝ}
    (hU : IsOpen U) (hfU : ∀ x, f₀ x ∈ U) : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ K, f₀ x + s * g x ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have hline : Continuous fun p : ℝ × X => f₀ p.2 + p.1 * g p.2 := by fun_prop
  refine hline.continuousAt.eventually_mem (hU.mem_nhds ?_)
  simpa using hfU x

/-- Differentiation of `∫ c (f₀ + s g) h` over a compact set with respect to `s`. The values of `f₀`
are in an open set where `c` is continuously differentiable. -/
private lemma hasDerivAt_integral_line {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}
    (hK : IsCompact K) {f₀ g h : X → ℝ} (hf₀ : Continuous f₀) (hg : Continuous g)
    (hh : Continuous h) {U : Set ℝ} (hU : IsOpen U) (hfU : ∀ x, f₀ x ∈ U) {c c' : ℝ → ℝ}
    (hc : ∀ y ∈ U, HasDerivAt c (c' y) y) (hc' : ContinuousOn c' U) :
    ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun s => ∫ x in K, c (f₀ x + s * g x) * h x ∂μ)
      (∫ x in K, c' (f₀ x + s * g x) * (g x * h x) ∂μ) s := by
  have hline : Continuous fun p : ℝ × X => f₀ p.2 + p.1 * g p.2 := by fun_prop
  have hev := eventually_forall_add_mul_mem hK hf₀ hg hU hfU
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hcU : ContinuousOn c U := fun y hy => (hc y hy).continuousAt.continuousWithinAt
  have hcontc (s : ℝ) (hs : s ∈ Metric.ball 0 δ) :
      ContinuousOn (fun x => c (f₀ x + s * g x) * h x) K :=
    (hcU.comp (by fun_prop) (hball s hs)).mul hh.continuousOn
  have hcontc' (s : ℝ) (hs : s ∈ Metric.ball 0 δ) :
      ContinuousOn (fun x => c' (f₀ x + s * g x) * (g x * h x)) K :=
    (hc'.comp (by fun_prop) (hball s hs)).mul (hg.mul hh).continuousOn
  have hsub : Metric.closedBall (0 : ℝ) (δ / 2) ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod hK).exists_bound_of_continuousOn
    (f := fun p : ℝ × X => c' (f₀ p.2 + p.1 * g p.2) * (g p.2 * h p.2))
    ((hc'.comp hline.continuousOn fun p (hp : p ∈ Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) =>
      hball p.1 (hsub hp.1) p.2 hp.2).mul (by fun_prop))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with s hs
  have hs' : Metric.ball (0 : ℝ) (δ / 2) ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
  have hmem {r : ℝ} (hr : r ∈ Metric.ball (0 : ℝ) (δ / 2)) : r ∈ Metric.ball (0 : ℝ) δ :=
    hsub (Metric.ball_subset_closedBall hr)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => c (f₀ x + s * g x) * h x) (μ := μ.restrict K)
    (F' := fun s x => c' (f₀ x + s * g x) * (g x * h x)) (bound := fun _ => C) hs' ?_ ?_ ?_ ?_ ?_
    ?_).2
  · filter_upwards [hs'] with r hr
    exact (hcontc r (hmem hr)).aestronglyMeasurable hK.measurableSet
  · exact (hcontc s (hmem hs)).integrableOn_compact hK
  · exact (hcontc' s (hmem hs)).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx r hr
    exact hC (r, x) ⟨Metric.ball_subset_closedBall hr, hx⟩
  · exact integrableOn_const hK.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx r hr
    have h1 : HasDerivAt (fun r => f₀ x + r * g x) (g x) r := by
      simpa using ((hasDerivAt_id r).mul_const (g x)).const_add (f₀ x)
    refine (((hc _ (hball r (hmem hr) x hx)).comp r h1).mul_const (h x)).congr_deriv ?_
    ring

/-!

## C. The field energy

-/

/-- The partial derivatives of a twice continuously differentiable function are continuously
differentiable. -/
private lemma contDiff_deriv {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) :
    ContDiff ℝ 1 (∂[i] ψ) := by
  have h : ContDiff ℝ 1 fun x => fderiv ℝ ψ x (basis i) :=
    (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact h

/-- The gradient of a twice continuously differentiable function is continuous. -/
private lemma continuous_grad {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) : Continuous (∇ ψ) := by
  have h : Continuous fun x => WithLp.toLp 2 fun i => ∂[i] ψ x :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (contDiff_deriv hψ i).continuous)
  refine h.congr fun x => ?_
  ext i
  simp [Space.grad_apply]

/-- The Laplacian of a twice continuously differentiable function is continuous. -/
private lemma continuous_laplacian {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) : Continuous (Δ ψ) := by
  have h (i : Fin 3) : Continuous (∂[i] (∂[i] ψ)) := by
    have h1 : Continuous fun x => fderiv ℝ (∂[i] ψ) x (basis i) :=
      ((contDiff_deriv hψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h1
  have h2 : Δ ψ = fun x => ∑ i, ∂[i] (∂[i] ψ) x := by
    funext x
    simp only [laplacian, Space.div, Space.grad_apply]
  rw [h2]
  exact continuous_finsetSum _ fun i _ => h i

/-- The divergence of `φ ∇χ` is `∇φ ⬝ ∇χ + φ Δχ`. -/
private lemma div_smul_grad {φ χ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (x : Space) : (∇ ⬝ fun x => φ x • (∇ χ) x) x = ⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x := by
  have h (i : Fin 3) : ∂[i] (fun x => φ x * ∂[i] χ x) x =
      φ x * ∂[i] (∂[i] χ) x + ∂[i] φ x * ∂[i] χ x := by
    rw [Space.deriv_eq, fderiv_fun_mul (hφ.differentiable two_ne_zero x)
      ((contDiff_deriv hχ i).differentiable one_ne_zero x), mul_comm (∂[i] φ x)]
    rfl
  rw [PiLp.inner_apply]
  simp only [laplacian, Space.div, PiLp.smul_apply, Space.grad_apply, smul_eq_mul, h,
    Finset.sum_add_distrib, ← Finset.mul_sum, RCLike.inner_apply, conj_trivial]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Green's identity on a cell for periodic functions. -/
private lemma integral_inner_grad {φ χ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    {L : Fin 3 → ℝ} (hL : 0 ≤ L) (hφp : ∀ x j, φ (x + L j • basis j) = φ x)
    (hχp : ∀ x j, χ (x + L j • basis j) = χ x) :
    ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ =
      -∫ y in Icc 0 L, φ (pointOfCoord y) * Δ χ (pointOfCoord y) := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hzero := integral_box_div_eq_zero (v := fun x => φ x • (∇ χ) x) (fun i => by
    simpa only [PiLp.smul_apply, Space.grad_apply, smul_eq_mul] using
      (hφ.of_le one_le_two).mul (contDiff_deriv hχ i)) hL fun i y _ => by
    have hper (x : Space) : ∂[i] χ (x + L i • basis i) = ∂[i] χ x := by
      rw [Space.deriv_eq, Space.deriv_eq, ← fderiv_comp_add_right]
      simp only [hχp]
    rw [pointOfCoord_update y i ((0 : Fin 3 → ℝ) i) (L i), Pi.zero_apply, sub_zero, hφp,
      PiLp.smul_apply, PiLp.smul_apply, Space.grad_apply, Space.grad_apply, hper]
  have h1 : Continuous fun y => ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ :=
    ((continuous_grad hφ).comp hp).inner ((continuous_grad hχ).comp hp)
  have h2 : Continuous fun y => φ (pointOfCoord y) * Δ χ (pointOfCoord y) :=
    (hφ.continuous.comp hp).mul ((continuous_laplacian hχ).comp hp)
  simp only [div_smul_grad hφ hχ] at hzero
  rw [integral_add (h1.continuousOn.integrableOn_compact isCompact_Icc)
    (h2.continuousOn.integrableOn_compact isCompact_Icc)] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-!

## D. The variations

-/

/-- The energy `m v² / 2 + q φ` of a particle with the coordinates `z.1` of the position and the
velocity `z.2` in the potential `φ`. -/
noncomputable def particleEnergy (s : Species) (φ : Space → ℝ)
    (z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.mass * ‖z.2‖ ^ 2 / 2 + s.charge * φ (pointOfCoord z.1)

/-- The positions in a cell with sides `L j` and the velocities up to the speed `R`. -/
noncomputable def phaseCell (L : Fin 3 → ℝ) (R : ℝ) :
    Set ((Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  Icc 0 L ×ˢ Metric.closedBall 0 R

/-- The change of the sum of the energy and the Casimir integral in a cell if the perturbation `σ g`
is added to the distribution function `G (ε)`, where `ε` is the particle energy in the potential
`φ + φe`. The potential `φ` of the plasma changes by `σ χ` and the external potential `φe` does not
change. The perturbation `g` is zero for speeds above `R`. -/
noncomputable def energyCasimirChange (𝓕 : FreeSpace) (s : Species) (G : ℝ → ℝ)
    (φ φe χ : Space → ℝ) (g : Space → EuclideanSpace ℝ (Fin 3) → ℝ) (L : Fin 3 → ℝ) (R σ : ℝ) : ℝ :=
  (∫ z in phaseCell L R, (particleEnergy s φe z * (σ * g (pointOfCoord z.1) z.2) +
      (casimirDensity G (G (particleEnergy s (φ + φe) z) + σ * g (pointOfCoord z.1) z.2) -
        casimirDensity G (G (particleEnergy s (φ + φe) z))))) +
    𝓕.ε₀ / 2 * ∫ y in Icc 0 L,
      (‖∇ φ (pointOfCoord y) + σ • ∇ χ (pointOfCoord y)‖ ^ 2 - ‖∇ φ (pointOfCoord y)‖ ^ 2)

/-- The second variation `∫∫ g² / |G'(ε)| + ε₀ ∫ |∇χ|²` of the energy and the Casimir integral. -/
noncomputable def secondVariation (𝓕 : FreeSpace) (s : Species) (G' : ℝ → ℝ) (φ φe χ : Space → ℝ)
    (g : Space → EuclideanSpace ℝ (Fin 3) → ℝ) (L : Fin 3 → ℝ) (R : ℝ) : ℝ :=
  (∫ z in phaseCell L R, g (pointOfCoord z.1) z.2 ^ 2 / -G' (particleEnergy s (φ + φe) z)) +
    𝓕.ε₀ * ∫ y in Icc 0 L, ‖∇ χ (pointOfCoord y)‖ ^ 2

variable {𝓕 : FreeSpace} {s : Species} {φ φe χ : Space → ℝ}
  {g : Space → EuclideanSpace ℝ (Fin 3) → ℝ} {L : Fin 3 → ℝ} {R : ℝ}

/-- The set of the positions in a cell and the velocities in a closed ball is compact. -/
private lemma isCompact_phaseCell : IsCompact (phaseCell L R) :=
  isCompact_Icc.prod (isCompact_closedBall 0 R)

/-- The energy of a particle in a continuous potential is a continuous function of position and
velocity. -/
private lemma continuous_particleEnergy (hφ : Continuous φ) : Continuous (particleEnergy s φ) := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  unfold particleEnergy
  fun_prop

/-- The work of the perturbation of the charge in the potential of the plasma. -/
private lemma integral_charge_mul_potential (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hL : 0 ≤ L) (hφp : ∀ x j, φ (x + L j • basis j) = φ x)
    (hχp : ∀ x j, χ (x + L j • basis j) = χ x) (hg : Continuous ↿g)
    (hgR : ∀ x v, R < ‖v‖ → g x v = 0) (hP : ∀ x, -𝓕.ε₀ * Δ χ x = s.charge * ∫ v, g x v) :
    𝓕.ε₀ * ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ =
      ∫ z in phaseCell L R, s.charge * φ (pointOfCoord z.1) * g (pointOfCoord z.1) z.2 := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hcont : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      s.charge * φ (pointOfCoord z.1) * g (pointOfCoord z.1) z.2 := by
    have h1 : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
        g (pointOfCoord z.1) z.2 :=
      hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
    have h2 := hφ.continuous
    fun_prop
  have hball (x : Space) : ∫ v in Metric.closedBall 0 R, g x v = ∫ v, g x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hgR x v ?_
    simpa using hv
  rw [integral_inner_grad hφ hχ hL hφp hχp, phaseCell, Measure.volume_eq_prod,
    setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]
      exact hcont.continuousOn.integrableOn_compact isCompact_phaseCell), ← integral_neg,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul, hball]
  linear_combination φ (pointOfCoord y) * hP (pointOfCoord y)

/-- The change of the functional is the sum of a linear function, a quadratic function and the
change of the Casimir integral. -/
private lemma energyCasimirChange_eq (hφ : ContDiff ℝ 2 φ) (hφe : Continuous φe)
    (hχ : ContDiff ℝ 2 χ) (hg : Continuous ↿g) {σ : ℝ}
    (hc : ContinuousOn (fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      casimirDensity G (G (particleEnergy s (φ + φe) z) + σ * g (pointOfCoord z.1) z.2))
        (phaseCell L R))
    (hc₀ : ContinuousOn (fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      casimirDensity G (G (particleEnergy s (φ + φe) z))) (phaseCell L R)) :
    energyCasimirChange 𝓕 s G φ φe χ g L R σ =
      σ * ((∫ z in phaseCell L R, particleEnergy s φe z * g (pointOfCoord z.1) z.2) +
        𝓕.ε₀ * ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ) +
      σ ^ 2 * (𝓕.ε₀ / 2 * ∫ y in Icc 0 L, ‖∇ χ (pointOfCoord y)‖ ^ 2) +
      ((∫ z in phaseCell L R, casimirDensity G (G (particleEnergy s (φ + φe) z) +
          σ * g (pointOfCoord z.1) z.2) * 1) -
        ∫ z in phaseCell L R, casimirDensity G (G (particleEnergy s (φ + φe) z))) := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hgz : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 := hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hKi {f : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContinuousOn f (phaseCell L R)) :
      IntegrableOn f (phaseCell L R) := hf.integrableOn_compact isCompact_phaseCell
  have hBi {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f (Icc 0 L) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hg1 := (continuous_grad hφ).comp hp
  have hg2 := (continuous_grad hχ).comp hp
  have hfield (y : Fin 3 → ℝ) : ‖∇ φ (pointOfCoord y) + σ • ∇ χ (pointOfCoord y)‖ ^ 2 -
      ‖∇ φ (pointOfCoord y)‖ ^ 2 = 2 * σ * ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ +
        σ ^ 2 * ‖∇ χ (pointOfCoord y)‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hlin (z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3)) :
      particleEnergy s φe z * (σ * g (pointOfCoord z.1) z.2) =
        σ * (particleEnergy s φe z * g (pointOfCoord z.1) z.2) := by ring
  have hE := continuous_particleEnergy (s := s) hφe
  have hinner : Continuous fun y => ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ :=
    hg1.inner hg2
  have hnorm : Continuous fun y => ‖∇ χ (pointOfCoord y)‖ ^ 2 := hg2.norm.pow 2
  have hdiff : IntegrableOn (fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      casimirDensity G (G (particleEnergy s (φ + φe) z) + σ * g (pointOfCoord z.1) z.2) -
        casimirDensity G (G (particleEnergy s (φ + φe) z))) (phaseCell L R) :=
    (hKi hc).sub (hKi hc₀)
  rw [energyCasimirChange]
  simp only [hfield, hlin, mul_one]
  rw [integral_add (hKi (by fun_prop)) hdiff, integral_sub (hKi hc) (hKi hc₀),
    integral_add (hBi (by fun_prop)) (hBi (by fun_prop)), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

/-- The range of a distribution function with a negative derivative is open. -/
private lemma isOpen_range_of_deriv_neg (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0) :
    IsOpen (range G) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨e, rfl⟩
  exact range_mem_nhds hG hG' e

/-- The first derivative `-G⁻¹` of the density of the Casimir integral on the range of `G`. -/
private lemma hasDerivAt_casimirDensity_of_mem (hG : ∀ e, HasDerivAt G (G' e) e)
    (hG' : ∀ e, G' e < 0) : ∀ y ∈ range G,
      HasDerivAt (casimirDensity G) (-Function.invFun G y) y := by
  rintro _ ⟨e, rfl⟩
  rw [Function.leftInverse_invFun (strictAnti_of_deriv_neg' hG hG').injective]
  exact hasDerivAt_casimirDensity hG hG' e

/-- The second derivative `-1 / G'(G⁻¹)` of the density of the Casimir integral on the range
of `G`. -/
private lemma hasDerivAt_neg_invFun_of_mem (hG : ∀ e, HasDerivAt G (G' e) e)
    (hG' : ∀ e, G' e < 0) : ∀ y ∈ range G,
      HasDerivAt (fun y => -Function.invFun G y) (-(G' (Function.invFun G y))⁻¹) y := by
  rintro _ ⟨e, rfl⟩
  rw [Function.leftInverse_invFun (strictAnti_of_deriv_neg' hG hG').injective]
  exact (hasDerivAt_inverse_distribution hG hG' e).fun_neg

/-- For a potential `χ` that belongs to the charge of the perturbation `g`, the work in the external
potential and the change of the field energy of first order add up to the integral of the particle
energy with the weight `g`. -/
private lemma integral_particleEnergy_mul_eq (hφ : ContDiff ℝ 2 φ) (hφe : Continuous φe)
    (hχ : ContDiff ℝ 2 χ) (hL : 0 ≤ L) (hφp : ∀ x j, φ (x + L j • basis j) = φ x)
    (hχp : ∀ x j, χ (x + L j • basis j) = χ x) (hg : Continuous ↿g)
    (hgR : ∀ x v, R < ‖v‖ → g x v = 0) (hP : ∀ x, -𝓕.ε₀ * Δ χ x = s.charge * ∫ v, g x v) :
    (∫ z in phaseCell L R, particleEnergy s φe z * g (pointOfCoord z.1) z.2) +
        𝓕.ε₀ * ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ =
      ∫ z in phaseCell L R, particleEnergy s (φ + φe) z * g (pointOfCoord z.1) z.2 := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hgz : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 := hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hKi {f : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
      IntegrableOn f (phaseCell L R) :=
    hf.continuousOn.integrableOn_compact isCompact_phaseCell
  have hφc := hφ.continuous
  have hEe := continuous_particleEnergy (s := s) hφe
  rw [integral_charge_mul_potential hφ hχ hL hφp hχp hg hgR hP,
    ← integral_add (hKi (by fun_prop)) (hKi (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [particleEnergy, Pi.add_apply]
  ring

/-- For small `σ` the change of the functional is the sum of a linear function, a quadratic function
and the change of the Casimir integral, because the distribution function stays in the range
of `G`. -/
private lemma eventually_energyCasimirChange_eq (hG : ∀ e, HasDerivAt G (G' e) e)
    (hG' : ∀ e, G' e < 0) (hφ : ContDiff ℝ 2 φ) (hφe : Continuous φe) (hχ : ContDiff ℝ 2 χ)
    (hg : Continuous ↿g) : ∀ᶠ σ : ℝ in 𝓝 0, energyCasimirChange 𝓕 s G φ φe χ g L R σ =
      σ * ((∫ z in phaseCell L R, particleEnergy s φe z * g (pointOfCoord z.1) z.2) +
        𝓕.ε₀ * ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ) +
      σ ^ 2 * (𝓕.ε₀ / 2 * ∫ y in Icc 0 L, ‖∇ χ (pointOfCoord y)‖ ^ 2) +
      ((∫ z in phaseCell L R, casimirDensity G (G (particleEnergy s (φ + φe) z) +
          σ * g (pointOfCoord z.1) z.2) * 1) -
        ∫ z in phaseCell L R, casimirDensity G (G (particleEnergy s (φ + φe) z))) := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hgz : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 := hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun e => (hG e).continuousAt
  have hE := continuous_particleEnergy (s := s) (hφ.continuous.add hφe)
  have hf₀ : Continuous fun z => G (particleEnergy s (φ + φe) z) := hGcont.comp hE
  have hmem (z) : G (particleEnergy s (φ + φe) z) ∈ range G := ⟨_, rfl⟩
  have hcas : ContinuousOn (casimirDensity G) (range G) := fun y hy =>
    (hasDerivAt_casimirDensity_of_mem hG hG' y hy).continuousAt.continuousWithinAt
  filter_upwards [eventually_forall_add_mul_mem (isCompact_phaseCell (L := L) (R := R)) hf₀ hgz
    (isOpen_range_of_deriv_neg hG hG') hmem] with σ hσ
  exact energyCasimirChange_eq hφ hφe hχ hg (hcas.comp (by fun_prop) hσ)
    (hcas.comp hf₀.continuousOn fun z _ => hmem z)

/-- The first and the second variation of the sum of the energy and the Casimir integral. The
distribution function `G (ε)` decreases with the particle energy. The potential `χ` belongs to the
charge of the perturbation `g`. The first derivative of the functional along the perturbation is
zero, and the second derivative is the sum of `∫∫ g² / |G'(ε)|` and `ε₀ ∫ |∇χ|²`. -/
lemma energyCasimir_variations (hG : ∀ e, HasDerivAt G (G' e) e) (hG' : ∀ e, G' e < 0)
    (hGc : Continuous G') (hφ : ContDiff ℝ 2 φ) (hφe : Continuous φe) (hχ : ContDiff ℝ 2 χ)
    (hL : 0 ≤ L) (hφp : ∀ x j, φ (x + L j • basis j) = φ x)
    (hχp : ∀ x j, χ (x + L j • basis j) = χ x) (hg : Continuous ↿g)
    (hgR : ∀ x v, R < ‖v‖ → g x v = 0) (hP : ∀ x, -𝓕.ε₀ * Δ χ x = s.charge * ∫ v, g x v) :
    ∃ D : ℝ → ℝ, (∀ᶠ σ in 𝓝 0, HasDerivAt (energyCasimirChange 𝓕 s G φ φe χ g L R) (D σ) σ) ∧
      D 0 = 0 ∧ HasDerivAt D (secondVariation 𝓕 s G' φ φe χ g L R) 0 := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hgz : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 := hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun e => (hG e).continuousAt
  have hinv := Function.leftInverse_invFun (strictAnti_of_deriv_neg' hG hG').injective
  have hE := continuous_particleEnergy (s := s) (hφ.continuous.add hφe)
  have hf₀ : Continuous fun z => G (particleEnergy s (φ + φe) z) := hGcont.comp hE
  have hU := isOpen_range_of_deriv_neg hG hG'
  have hmem (z) : G (particleEnergy s (φ + φe) z) ∈ range G := ⟨_, rfl⟩
  have hc2c : ContinuousOn (fun y => -(G' (Function.invFun G y))⁻¹) (range G) :=
    ((hGc.comp_continuousOn (continuousOn_invFun hG hG')).inv₀ fun y _ => (hG' _).ne).neg
  -- the derivatives of the Casimir integral
  have hI1 := hasDerivAt_integral_line (μ := volume) (isCompact_phaseCell (L := L) (R := R)) hf₀ hgz
    (continuous_const (y := (1 : ℝ))) hU hmem (hasDerivAt_casimirDensity_of_mem hG hG')
    (continuousOn_invFun hG hG').neg
  have hI2 := (hasDerivAt_integral_line (μ := volume) (isCompact_phaseCell (L := L) (R := R)) hf₀
    hgz (hgz.mul (continuous_const (y := (1 : ℝ)))) hU hmem (hasDerivAt_neg_invFun_of_mem hG hG')
    hc2c).self_of_nhds
  -- the linear and the quadratic term
  have hArw := integral_particleEnergy_mul_eq hφ hφe hχ hL hφp hχp hg hgR hP
  have heq := eventually_energyCasimirChange_eq (𝓕 := 𝓕) (s := s) (L := L) (R := R) hG hG' hφ hφe
    hχ hg
  set A := (∫ z in phaseCell L R, particleEnergy s φe z * g (pointOfCoord z.1) z.2) +
    𝓕.ε₀ * ∫ y in Icc 0 L, ⟪∇ φ (pointOfCoord y), ∇ χ (pointOfCoord y)⟫_ℝ with hA
  set W := 𝓕.ε₀ / 2 * ∫ y in Icc 0 L, ‖∇ χ (pointOfCoord y)‖ ^ 2 with hW
  refine ⟨fun σ => A + 2 * σ * W + ∫ z in phaseCell L R, -Function.invFun G
    (G (particleEnergy s (φ + φe) z) + σ * g (pointOfCoord z.1) z.2) *
      (g (pointOfCoord z.1) z.2 * 1), ?_, ?_, ?_⟩
  · filter_upwards [hI1, heq.eventually_nhds] with σ h1 h2
    have hq : HasDerivAt (fun σ : ℝ => σ * A + σ ^ 2 * W) (A + 2 * σ * W) σ := by
      refine (((hasDerivAt_id σ).mul_const A).fun_add
        ((hasDerivAt_pow 2 σ).mul_const W)).congr_deriv ?_
      simp
    exact (hq.fun_add (h1.sub_const _)).congr_of_eventuallyEq h2
  · simp only [mul_zero, zero_mul, add_zero, mul_one, hinv _, hArw, neg_mul]
    rw [integral_neg, add_neg_cancel]
  · have hq : HasDerivAt (fun σ : ℝ => A + 2 * σ * W) (2 * W) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const W).const_add A
    refine (hq.fun_add hI2).congr_deriv ?_
    simp only [zero_mul, add_zero, mul_one, Pi.mul_apply, hinv _, secondVariation, hW]
    rw [add_comm]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [div_eq_mul_inv, inv_neg]
      ring
    · ring

/-- The second variation is not negative. It is positive unless the perturbation is zero. -/
lemma secondVariation_pos (hG' : ∀ e, G' e < 0) (hGc : Continuous G') (hφ : Continuous φ)
    (hφe : Continuous φe) (hg : Continuous ↿g) (hgR : ∀ x v, R < ‖v‖ → g x v = 0)
    {y : Fin 3 → ℝ} (hy : ∀ j, y j ∈ Ioo 0 (L j)) {v : EuclideanSpace ℝ (Fin 3)}
    (hgy : g (pointOfCoord y) v ≠ 0) : 0 < secondVariation 𝓕 s G' φ φe χ g L R := by
  have hp : Continuous pointOfCoord := (contDiff_pointOfCoord (k := 0)).continuous
  have hgz : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 := hg.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hE := continuous_particleEnergy (s := s) (hφ.add hφe)
  have hcont : Continuous fun z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      g (pointOfCoord z.1) z.2 ^ 2 / -G' (particleEnergy s (φ + φe) z) :=
    (hgz.pow 2).div (hGc.comp hE).neg fun z => (neg_pos.mpr (hG' _)).ne'
  have hnonneg (z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3)) :
      0 ≤ g (pointOfCoord z.1) z.2 ^ 2 / -G' (particleEnergy s (φ + φe) z) :=
    div_nonneg (sq_nonneg _) (neg_pos.mpr (hG' _)).le
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg 𝓕.ε₀_nonneg
    (integral_nonneg fun y => sq_nonneg _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg)
    (hcont.continuousOn.integrableOn_compact isCompact_phaseCell)]
  have hopen : IsOpen ({z : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) |
      g (pointOfCoord z.1) z.2 ≠ 0} ∩
      (Set.pi univ fun j => Ioo 0 (L j)) ×ˢ univ) :=
    (isOpen_ne_fun hgz continuous_const).inter
      ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_univ)
  refine (hopen.measure_pos volume ⟨(y, v), hgy, fun j _ => hy j, trivial⟩).trans_le
    (measure_mono fun z hz => ⟨?_, ⟨fun j => (hz.2.1 j trivial).1.le,
      fun j => (hz.2.1 j trivial).2.le⟩, ?_⟩)
  · exact div_ne_zero (pow_ne_zero 2 hz.1) (neg_pos.mpr (hG' _)).ne'
  · by_contra h
    exact hz.1 (hgR _ _ (by simpa using h))

end Plasma
