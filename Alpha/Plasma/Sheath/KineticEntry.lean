/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Sheath.BohmCriterion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The entry of warm ions into a sheath

The condition at the sheath edge for ions with a temperature or a velocity distribution.

## i. Overview

The Bohm criterion for cold ions has extensions to ions with a temperature and to ions with a
velocity distribution. The charge density in the sheath must not be negative. Near the edge of the
sheath this is a condition for the derivative of the ion density with respect to the potential drop
`x`. The electron density `exp (-x)` has the derivative `-1`.

Let the velocities toward the wall have a distribution `μ` at the edge, normalized to the total
density one. The unit of velocity is `√(T_e / m_i)`. Free ions without collisions that enter with
the velocity `v > 0` have the velocity `√(v² + 2 x)` at the potential drop `x`, so that the density
is

`n_i(x) = ∫ dμ(v) / √(1 + 2 x / v²)`.

If the integral `A = ∫ v⁻² dμ` is finite, then the derivative of the density at `x = 0` is `-A`. The
condition for the sheath is `A ≤ 1`. This is necessary for a charge density that is not negative
near the edge, and it is sufficient for a positive charge density at every `x > 0`. For a
distribution with a single velocity it is the criterion `M ≥ 1`. The integral is infinite for
distributions with too many slow ions, and the results do not apply to these.

For a warm fluid with the flux `M` and the enthalpy `w(n)` the conservation of energy is
`M² / (2 n²) + w(n) - x = const`. Let `a²` be the derivative of `w` at the edge, for instance
`γ T_i / T_e`. If the ions enter faster than their own sound speed, `M² > a²`, then the criterion is
`M² ≥ 1 + a²`.

## ii. Key results

- `Plasma.kineticIonDensity` : The density of the ions.
- `Plasma.hasDerivWithinAt_kineticIonDensity` : The derivative at the edge.
- `Plasma.kineticBohm_necessary`, `Plasma.kineticBohm_sufficient` : The kinetic criterion.
- `Plasma.warmFluid_hasDerivWithinAt`, `Plasma.warmFluidBohm_necessary` : The criterion for a warm
  fluid.

## iii. Table of contents

- A. The density of the ions
- B. The kinetic criterion
- C. The warm fluid

## iv. References

* K.-U. Riemann, The Bohm criterion and sheath formation. [ref: riemann_1991]
-/

@[expose] public section

namespace Plasma

open Set Filter MeasureTheory
open scoped Topology

variable {μ : Measure ℝ}

/-!

## A. The density of the ions

-/

/-- The density at the scaled potential drop `x` of ions with the distribution `μ` of the velocity
at the edge of the sheath. -/
noncomputable def kineticIonDensity (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ v, sheathIonDensity v x ∂μ

/-- The contribution to the density of ions with one velocity is the flux divided by the velocity in
the sheath. -/
lemma sheathIonDensity_eq_div {v x : ℝ} (hv : 0 < v) :
    sheathIonDensity v x = v / √(v ^ 2 + 2 * x) := by
  have h : 1 + 2 * x / v ^ 2 = (v ^ 2 + 2 * x) / v ^ 2 := by field_simp
  rw [sheathIonDensity, h, Real.sqrt_div' _ (sq_nonneg v), Real.sqrt_sq hv.le, one_div_div]

/-- The density is between zero and one. -/
private lemma sheathIonDensity_mem {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    0 ≤ sheathIonDensity v x ∧ sheathIonDensity v x ≤ 1 := by
  have h : (1 : ℝ) ≤ √(1 + 2 * x / v ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  exact ⟨one_div_nonneg.mpr (Real.sqrt_nonneg _), (div_le_one (by linarith)).mpr h⟩

/-- A lower bound from the tangent to the convex function `1 / √u`. -/
private lemma tangent_le_inv_sqrt {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    1 / √b * (3 / 2 - u / (2 * b)) ≤ 1 / √u := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 < p ∧ b = p ^ 2 :=
    ⟨√b, Real.sqrt_pos.mpr hb, (Real.sq_sqrt hb.le).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ u = q ^ 2 :=
    ⟨√u, Real.sqrt_pos.mpr hu, (Real.sq_sqrt hu.le).symm⟩
  rw [Real.sqrt_sq hp.le, Real.sqrt_sq hq.le, ← sub_nonneg]
  have h : 1 / q - 1 / p * (3 / 2 - q ^ 2 / (2 * p ^ 2)) =
      (p - q) ^ 2 * (2 * p + q) / (2 * p ^ 3 * q) := by
    field_simp
    ring
  rw [h]
  positivity

/-- The ion density factor is measurable in the velocity. -/
private lemma measurable_sheathIonDensity (x : ℝ) : Measurable fun v => sheathIonDensity v x := by
  simp only [sheathIonDensity]
  fun_prop

/-- The ion density factor is integrable for `x ≥ 0`. -/
private lemma integrable_sheathIonDensity [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun v => sheathIonDensity v x) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_sheathIonDensity x).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (sheathIonDensity_mem hx v).1]
  exact (sheathIonDensity_mem hx v).2

/-- The density at the edge is one. -/
@[simp]
lemma kineticIonDensity_zero [IsProbabilityMeasure μ] : kineticIonDensity μ 0 = 1 := by
  simp [kineticIonDensity, sheathIonDensity]

/-- If the mean value of `1 / v²` is finite, then the derivative of the ion density with respect to
the potential drop is `-∫ v⁻² dμ` at the edge. -/
lemma hasDerivWithinAt_kineticIonDensity [IsProbabilityMeasure μ]
    (hint : Integrable (fun v => 1 / v ^ 2) μ) :
    HasDerivWithinAt (kineticIonDensity μ) (-∫ v, 1 / v ^ 2 ∂μ) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hslope : ∀ x ∈ Ioi (0 : ℝ), ∫ v, (sheathIonDensity v x - 1) / x ∂μ =
      slope (kineticIonDensity μ) 0 x := fun x hx => by
    rw [slope_def_field, kineticIonDensity_zero, sub_zero, integral_div,
      integral_sub (integrable_sheathIonDensity (le_of_lt hx)) (integrable_const _)]
    simp [kineticIonDensity]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall hslope) ?_
  rw [← integral_neg]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => 1 / v ^ 2)
    (Eventually.of_forall fun x => (((measurable_sheathIonDensity x).sub_const 1).div_const
      x).aestronglyMeasurable) ?_ hint (Eventually.of_forall fun v => ?_)
  · refine eventually_nhdsWithin_of_forall fun x (hx : 0 < x) =>
      Eventually.of_forall fun v => ?_
    have h1 := sheathIonDensity_mem hx.le v
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, abs_of_nonpos (by linarith), div_le_iff₀ hx]
    have h2 := tangent_le_inv_sqrt (b := 1) (u := 1 + 2 * x / v ^ 2) one_pos (by positivity)
    rw [Real.sqrt_one] at h2
    have h3 : 2 * x / v ^ 2 = 2 * (1 / v ^ 2 * x) := by ring
    rw [sheathIonDensity]
    rw [h3] at h2 ⊢
    linarith
  · have h1 : HasDerivAt (fun x => sheathIonDensity v x) (-(1 / v ^ 2)) 0 := by
      have h2 : HasDerivAt (fun x : ℝ => 1 + 2 * x / v ^ 2) (2 / v ^ 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const (v ^ 2)).const_add 1
      have h3 := (h2.sqrt (by simp)).fun_inv (by simp)
      simp only [sheathIonDensity, one_div]
      refine h3.congr_deriv ?_
      simp only [mul_zero, zero_div, add_zero, Real.sqrt_one, mul_one, one_pow, div_one, neg_inj]
      ring
    have h4 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (h1.hasDerivWithinAt (s := Ioi 0))
    refine h4.congr' (eventually_nhdsWithin_of_forall fun x _ => ?_)
    rw [slope_def_field, sub_zero]
    simp [sheathIonDensity]

/-!

## B. The kinetic criterion

-/

/-- A function on an interval with zero value at the left end and negative derivative there takes
negative values. -/
private lemma exists_neg_of_hasDerivWithinAt {f : ℝ → ℝ} {f' ε : ℝ} (hε : 0 < ε)
    (hf : HasDerivWithinAt f f' (Ici 0) 0) (h0 : f 0 = 0) (hf' : f' < 0) :
    ∃ x ∈ Ioo 0 ε, f x < 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf.Ioi_of_Ici
  obtain ⟨x, hx, hxε⟩ := ((h1.eventually_lt_const hf').and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨x, hxε, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero, div_lt_iff₀ hxε.1, zero_mul] at hx
  exact hx

/-- The electron density has the derivative `-1` at the edge. -/
private lemma hasDerivAt_electronDensity : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
  simpa using (hasDerivAt_neg (0 : ℝ)).exp

/-- The charge density is not negative near the edge only if the mean value of `1 / v²` is at most
one. -/
theorem kineticBohm_necessary [IsProbabilityMeasure μ] (hint : Integrable (fun v => 1 / v ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ Ioo 0 ε, Real.exp (-x) ≤ kineticIonDensity μ x) :
    ∫ v, 1 / v ^ 2 ∂μ ≤ 1 := by
  by_contra hlt
  have h1 := (hasDerivWithinAt_kineticIonDensity hint).fun_sub
    hasDerivAt_electronDensity.hasDerivWithinAt
  obtain ⟨x, hx, hneg⟩ := exists_neg_of_hasDerivWithinAt hε h1 (by simp) (by linarith)
  linarith [h x hx]

/-- If the mean value of `1 / v²` is at most one, then the ion density exceeds the electron density
at each positive potential drop. -/
theorem kineticBohm_sufficient [IsProbabilityMeasure μ] (hpos : ∀ᵐ v ∂μ, 0 < v)
    (hint : Integrable (fun v => 1 / v ^ 2) μ) (h : ∫ v, 1 / v ^ 2 ∂μ ≤ 1) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < kineticIonDensity μ x := by
  set A := ∫ v, 1 / v ^ 2 ∂μ with hA
  have hA0 : 0 < A := by
    rw [hA, integral_pos_iff_support_of_nonneg (fun v => by positivity) hint]
    have h1 : Ioi 0 ⊆ Function.support fun v : ℝ => 1 / v ^ 2 := fun v (hv : 0 < v) => by
      rw [Function.mem_support]
      positivity
    refine lt_of_lt_of_le ?_ (measure_mono h1)
    have h2 : μ (Ioi 0) = 1 := prob_compl_eq_zero_iff measurableSet_Ioi |>.mp hpos
    rw [h2]
    exact one_pos
  set b := 1 + 2 * x * A with hb
  have hb0 : 0 < b := by positivity
  have hM : 1 ≤ 1 / √A := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hA0), one_mul]
    exact Real.sqrt_le_one.mpr h
  have h1 := exp_neg_lt_sheathIonDensity hM hx
  have h2 : sheathIonDensity (1 / √A) x = 1 / √b := by
    rw [sheathIonDensity, div_pow, one_pow, Real.sq_sqrt hA0.le, div_div_eq_mul_div, div_one, hb]
  have hlin : Integrable (fun v => 1 / √b * (3 / 2 - 1 / (2 * b)) -
      1 / √b * (2 * x / (2 * b)) * (1 / v ^ 2)) μ :=
    (integrable_const _).sub (hint.const_mul _)
  have h3 : ∫ v, (1 / √b * (3 / 2 - 1 / (2 * b)) - 1 / √b * (2 * x / (2 * b)) * (1 / v ^ 2)) ∂μ ≤
      kineticIonDensity μ x := by
    refine integral_mono hlin (integrable_sheathIonDensity hx.le) fun v => ?_
    have h4 := tangent_le_inv_sqrt (u := 1 + 2 * x / v ^ 2) hb0 (by positivity)
    refine le_trans (le_of_eq ?_) h4
    ring
  rw [integral_sub (integrable_const _) (hint.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, ← hA] at h3
  have h5 : 1 / √b * (3 / 2 - 1 / (2 * b)) - 1 / √b * (2 * x / (2 * b)) * A = 1 / √b := by
    have h6 : 2 * x * A = b - 1 := by rw [hb]; ring
    have h7 : 2 * x / (2 * b) * A = (b - 1) / (2 * b) := by rw [← h6]; ring
    rw [mul_assoc, h7]
    field_simp
    ring
  linarith

/-!

## C. The warm fluid

-/

/-- The derivative of the density of a warm fluid with respect to the potential drop. The fluid has
the flux `M`, the enthalpy `w` as a function of the density and the density one at the edge. -/
lemma warmFluid_hasDerivWithinAt {M asq n' ε : ℝ} {n w : ℝ → ℝ} (hε : 0 < ε) (hn0 : n 0 = 1)
    (hn : HasDerivWithinAt n n' (Ici 0) 0) (hw : HasDerivAt w asq 1)
    (henergy : ∀ x ∈ Ico 0 ε, M ^ 2 / (2 * n x ^ 2) + w (n x) - x = M ^ 2 / 2 + w 1)
    (hM : M ^ 2 ≠ asq) : n' = -(1 / (M ^ 2 - asq)) := by
  have h1 : HasDerivWithinAt (fun x => M ^ 2 / 2 * (n x ^ 2)⁻¹ + w (n x) - x)
      (M ^ 2 / 2 * (-(2 * n') / 1) + asq * n' - 1) (Ici 0) 0 := by
    have h2 := ((hn.fun_pow 2).fun_inv (by simp [hn0])).const_mul (M ^ 2 / 2)
    have h3 : HasDerivWithinAt (fun x => w (n x)) (asq * n') (Ici 0) 0 := by
      have h4 : HasDerivAt w asq (n 0) := by rwa [hn0]
      exact h4.comp_hasDerivWithinAt 0 hn
    refine ((h2.fun_add h3).fun_sub (hasDerivWithinAt_id 0 _)).congr_deriv ?_
    simp [hn0]
  have h5 : HasDerivWithinAt (fun x => M ^ 2 / 2 * (n x ^ 2)⁻¹ + w (n x) - x) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (M ^ 2 / 2 + w 1)).congr_of_eventuallyEq_of_mem
      ?_ self_mem_Ici
    filter_upwards [Ico_mem_nhdsGE hε] with x hx
    rw [← henergy x hx]
    ring
  have h6 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h5
  have h7 : M ^ 2 - asq ≠ 0 := sub_ne_zero.mpr hM
  rw [← neg_div, eq_div_iff h7]
  linarith

/-- If a warm fluid enters the sheath faster than its own sound speed and the charge density is not
negative near the edge, then `M² ≥ 1 + a²`. -/
lemma warmFluidBohm_necessary {M asq n' ε : ℝ} {n w : ℝ → ℝ} (hε : 0 < ε) (hn0 : n 0 = 1)
    (hn : HasDerivWithinAt n n' (Ici 0) 0) (hw : HasDerivAt w asq 1)
    (henergy : ∀ x ∈ Ico 0 ε, M ^ 2 / (2 * n x ^ 2) + w (n x) - x = M ^ 2 / 2 + w 1)
    (hM : asq < M ^ 2) (hcharge : ∀ x ∈ Ioo 0 ε, Real.exp (-x) ≤ n x) : 1 + asq ≤ M ^ 2 := by
  have h1 := warmFluid_hasDerivWithinAt hε hn0 hn hw henergy hM.ne'
  have h2 : 0 < M ^ 2 - asq := by linarith
  by_contra hlt
  have h3 : 1 < 1 / (M ^ 2 - asq) := (one_lt_div h2).mpr (by linarith)
  obtain ⟨x, hx, hneg⟩ := exists_neg_of_hasDerivWithinAt hε
    (hn.fun_sub hasDerivAt_electronDensity.hasDerivWithinAt) (by simp [hn0]) (by linarith)
  linarith [hcharge x hx]

end Plasma
