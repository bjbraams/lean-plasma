/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Sheath.KineticEntry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The sheath of a warm ion fluid

The density of warm ions in a sheath and the condition for their entry.

## i. Overview

Warm ions enter a sheath with the flux `M` and the density one, in units of the density at the
entrance and of the speed `√(T_e / m_i)`. The conservation of energy determines the density `n` at
the scaled potential drop `x`,

`M² / (2 n²) + w(n) - x = M² / 2 + w(1)`.

Here `w` is the enthalpy, and the square of the sound speed of the ions is `n w'(n)`, with the value
`a²` at the entrance. It does not increase when the ion fluid expands. This holds for a polytropic
fluid with `w' = a² n^(γ - 2)` and `γ ≥ 1`, where `a² = γ T_i / T_e`.

If the ions enter faster than their own sound speed, `a² < M²`, then the equation has exactly one
supersonic solution, a density between zero and one for every `x ≥ 0`. The charge density
`n - exp (-x)` is positive in the whole sheath if and only if `M² ≥ 1 + a²`. This is the Bohm
criterion for warm ions.

## ii. Key results

- `Plasma.IsExpansionEnthalpy` : The assumption for the enthalpy.
- `Plasma.IsExpansionEnthalpy.existsUnique_warmIonDensity` : The density in the sheath.
- `Plasma.IsExpansionEnthalpy.warmFluidBohm_sufficient` : The criterion is sufficient.
- `Plasma.IsExpansionEnthalpy.warmFluidBohm_iff` : The criterion is necessary and sufficient.
- `Plasma.IsExpansionEnthalpy.warmFluid_sagdeev_pos` : The Sagdeev function is positive.

## iii. Table of contents

- A. The enthalpy
- B. The density of the ions
- C. The charge density

## iv. References

* K.-U. Riemann, The Bohm criterion and sheath formation. [ref: riemann_1991]
-/

@[expose] public section

namespace Plasma

open Filter Set Topology

variable {M asq : ℝ} {w w' : ℝ → ℝ}

/-!

## A. The enthalpy

-/

/-- The enthalpy `w` of an ion fluid with the derivative `w'`. The fluid expands from the density
one, where the square of the sound speed `n w'(n)` is `asq`, to lower densities, and the sound speed
is not larger there. -/
structure IsExpansionEnthalpy (asq : ℝ) (w w' : ℝ → ℝ) : Prop where
  /-- The enthalpy has the derivative `w'` at positive densities. -/
  hasDerivAt : ∀ n, 0 < n → HasDerivAt w (w' n) n
  /-- The square of the sound speed `n w'(n)` is at most `asq` for densities in `(0, 1]`. -/
  mul_deriv_le : ∀ n ∈ Ioc (0 : ℝ) 1, n * w' n ≤ asq
  /-- At the density one the square of the sound speed is `asq`. -/
  deriv_one : w' 1 = asq

/-- The enthalpy of an isothermal ion fluid. -/
lemma isExpansionEnthalpy_isothermal (asq : ℝ) :
    IsExpansionEnthalpy asq (fun n => asq * Real.log n) fun n => asq * n⁻¹ where
  hasDerivAt n hn := (Real.hasDerivAt_log hn.ne').const_mul asq
  mul_deriv_le n hn := by
    have := hn.1
    field_simp
    exact le_rfl
  deriv_one := by simp

/-- The enthalpy of a polytropic ion fluid with the exponent `γ > 1`. -/
lemma isExpansionEnthalpy_polytropic {γ : ℝ} (hγ : 1 < γ) (ha : 0 ≤ asq) :
    IsExpansionEnthalpy asq (fun n => asq / (γ - 1) * n ^ (γ - 1)) fun n => asq * n ^ (γ - 2) where
  hasDerivAt n hn := by
    have h1 := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hn.ne')).const_mul (asq / (γ - 1))
    refine h1.congr_deriv ?_
    have h2 : γ - 1 ≠ 0 := by linarith
    rw [show γ - 1 - 1 = γ - 2 by ring]
    field_simp
  mul_deriv_le n hn := by
    have h1 : n * (asq * n ^ (γ - 2)) = asq * n ^ (γ - 1) := by
      rw [show γ - 1 = 1 + (γ - 2) by ring, Real.rpow_add hn.1, Real.rpow_one]
      ring
    rw [h1]
    exact mul_le_of_le_one_right ha (Real.rpow_le_one hn.1.le hn.2 (by linarith))
  deriv_one := by simp

/-!

## B. The density of the ions

-/

/-- The potential drop `M² / (2 n²) + w(n) - M² / 2 - w(1)` at which the ion fluid has the
density `n`. -/
noncomputable def warmPotentialDrop (M : ℝ) (w : ℝ → ℝ) (n : ℝ) : ℝ :=
  M ^ 2 / (2 * n ^ 2) + w n - (M ^ 2 / 2 + w 1)

/-- The potential drop is zero at the entrance. -/
@[simp]
lemma warmPotentialDrop_one (M : ℝ) (w : ℝ → ℝ) : warmPotentialDrop M w 1 = 0 := by
  simp [warmPotentialDrop]

namespace IsExpansionEnthalpy

variable (hw : IsExpansionEnthalpy asq w w')
include hw

/-- The derivative of the potential drop with respect to the density. -/
lemma hasDerivAt_warmPotentialDrop (M : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (warmPotentialDrop M w) (-(M ^ 2 - n ^ 2 * (n * w' n)) / n ^ 3) n := by
  have h1 := ((((hasDerivAt_pow 2 n).const_mul 2).fun_inv (by positivity)).const_mul (M ^ 2))
  have h2 := (h1.add (hw.hasDerivAt n hn)).sub_const (M ^ 2 / 2 + w 1)
  refine h2.congr_deriv ?_
  norm_num
  field_simp
  ring

/-- The potential drop is a decreasing function of the density if the ions are supersonic at the
entrance. -/
lemma deriv_warmPotentialDrop_neg (hM : asq < M ^ 2) {n : ℝ} (hn : n ∈ Ioc (0 : ℝ) 1) :
    -(M ^ 2 - n ^ 2 * (n * w' n)) / n ^ 3 < 0 := by
  have h1 := hw.mul_deriv_le n hn
  have h2 : n ^ 2 ≤ 1 := pow_le_one₀ hn.1.le hn.2
  have h3 : 0 ≤ n ^ 2 := sq_nonneg n
  have h4 : n ^ 2 * (n * w' n) < M ^ 2 := by
    rcases le_or_gt (n * w' n) 0 with h5 | h5
    · rcases (sq_nonneg M).eq_or_lt with h6 | h6
      · have h7 : n * w' n < 0 := by linarith
        have h8 := mul_neg_of_pos_of_neg (pow_pos hn.1 2) h7
        linarith
      · linarith [mul_nonpos_of_nonneg_of_nonpos h3 h5]
    · nlinarith
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hn.1 3)

/-- The potential drop is strictly decreasing for densities between zero and one. -/
lemma strictAntiOn_warmPotentialDrop (hM : asq < M ^ 2) :
    StrictAntiOn (warmPotentialDrop M w) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun n hn =>
    (hw.hasDerivAt_warmPotentialDrop M hn.1).continuousAt.continuousWithinAt) fun n hn => ?_
  have hn' := interior_subset hn
  rw [(hw.hasDerivAt_warmPotentialDrop M hn'.1).deriv]
  exact hw.deriv_warmPotentialDrop_neg hM hn'

/-- The potential drop is at least `(M² - 1 - a²) x + x` at the density `exp (-x)`, with a strict
inequality inside the sheath. -/
lemma lt_warmPotentialDrop_exp (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    (M ^ 2 - asq) * x < warmPotentialDrop M w (Real.exp (-x)) := by
  have hd (y : ℝ) : HasDerivAt
      (fun y => warmPotentialDrop M w (Real.exp (-y)) - (M ^ 2 - asq) * y)
      (M ^ 2 * (Real.exp (2 * y) - 1) + (asq - Real.exp (-y) * w' (Real.exp (-y)))) y := by
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    have h2 : HasDerivAt (fun y => warmPotentialDrop M w (Real.exp (-y))) _ y :=
      HasDerivAt.comp (h₂ := warmPotentialDrop M w) y
        (hw.hasDerivAt_warmPotentialDrop M (Real.exp_pos (-y))) h1
    refine (h2.sub ((hasDerivAt_id y).const_mul (M ^ 2 - asq))).congr_deriv ?_
    have h3 : Real.exp (2 * y) = (Real.exp (-y) ^ 2)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [h3]
    have h4 := Real.exp_pos (-y)
    generalize Real.exp (-y) = e at h4 ⊢
    field_simp
    ring
  have hmono : StrictMonoOn (fun y => warmPotentialDrop M w (Real.exp (-y)) - (M ^ 2 - asq) * y)
      (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    have h1 := hw.mul_deriv_le (Real.exp (-y))
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hy])⟩
    have h2 : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith [mem_Ioi.mp hy])
    have h3 := mul_pos (pow_pos hM 2) (sub_pos.mpr h2)
    linarith
  have h1 := hmono self_mem_Ici hx.le hx
  simp only [neg_zero, Real.exp_zero, warmPotentialDrop_one, mul_zero, sub_zero] at h1
  linarith

/-- The supersonic ion fluid has exactly one density between zero and one at every potential
drop `x ≥ 0`. -/
lemma existsUnique_warmIonDensity (hM0 : 0 < M) (hM : asq < M ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    ∃! n, n ∈ Ioc (0 : ℝ) 1 ∧ M ^ 2 / (2 * n ^ 2) + w n - x = M ^ 2 / 2 + w 1 := by
  have heq (n : ℝ) : M ^ 2 / (2 * n ^ 2) + w n - x = M ^ 2 / 2 + w 1 ↔
      warmPotentialDrop M w n = x := by
    rw [warmPotentialDrop]
    constructor <;> intro h <;> linarith
  simp only [heq]
  have hc : 0 < M ^ 2 - asq := by linarith
  set y := (x + 1) / (M ^ 2 - asq) with hy
  have hy0 : 0 < y := by positivity
  have h1 := hw.lt_warmPotentialDrop_exp hM0 hy0
  rw [hy, mul_div_cancel₀ _ hc.ne', ← hy] at h1
  have hle : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcont : ContinuousOn (warmPotentialDrop M w) (Icc (Real.exp (-y)) 1) := fun n hn =>
    (hw.hasDerivAt_warmPotentialDrop M
      ((Real.exp_pos _).trans_le hn.1)).continuousAt.continuousWithinAt
  obtain ⟨n, hn, hnx⟩ := intermediate_value_Icc' hle hcont
    (show x ∈ Icc _ _ from ⟨by rwa [warmPotentialDrop_one], by linarith⟩)
  refine ⟨n, ⟨⟨(Real.exp_pos _).trans_le hn.1, hn.2⟩, hnx⟩, fun k hk => ?_⟩
  exact (hw.strictAntiOn_warmPotentialDrop hM).injOn hk.1
    ⟨(Real.exp_pos _).trans_le hn.1, hn.2⟩ (hk.2.trans hnx.symm)

/-!

## C. The charge density

-/

/-- If the ions enter with `M² ≥ 1 + a²`, then the charge density is positive at every positive
potential drop. -/
lemma warmFluidBohm_sufficient (hM0 : 0 < M) (hM : 1 + asq ≤ M ^ 2) {x n : ℝ} (hx : 0 < x)
    (hn : n ∈ Ioc (0 : ℝ) 1) (henergy : M ^ 2 / (2 * n ^ 2) + w n - x = M ^ 2 / 2 + w 1) :
    Real.exp (-x) < n := by
  have h1 := hw.lt_warmPotentialDrop_exp hM0 hx
  have h2 : warmPotentialDrop M w n = x := by
    rw [warmPotentialDrop]
    linarith
  have h3 : x ≤ (M ^ 2 - asq) * x := le_mul_of_one_le_left hx.le (by linarith)
  refine ((hw.strictAntiOn_warmPotentialDrop (M := M) (by linarith)).lt_iff_gt hn ?_).mp ?_
  · exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  · rw [h2]
    linarith

/-- The density of a supersonic ion fluid is a differentiable function of the potential drop. -/
lemma hasDerivAt_warmIonDensity (hM : asq < M ^ 2) {n : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ x → n x ∈ Ioc (0 : ℝ) 1 ∧ warmPotentialDrop M w (n x) = x) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt n (-(M ^ 2 - n x ^ 2 * (n x * w' (n x))) / n x ^ 3)⁻¹ x := by
  have hanti := hw.strictAntiOn_warmPotentialDrop hM
  have hn1 {y : ℝ} (hy : 0 < y) : n y < 1 := (hn y hy.le).1.2.lt_of_ne fun h => by
    have h1 := (hn y hy.le).2
    rw [h, warmPotentialDrop_one] at h1
    exact hy.ne h1
  have hnanti : StrictAntiOn n (Ici 0) := fun y hy z hz hyz => by
    refine (hanti.lt_iff_gt (hn y hy).1 (hn z hz).1).mp ?_
    rwa [(hn y hy).2, (hn z hz).2]
  have himage : n '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm ?_ fun k hk => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hn y (le_of_lt hy)).1.1, hn1 hy⟩
    · have h1 : 0 < warmPotentialDrop M w k := by
        rw [← warmPotentialDrop_one M w]
        exact hanti ⟨hk.1, hk.2.le⟩ ⟨one_pos, le_rfl⟩ hk.2
      refine ⟨_, h1, ?_⟩
      exact hanti.injOn (hn _ h1.le).1 ⟨hk.1, hk.2.le⟩ (hn _ h1.le).2
  have hcont : ContinuousAt n x := by
    have h1 : StrictMonoOn (fun y => -n y) (Ioi 0) := fun y hy z hz hyz =>
      neg_lt_neg (hnanti (le_of_lt hy) (le_of_lt hz) hyz)
    have h2 : (fun y => -n y) '' Ioi 0 ∈ 𝓝 (-n x) := by
      have h3 : (fun y => -n y) '' Ioi 0 = Ioo (-1) 0 := by
        rw [← image_image (fun k : ℝ => -k) n, himage, image_neg_eq_neg, neg_Ioo, neg_zero]
      rw [h3]
      exact Ioo_mem_nhds (neg_lt_neg (hn1 hx)) (neg_lt_zero.mpr (hn x hx.le).1.1)
    have h4 := (h1.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) h2).fun_neg
    simpa only [neg_neg] using h4
  refine HasDerivAt.of_local_left_inverse hcont
    (hw.hasDerivAt_warmPotentialDrop M (hn x hx.le).1.1)
    (hw.deriv_warmPotentialDrop_neg hM (hn x hx.le).1).ne ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (hn y hy.le).2

/-- If the ions enter with `a² < M² < 1 + a²`, then the charge density is negative at all
sufficiently small potential drops. -/
lemma eventually_warmIonDensity_lt (hM : asq < M ^ 2) (hM1 : M ^ 2 < 1 + asq) {n : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ x → n x ∈ Ioc (0 : ℝ) 1 ∧ warmPotentialDrop M w (n x) = x) :
    ∀ᶠ x in 𝓝[>] 0, n x < Real.exp (-x) := by
  have hd : HasDerivAt (fun y => warmPotentialDrop M w (Real.exp (-y)) - y)
      (M ^ 2 - asq - 1) 0 := by
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-0)) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have h2 : HasDerivAt (fun y => warmPotentialDrop M w (Real.exp (-y))) _ 0 :=
      HasDerivAt.comp (h₂ := warmPotentialDrop M w) 0
        (hw.hasDerivAt_warmPotentialDrop M (Real.exp_pos (-0))) h1
    refine (h2.sub (hasDerivAt_id 0)).congr_deriv ?_
    simp only [neg_zero, Real.exp_zero, hw.deriv_one]
    ring
  have h1 := hd.tendsto_slope.mono_left (nhdsWithin_mono 0
    (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => (mem_Ioi.mp hx).ne'))
  filter_upwards [h1.eventually_lt_const (show M ^ 2 - asq - 1 < 0 by linarith),
    self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
  rw [slope_def_field, neg_zero, Real.exp_zero, warmPotentialDrop_one, sub_zero, sub_zero, sub_zero,
    div_neg_iff] at hx
  have h2 : warmPotentialDrop M w (Real.exp (-x)) < x := by
    rcases hx with h | h
    · linarith [h.2]
    · linarith [h.1]
  refine ((hw.strictAntiOn_warmPotentialDrop hM).lt_iff_gt
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩ (hn x hx0.le).1).mp ?_
  rwa [(hn x hx0.le).2]

/-- The Bohm criterion for warm ions. The charge density of ions that enter faster than their own
sound speed is positive in the whole sheath if and only if `M² ≥ 1 + a²`. -/
lemma warmFluidBohm_iff (hM0 : 0 < M) (hM : asq < M ^ 2) {n : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ x → n x ∈ Ioc (0 : ℝ) 1 ∧
      M ^ 2 / (2 * n x ^ 2) + w (n x) - x = M ^ 2 / 2 + w 1) :
    (∀ x, 0 < x → Real.exp (-x) < n x) ↔ 1 + asq ≤ M ^ 2 := by
  have hn' (x : ℝ) (hx : 0 ≤ x) : n x ∈ Ioc (0 : ℝ) 1 ∧ warmPotentialDrop M w (n x) = x := by
    refine ⟨(hn x hx).1, ?_⟩
    rw [warmPotentialDrop]
    linarith [(hn x hx).2]
  constructor
  · intro h
    by_contra hlt
    obtain ⟨x, hx, hx0⟩ := ((hw.eventually_warmIonDensity_lt hM (not_le.mp hlt) hn').and
      self_mem_nhdsWithin).exists
    exact lt_asymm hx (h x hx0)
  · exact fun h x hx => hw.warmFluidBohm_sufficient hM0 h hx (hn x hx.le).1 (hn x hx.le).2

/-- If the criterion holds, then the Sagdeev function, the integral of the charge density over the
potential drop, is positive at every positive potential drop. By the first integral of Poisson's
equation it is equal to half the square of the scaled electric field. -/
lemma warmFluid_sagdeev_pos (hM0 : 0 < M) (hM : 1 + asq ≤ M ^ 2) {n : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ x → n x ∈ Ioc (0 : ℝ) 1 ∧
      M ^ 2 / (2 * n x ^ 2) + w (n x) - x = M ^ 2 / 2 + w 1) {x : ℝ} (hx : 0 < x) :
    0 < ∫ y in (0 : ℝ)..x, (n y - Real.exp (-y)) := by
  have hanti : AntitoneOn n (uIcc 0 x) := fun y hy z hz hyz => by
    rw [uIcc_of_le hx.le] at hy hz
    refine ((hw.strictAntiOn_warmPotentialDrop (M := M) (by linarith)).le_iff_ge
      (hn y hy.1).1 (hn z hz.1).1).mp ?_
    rw [warmPotentialDrop, warmPotentialDrop]
    linarith [(hn y hy.1).2, (hn z hz.1).2]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hanti.intervalIntegrable.sub (Continuous.intervalIntegrable (by fun_prop) _ _))
    (fun y hy => ?_) hx
  exact sub_pos.mpr (hw.warmFluidBohm_sufficient hM0 hM hy.1 (hn y hy.1.le).1 (hn y hy.1.le).2)

end IsExpansionEnthalpy

end Plasma
