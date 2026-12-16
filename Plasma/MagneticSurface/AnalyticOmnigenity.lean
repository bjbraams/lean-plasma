/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Plasma.MagneticSurface.Omnigenity
import ForMathlib.AbelSublevel
import ForMathlib.AnalyticMaximum
import ForMathlib.MixedPartials
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.IntermediateValue

/-!

# Analytic omnigenous fields

## i. Overview

An omnigenous field strength that is analytic is quasisymmetric. This is the result of Cary and
Shasharina. It is proved here for a surface with an irrational rotational transform `ι`, with the
following assumptions on the contour of maximal field strength, where `α` is the label of the field
line `θ = α + ι ζ`.

- The contour is a curve `ζ = c(α)` that meets each field line. It closes on itself after `N`
  poloidal and `M` toroidal turns.
- On each field line the next maximum is on the translate of the curve by `a` poloidal and `b`
  toroidal turns. The field strength between the two maxima has one minimum and is strictly
  monotonic on both sides of it.
- The maxima are not degenerate along the field lines.

The proof has four steps. For a fixed energy the second invariant is constant on the field lines
that have a well, and it varies continuously. It is therefore the same on all field lines. Abel
inversion then shows that the distance in `ζ` between the turning points depends only on the field
strength at the turning points. Near a maximum the turning points on both sides are the values
`S(x)` and `S(-x)` of one analytic function, where `x²` is the difference from the maximal field
strength. The constant distance then relates `S` on one field line to `S` on the next well, and
after two steps the function `S` is the same up to a constant, which is zero because `S` is bounded.
Hence the field strength has the same form near the maximum on a dense set of field lines. It is
analytic, and so it has the same form everywhere on these lines. The distance of the maxima is also
constant, which shows that the contour of maximal field strength is straight.

The example in the module `OmnigenousExample` shows that infinite differentiability is not
sufficient.

## ii. Key results

- `Plasma.IsMaximumContour` : The assumptions on the contour of maximal field strength.
- `Plasma.IsMaximumContour.wellIntegral_eq` : The second invariant is the same on all field lines.
- `Plasma.IsMaximumContour.volume_sublevel_eq` : The distance of the turning points.
- `Plasma.IsOmnigenous.isQuasisymmetric_of_analytic` : The theorem of Cary and Shasharina.

## iii. Table of contents

- A. Functions with two periods
- B. The contour of maximal field strength
- C. The second invariant and the distance of the turning points
- D. The theorem of Cary and Shasharina
- E. An example of the contour

## iv. References

* J. R. Cary and S. G. Shasharina, Omnigenity and quasihelicity in helical plasma confinement
  systems. [ref: cary_shasharina_1997]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open Set MeasureTheory Filter Topology
open scoped ContDiff

/-!

## A. Functions with two periods

-/

/-- A continuous function with two periods of irrational ratio is constant. -/
private lemma const_of_two_periods {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (hpq : Irrational (p / q)) (hp : Function.Periodic f p) (hq : Function.Periodic f q) (x : ℝ) :
    f x = f 0 := by
  have hcl : ∀ t ∈ AddSubgroup.closure ({p, q} : Set ℝ), Function.Periodic f t := by
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      rcases ht with rfl | rfl
      exacts [hp, hq]
    | zero => exact fun x => by rw [add_zero]
    | add s t _ _ hs ht => exact hs.add_period ht
    | neg t _ ht => exact ht.neg
  have hd := dense_addSubgroupClosure_pair_iff.mpr hpq
  have h1 : Set.EqOn f (fun _ => f 0) (AddSubgroup.closure ({p, q} : Set ℝ) : Set ℝ) :=
    fun t ht => by
    simpa using hcl t ht 0
  exact congrFun (Continuous.ext_on hd hf continuous_const h1) x

/-- An arithmetic progression that is bounded is constant. -/
private lemma eq_zero_of_bounded {x v C : ℝ} (h : ∀ n : ℕ, |x + n * v| ≤ C) : v = 0 := by
  by_contra hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + |x|) / |v|)
  have hv' : 0 < |v| := abs_pos.mpr hv
  rw [div_lt_iff₀ hv'] at hn
  have h1 : |(n : ℝ) * v| = n * |v| := by rw [abs_mul, Nat.abs_cast]
  have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * v) (-x)
  rw [sub_neg_eq_add, abs_neg, add_comm ((n : ℝ) * v) x, h1] at h2
  linarith [h n]

/-!

## B. The contour of maximal field strength

-/

/-- The field strength on the field line with the label `α` as a function of the toroidal angle. -/
def fieldOnLine (ι : ℝ) (B : ℝ → ℝ → ℝ) (α ζ : ℝ) : ℝ := B (α + ι * ζ) ζ

/-- The position of the next maximum on the field line `α`. It is on the translate of the contour
`ζ = c(α)` by `a` poloidal and `b` toroidal turns. -/
noncomputable def nextMaximum (ι : ℝ) (a b : ℤ) (c : ℝ → ℝ) (α : ℝ) : ℝ :=
  c (α + 2 * Real.pi * (a - ι * b)) - 2 * Real.pi * b

/-- The curve `ζ = c(α)` is a contour of maximal field strength `Bm` on a surface with the
rotational transform `ι`. It closes after `N` poloidal and `M` toroidal turns, and between this
curve and its translate by `a` poloidal and `b` toroidal turns each field line has a single well. -/
structure IsMaximumContour (ι Bm : ℝ) (M N a b : ℤ) (B : ℝ → ℝ → ℝ) (c : ℝ → ℝ) : Prop where
  /-- The curve is continuous. -/
  continuous : Continuous c
  /-- The curve closes after `N` poloidal and `M` toroidal turns. -/
  closed : ∀ α, c (α + 2 * Real.pi * (N - ι * M)) = c α + 2 * Real.pi * M
  /-- The translation to the next maximum is not along the curve. -/
  not_parallel : a * M ≠ b * N
  /-- The order of the two maxima on a field line. -/
  lt_next : ∀ α, c α < nextMaximum ι a b c α
  /-- The value of the field strength on the curve. -/
  eq_max : ∀ α, fieldOnLine ι B α (c α) = Bm
  /-- There is a single well between the two maxima. -/
  well : ∀ α, ∃ e ∈ Ioo (c α) (nextMaximum ι a b c α),
    StrictAntiOn (fieldOnLine ι B α) (Icc (c α) e) ∧
      StrictMonoOn (fieldOnLine ι B α) (Icc e (nextMaximum ι a b c α))
  /-- The maxima are not degenerate along the field lines. -/
  nondegenerate : ∀ α, deriv (deriv (fieldOnLine ι B α)) (c α) < 0

variable {ι Bm : ℝ} {M N a b : ℤ} {B : ℝ → ℝ → ℝ} {c : ℝ → ℝ}

/-- The field line with the label `α` is mapped to the one with the label `α + 2 π (a - ι b)` by `a`
poloidal and `b` toroidal turns. -/
lemma fieldOnLine_translate (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (a b : ℤ) (α ζ : ℝ) :
    fieldOnLine ι B (α + 2 * Real.pi * (a - ι * b)) (ζ + 2 * Real.pi * b) =
      fieldOnLine ι B α ζ := by
  have h1 (ζ : ℝ) : Function.Periodic (fun θ => B θ ζ) (2 * Real.pi) := fun θ => hθ θ ζ
  have h2 (θ : ℝ) : Function.Periodic (B θ) (2 * Real.pi) := hζ θ
  have h3 := (h1 (ζ + b * (2 * Real.pi))).int_mul a (α + ι * ζ)
  have h4 := (h2 (α + ι * ζ)).int_mul b ζ
  rw [fieldOnLine, fieldOnLine, ← h4, ← h3]
  congr 1 <;> ring

/-- The field strength near the next maximum is the field strength near the contour on another field
line. -/
lemma fieldOnLine_nextMaximum (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ)
    (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) (a b : ℤ) (c : ℝ → ℝ) (α s : ℝ) :
    fieldOnLine ι B α (nextMaximum ι a b c α + s) =
      fieldOnLine ι B (α + 2 * Real.pi * (a - ι * b)) (c (α + 2 * Real.pi * (a - ι * b)) + s) := by
  rw [← fieldOnLine_translate hθ hζ a b, nextMaximum]
  congr 1
  ring

/-- The two endpoints of the interval with the field strength below `y`, and the interval. -/
private lemma sublevel_iff {g : ℝ → ℝ} {c d e p q y : ℝ} (hanti : StrictAntiOn g (Icc c e))
    (hmono : StrictMonoOn g (Icc e d)) (hp : c ≤ p) (hpq : p < q) (hq : q ≤ d) (hgp : g p = y)
    (hgq : g q = y) {ζ : ℝ} (hζ : ζ ∈ Icc c d) : g ζ < y ↔ ζ ∈ Ioo p q := by
  have hpe : p < e := by
    by_contra h
    exact (hmono ⟨not_lt.mp h, hpq.le.trans hq⟩ ⟨(not_lt.mp h).trans hpq.le, hq⟩ hpq).ne
      (hgp.trans hgq.symm)
  have heq : e < q := by
    by_contra h
    exact (hanti ⟨hp, hpe.le⟩ ⟨hp.trans hpq.le, not_lt.mp h⟩ hpq).ne (hgq.trans hgp.symm)
  constructor
  · intro h
    by_contra hcon
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
    rcases hcon with h1 | h1
    · have := hanti.antitoneOn ⟨hζ.1, h1.trans hpe.le⟩ ⟨hp, hpe.le⟩ h1
      linarith
    · have := hmono.monotoneOn ⟨heq.le, hq⟩ ⟨heq.le.trans h1, hζ.2⟩ h1
      linarith
  · intro h
    rcases le_total ζ e with h1 | h1
    · exact (hanti ⟨hp, hpe.le⟩ ⟨hζ.1, h1⟩ h.1).trans_eq hgp
    · exact (hmono ⟨h1, hζ.2⟩ ⟨heq.le, hq⟩ h.2).trans_eq hgq

/-- The field strength on a field line is jointly continuous. -/
private lemma continuous_fieldOnLine (hB : Continuous (Function.uncurry B)) :
    Continuous (Function.uncurry (fieldOnLine ι B)) :=
  hB.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + ι * p.2, p.2))

namespace IsMaximumContour

/-- The next maximum depends continuously on the field line. -/
lemma continuous_nextMaximum (h : IsMaximumContour ι Bm M N a b B c) :
    Continuous (nextMaximum ι a b c) :=
  (h.continuous.comp (by fun_prop)).sub continuous_const

/-- The field strength at the next maximum. -/
lemma eq_max_next (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (α : ℝ) : fieldOnLine ι B α (nextMaximum ι a b c α) = Bm := by
  have h1 := fieldOnLine_nextMaximum (ι := ι) hθ hζ a b c α 0
  rwa [add_zero, add_zero, h.eq_max] at h1

/-- Between the two maxima the field strength is below its maximum. -/
lemma lt_max (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {α ζ : ℝ} (hz : ζ ∈ Ioo (c α) (nextMaximum ι a b c α)) : fieldOnLine ι B α ζ < Bm := by
  obtain ⟨e, -, hanti, hmono⟩ := h.well α
  exact (sublevel_iff hanti hmono le_rfl (h.lt_next α) le_rfl (h.eq_max α)
    (h.eq_max_next hθ hζ α) (Ioo_subset_Icc_self hz)).mpr hz

/-- A field line with a field strength below `y < Bm` in the well has two turning points. -/
private lemma exists_turning (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B))
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {y : ℝ} (hy : y < Bm) {α : ℝ}
    (hα : ∃ ζ ∈ Ioo (c α) (nextMaximum ι a b c α), fieldOnLine ι B α ζ < y) :
    ∃ p q, c α < p ∧ p < q ∧ q < nextMaximum ι a b c α ∧ fieldOnLine ι B α p = y ∧
      fieldOnLine ι B α q = y ∧ ∀ ζ ∈ Icc (c α) (nextMaximum ι a b c α),
        fieldOnLine ι B α ζ < y ↔ ζ ∈ Ioo p q := by
  obtain ⟨z, hz, hzy⟩ := hα
  obtain ⟨e, he, hanti, hmono⟩ := h.well α
  have hgc : Continuous (fieldOnLine ι B α) :=
    (continuous_fieldOnLine hB).comp (by fun_prop : Continuous fun ζ : ℝ => (α, ζ))
  have e1 := h.eq_max α
  have e2 := h.eq_max_next hθ hζ α
  obtain ⟨p, hp, hpy⟩ := intermediate_value_Icc' hz.1.le hgc.continuousOn
    (show y ∈ Icc (fieldOnLine ι B α z) (fieldOnLine ι B α (c α)) from
      ⟨hzy.le, by rw [e1]; exact hy.le⟩)
  obtain ⟨q, hq, hqy⟩ := intermediate_value_Icc hz.2.le hgc.continuousOn
    (show y ∈ Icc (fieldOnLine ι B α z) (fieldOnLine ι B α (nextMaximum ι a b c α)) from
      ⟨hzy.le, by rw [e2]; exact hy.le⟩)
  have hpz : p < z := lt_of_le_of_ne hp.2 fun h => by rw [← h, hpy] at hzy; exact hzy.false
  have hzq : z < q := lt_of_le_of_ne hq.1 fun h => by rw [h, hqy] at hzy; exact hzy.false
  refine ⟨p, q, lt_of_le_of_ne hp.1 fun h => ?_, hpz.trans hzq, lt_of_le_of_ne hq.2 fun h => ?_,
    hpy, hqy, fun ζ hζ' => sublevel_iff hanti hmono hp.1 (hpz.trans hzq) hq.2 hpy hqy hζ'⟩
  · rw [← h, e1] at hpy
    exact hy.ne' hpy
  · rw [h, e2] at hqy
    exact hy.ne' hqy

/-!

## C. The second invariant and the distance of the turning points

-/

/-- The integral `∫ √(y - B) / B dζ` over the part of the well with `B < y`. The second invariant of
a particle with the energy `E = μ y` is a multiple of this integral. -/
noncomputable def wellIntegral (ι : ℝ) (a b : ℤ) (B : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (α y : ℝ) : ℝ :=
  ∫ ζ in Icc (c α) (nextMaximum ι a b c α), √(y - fieldOnLine ι B α ζ) / fieldOnLine ι B α ζ

/-- The second invariant of a particle with unit mass and magnetic moment and the energy `y`. -/
private lemma lineAction_eq (H : ℝ) {g : ℝ → ℝ} {c d p q y : ℝ} (hcp : c ≤ p) (hqd : q ≤ d)
    (hiff : ∀ ζ ∈ Icc c d, g ζ < y ↔ ζ ∈ Ioo p q) :
    lineAction 1 y 1 H g p q = 2 * √2 * H * ∫ ζ in Icc c d, √(y - g ζ) / g ζ := by
  have h1 : ∫ ζ in Icc c d, √(y - g ζ) / g ζ = ∫ ζ in Icc p q, √(y - g ζ) / g ζ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc hcp hqd) fun ζ hζ => ?_
    have h2 : y ≤ g ζ := not_lt.mp fun h => hζ.2 (Ioo_subset_Icc_self ((hiff ζ hζ.1).mp h))
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_div]
  have h3 : ∫ ζ in Icc p q, 1 * parallelSpeedOfField 1 y 1 (g ζ) * (H / g ζ) =
      ∫ ζ in Icc p q, √2 * H * (√(y - g ζ) / g ζ) := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [parallelSpeedOfField]
    rw [div_one, one_mul, one_mul, Real.sqrt_mul zero_le_two]
    ring
  rw [h1, lineAction, h3, integral_const_mul]
  ring

/-- **The second invariant is the same on all field lines.** The definition of omnigenity compares
field lines that are connected by a continuous family of wells. Here the depth of the well could
vary with the field line. For a fixed energy the invariant is continuous and it is constant where it
is not zero, so that all wells have the same depth. -/
lemma wellIntegral_eq (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {H : ℝ} (hH : H ≠ 0) (homn : IsOmnigenous H ι B) {y : ℝ} (hy : y < Bm) (α β : ℝ) :
    wellIntegral ι a b B c α y = wellIntegral ι a b B c β y := by
  set d := nextMaximum ι a b c with hd
  have hgc := continuous_fieldOnLine (ι := ι) hB
  have hcc := h.continuous
  have hdc : Continuous d := h.continuous_nextMaximum
  set Φ : ℝ → ℝ := fun α => wellIntegral ι a b B c α y with hΦ
  have hΦc : Continuous Φ := by
    have hF : Continuous (Function.uncurry fun α ζ =>
        √(y - fieldOnLine ι B α ζ) / fieldOnLine ι B α ζ) :=
      ((continuous_const.sub hgc).sqrt).div hgc fun p => (hpos _ _).ne'
    have h1 : Φ = fun α => (∫ ζ in (0 : ℝ)..d α, √(y - fieldOnLine ι B α ζ) /
        fieldOnLine ι B α ζ) - ∫ ζ in (0 : ℝ)..c α, √(y - fieldOnLine ι B α ζ) /
          fieldOnLine ι B α ζ := by
      funext α
      have hi (s t : ℝ) : IntervalIntegrable (fun ζ => √(y - fieldOnLine ι B α ζ) /
          fieldOnLine ι B α ζ) volume s t :=
        (hF.comp (by fun_prop : Continuous fun ζ : ℝ => (α, ζ))).intervalIntegrable s t
      rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
        intervalIntegral.integral_of_le (h.lt_next α).le, ← integral_Icc_eq_integral_Ioc]
      rfl
    rw [h1]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hdc).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hcc)
  -- the field lines with a well
  set U : Set ℝ := {α | ∃ ζ ∈ Ioo (c α) (d α), fieldOnLine ι B α ζ < y} with hU
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro α ⟨ζ, hz, hzy⟩
    have h1 : ContinuousAt (fun α => fieldOnLine ι B α ζ) α :=
      (hgc.comp (by fun_prop : Continuous fun α : ℝ => (α, ζ))).continuousAt
    filter_upwards [hcc.continuousAt.eventually (gt_mem_nhds hz.1),
      hdc.continuousAt.eventually (lt_mem_nhds hz.2), h1.eventually (gt_mem_nhds hzy)]
      with α' h2 h3 h4
    exact ⟨ζ, ⟨h2, h3⟩, h4⟩
  have hzero (α : ℝ) (hα : α ∉ U) : Φ α = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hz => ?_
    have h1 : y ≤ fieldOnLine ι B α ζ := by
      rcases eq_or_lt_of_le hz.1 with h2 | h2
      · rw [← h2, h.eq_max]
        exact hy.le
      · rcases eq_or_lt_of_le hz.2 with h3 | h3
        · rw [h3, h.eq_max_next hθ hζ]
          exact hy.le
        · exact not_lt.mp fun h4 => hα ⟨ζ, ⟨h2, h3⟩, h4⟩
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_div]
  -- the turning points depend continuously on the field line
  choose! p q hcp hpq hqd hpy hqy hiff using fun α (hα : α ∈ U) => h.exists_turning hB hθ hζ hy hα
  have hcont (α₀ : ℝ) (hα₀ : α₀ ∈ U) : ContinuousAt p α₀ ∧ ContinuousAt q α₀ := by
    -- a point inside or outside the interval of motion keeps this property on nearby lines
    have hin (ζ : ℝ) (hz : ζ ∈ Ioo (p α₀) (q α₀)) : ∀ᶠ α in 𝓝 α₀, p α < ζ ∧ ζ < q α := by
      have hz' : ζ ∈ Ioo (c α₀) (d α₀) := ⟨(hcp α₀ hα₀).trans hz.1, hz.2.trans (hqd α₀ hα₀)⟩
      have h1 : ContinuousAt (fun α => fieldOnLine ι B α ζ) α₀ :=
        (hgc.comp (by fun_prop : Continuous fun α : ℝ => (α, ζ))).continuousAt
      filter_upwards [hUo.mem_nhds hα₀, hcc.continuousAt.eventually (gt_mem_nhds hz'.1),
        hdc.continuousAt.eventually (lt_mem_nhds hz'.2), h1.eventually (gt_mem_nhds
          ((hiff α₀ hα₀ ζ (Ioo_subset_Icc_self hz')).mpr hz))] with α h2 h3 h4 h5
      exact (hiff α h2 ζ ⟨h3.le, h4.le⟩).mp h5
    have hout (ζ : ℝ) (hz : ζ ∈ Ioo (c α₀) (d α₀)) (hz' : ζ ∉ Icc (p α₀) (q α₀)) :
        ∀ᶠ α in 𝓝 α₀, ζ ∉ Ioo (p α) (q α) := by
      have h1 : ContinuousAt (fun α => fieldOnLine ι B α ζ) α₀ :=
        (hgc.comp (by fun_prop : Continuous fun α : ℝ => (α, ζ))).continuousAt
      have h6 : y < fieldOnLine ι B α₀ ζ := by
        obtain ⟨e, he, hanti, hmono⟩ := h.well α₀
        have hpe : p α₀ < e ∧ e < q α₀ := by
          have h7 : fieldOnLine ι B α₀ e < y := by
            obtain ⟨t, ht, hty⟩ := hα₀
            rcases le_total t e with h8 | h8
            · exact (hanti.antitoneOn ⟨ht.1.le, h8⟩ ⟨he.1.le, le_rfl⟩ h8).trans_lt hty
            · exact (hmono.monotoneOn ⟨le_rfl, he.2.le⟩ ⟨h8, ht.2.le⟩ h8).trans_lt hty
          exact (hiff α₀ hα₀ e (Ioo_subset_Icc_self he)).mp h7
        rw [mem_Icc, not_and_or, not_le, not_le] at hz'
        rcases hz' with h7 | h7
        · rw [← hpy α₀ hα₀]
          exact hanti ⟨hz.1.le, (h7.trans hpe.1).le⟩ ⟨(hcp α₀ hα₀).le, hpe.1.le⟩ h7
        · rw [← hqy α₀ hα₀]
          exact hmono ⟨hpe.2.le, (hqd α₀ hα₀).le⟩ ⟨(hpe.2.trans h7).le, hz.2.le⟩ h7
      filter_upwards [hUo.mem_nhds hα₀, hcc.continuousAt.eventually (gt_mem_nhds hz.1),
        hdc.continuousAt.eventually (lt_mem_nhds hz.2), h1.eventually (lt_mem_nhds h6)]
        with α h2 h3 h4 h5 h7
      exact h5.not_gt ((hiff α h2 ζ ⟨h3.le, h4.le⟩).mpr h7)
    have h1 := hcp α₀ hα₀
    have h2 := hpq α₀ hα₀
    have h3 := hqd α₀ hα₀
    constructor
    · refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt ht h1)
        obtain ⟨m, hm1, hm2⟩ := exists_between h2
        filter_upwards [hout z ⟨(le_max_right _ _).trans_lt hz1, hz2.trans (h2.trans h3)⟩
          fun h4 => h4.1.not_gt hz2, hin m ⟨hm1, hm2⟩] with α h5 h6
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at h5
        rcases h5 with h5 | h5
        · exact ((le_max_left _ _).trans_lt hz1).trans_le h5
        · exact absurd (h6.2.trans_le h5) (hz2.trans hm1).not_gt
      · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min ht h2)
        filter_upwards [hin z ⟨hz1, hz2.trans_le (min_le_right _ _)⟩] with α h5
        exact h5.1.trans (hz2.trans_le (min_le_left _ _))
    · refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt ht h2)
        filter_upwards [hin z ⟨(le_max_right _ _).trans_lt hz1, hz2⟩] with α h5
        exact ((le_max_left _ _).trans_lt hz1).trans h5.2
      · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min ht h3)
        obtain ⟨m, hm1, hm2⟩ := exists_between h2
        filter_upwards [hout z ⟨(h1.trans h2).trans hz1, hz2.trans_le (min_le_right _ _)⟩
          fun h4 => h4.2.not_gt hz1, hin m ⟨hm1, hm2⟩] with α h5 h6
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at h5
        rcases h5 with h5 | h5
        · exact absurd (h5.trans_lt h6.1) (hm2.trans hz1).not_gt
        · exact h5.trans_lt (hz2.trans_le (min_le_left _ _))
  -- the invariant is constant on an interval of field lines with a well
  have hseg (α₀ α₁ : ℝ) (hle : α₀ ≤ α₁) (hsub : Icc α₀ α₁ ⊆ U) : Φ α₀ = Φ α₁ := by
    have h1 := homn 1 y 1 one_pos one_pos α₀ α₁ hle p q
      (fun α hα => (hcont α (hsub hα)).1.continuousWithinAt)
      (fun α hα => (hcont α (hsub hα)).2.continuousWithinAt) fun α hα => by
        have hα' := hsub hα
        refine ⟨hpq α hα', by rw [one_mul]; exact hpy α hα', by rw [one_mul]; exact hqy α hα',
          fun ζ hz => ?_⟩
        rw [one_mul]
        exact (hiff α hα' ζ ⟨((hcp α hα').trans hz.1).le, (hz.2.trans (hqd α hα')).le⟩).mpr hz
    have h2 (α : ℝ) (hα : α ∈ U) : lineAction 1 y 1 H (fun ζ => B (α + ι * ζ) ζ) (p α) (q α) =
        2 * √2 * H * Φ α :=
      lineAction_eq H (hcp α hα).le (hqd α hα).le (hiff α hα)
    rw [h2 α₀ (hsub (left_mem_Icc.mpr hle)), h2 α₁ (hsub (right_mem_Icc.mpr hle))] at h1
    exact mul_left_cancel₀ (by positivity) h1
  have key (α β : ℝ) (hα : Φ α ≠ 0) : Φ β = Φ α := by
    have hclopen : IsClopen {β | Φ β = Φ α} := by
      refine ⟨isClosed_eq hΦc continuous_const, isOpen_iff_mem_nhds.mpr fun β hβ => ?_⟩
      have hβU : β ∈ U := by
        by_contra hcon
        exact hα ((show Φ β = Φ α from hβ).symm.trans (hzero β hcon))
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hUo β hβU
      filter_upwards [Metric.ball_mem_nhds β hη] with γ hγ
      have hsub (s t : ℝ) (hs : s ∈ Metric.ball β η) (ht : t ∈ Metric.ball β η) : Icc s t ⊆ U :=
        ((convex_ball β η).ordConnected.out hs ht).trans hball
      rcases le_total β γ with h1 | h1
      · exact (hseg β γ h1 (hsub _ _ (Metric.mem_ball_self hη) hγ)).symm.trans hβ
      · exact (hseg γ β h1 (hsub _ _ hγ (Metric.mem_ball_self hη))).trans hβ
    have h1 := hclopen.eq_univ ⟨α, rfl⟩
    exact (h1 ▸ mem_univ β : β ∈ {β | Φ β = Φ α})
  change Φ α = Φ β
  by_cases h1 : Φ α = 0
  · by_cases h2 : Φ β = 0
    · rw [h1, h2]
    · exact key β α h2
  · exact (key α β h1).symm

/-- A continuous positive field strength on the torus has a positive lower bound. -/
private lemma exists_lower_bound (hB : Continuous (Function.uncurry B)) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ η > 0, ∀ θ ζ, η ≤ B θ ζ := by
  have hπ := Real.two_pi_pos
  obtain ⟨x, -, hx⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_isMinOn
      ⟨(0, 0), ⟨le_rfl, hπ.le⟩, le_rfl, hπ.le⟩ hB.continuousOn
  refine ⟨B x.1 x.2, hpos _ _, fun θ ζ => ?_⟩
  obtain ⟨θ', hθ', h1⟩ := (show Function.Periodic (fun θ => B θ ζ) (2 * Real.pi) from
    fun θ => hθ θ ζ).exists_mem_Ico₀ hπ θ
  obtain ⟨ζ', hζ', h2⟩ := (show Function.Periodic (B θ') (2 * Real.pi) from
    hζ θ').exists_mem_Ico₀ hπ ζ
  rw [h1, h2]
  exact hx (show (θ', ζ') ∈ _ from ⟨Ico_subset_Icc_self hθ', Ico_subset_Icc_self hζ'⟩)

/-- **The distance of the turning points.** The length of the part of the well with a field strength
below `z` is the same on all field lines. -/
lemma volume_sublevel_eq (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {H : ℝ} (hH : H ≠ 0) (homn : IsOmnigenous H ι B) {z : ℝ} (hz : z < Bm) (α β : ℝ) :
    (volume.restrict (Icc (c α) (nextMaximum ι a b c α))).real {ζ | fieldOnLine ι B α ζ < z} =
      (volume.restrict (Icc (c β) (nextMaximum ι a b c β))).real
        {ζ | fieldOnLine ι B β ζ < z} := by
  obtain ⟨η, hη, hle⟩ := exists_lower_bound hB hpos hθ hζ
  have hgc (α : ℝ) : Continuous (fieldOnLine ι B α) :=
    (continuous_fieldOnLine hB).comp (by fun_prop : Continuous fun ζ : ℝ => (α, ζ))
  exact measureReal_lt_eq_of_integral_sqrt_eq (hgc α) (hgc β) hη (fun _ => hle _ _)
    (fun _ => hle _ _) (fun y hy => h.wellIntegral_eq hB hpos hθ hζ hH homn hy α β) hz

/-!

## D. The theorem of Cary and Shasharina

-/

/-- Uniform bounds near the contour: a distance `r` and a depth `ε²`. -/
private lemma exists_uniform (h : IsMaximumContour ι Bm M N a b B c)
    (hB : ContDiff ℝ 2 (Function.uncurry B)) (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ r > 0, ∃ ε > 0, ∀ α, 2 * r < nextMaximum ι a b c α - c α ∧
      (∀ s, s ≠ 0 → |s| ≤ r → deriv (fun s => fieldOnLine ι B α (c α + s)) s * s < 0) ∧
      ε ^ 2 ≤ Bm - fieldOnLine ι B α (c α + r) ∧
        ε ^ 2 ≤ Bm - fieldOnLine ι B α (c α + -r) := by
  set d := nextMaximum ι a b c with hd
  set G : ℝ → ℝ → ℝ := fun α s => fieldOnLine ι B α (c α + s) with hG
  set lam := 2 * Real.pi * (N - ι * M) with hlamd
  have hgs : ContDiff ℝ 2 (Function.uncurry (fieldOnLine ι B)) :=
    hB.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 + ι * p.2, p.2))
  have hg1 : ContDiff ℝ 1 (Function.uncurry fun α ζ => deriv (fieldOnLine ι B α) ζ) :=
    contDiff_deriv_snd (n := 1) (by rwa [one_add_one_eq_two])
  have hg2 : Continuous (Function.uncurry fun α ζ => deriv (deriv (fieldOnLine ι B α)) ζ) :=
    (contDiff_deriv_snd (n := 0) (f := fun α ζ => deriv (fieldOnLine ι B α) ζ)
      (by simpa using hg1)).continuous
  have hcs : Continuous fun p : ℝ × ℝ => (p.1, c p.1 + p.2) := by
    have := h.continuous
    fun_prop
  have hGc : Continuous (Function.uncurry G) := hgs.continuous.comp hcs
  have hG'' : Continuous (Function.uncurry fun α s =>
      deriv (deriv (fieldOnLine ι B α)) (c α + s)) := hg2.comp hcs
  have hshift (α s : ℝ) : deriv (G α) s = deriv (fieldOnLine ι B α) (c α + s) :=
    deriv_comp_const_add (f := fieldOnLine ι B α) (c α) s
  -- the reduction to a compact interval of field lines
  have hperG (α : ℝ) : G (α + lam) = G α := by
    funext s
    have h1 := fieldOnLine_translate (ι := ι) hθ hζ N M α (c α + s)
    rw [← hlamd] at h1
    simp only [hG]
    rw [h.closed α, ← h1]
    congr 1
    ring
  have hperd (α : ℝ) : d (α + lam) - c (α + lam) = d α - c α := by
    have h1 := h.closed (α + 2 * Real.pi * (a - ι * b))
    have h2 := h.closed α
    simp only [hd, nextMaximum]
    rw [add_right_comm, h1, h2]
    ring
  set F : ℝ → (ℝ → ℝ) × ℝ := fun α => (G α, d α - c α) with hF
  have hperF : Function.Periodic F |lam| := by
    have h1 : Function.Periodic F lam := fun α => Prod.ext (hperG α) (hperd α)
    rcases abs_choice lam with h2 | h2 <;> rw [h2]
    exacts [h1, h1.neg]
  have hlam0 : 0 < |lam| := abs_pos.mpr hlam
  have hred (α : ℝ) : ∃ α' ∈ Icc 0 |lam|, G α = G α' ∧ d α - c α = d α' - c α' := by
    obtain ⟨α', h1, h2⟩ := hperF.exists_mem_Ico₀ hlam0 α
    exact ⟨α', Ico_subset_Icc_self h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hKn : (Icc 0 |lam|).Nonempty := ⟨0, le_rfl, hlam0.le⟩
  have hKc : IsCompact (Icc 0 |lam|) := isCompact_Icc
  -- the distance of the maxima
  obtain ⟨α₁, -, hα₁⟩ := hKc.exists_isMinOn hKn
    (h.continuous_nextMaximum.sub h.continuous).continuousOn
  set w := d α₁ - c α₁ with hw
  have hw0 : 0 < w := sub_pos.mpr (h.lt_next α₁)
  have hwle (α : ℝ) : w ≤ d α - c α := by
    obtain ⟨α', h1, -, h2⟩ := hred α
    rw [h2]
    exact hα₁ h1
  -- the second derivative is negative in a strip
  have hstrip : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ α ∈ Icc 0 |lam|,
      deriv (deriv (fieldOnLine ι B α)) (c α + s) < 0 := by
    refine hKc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s α => deriv (deriv (fieldOnLine ι B α)) (c α + s) < 0) fun α _ => ?_
    have h1 : Continuous fun q : ℝ × ℝ => deriv (deriv (fieldOnLine ι B q.2)) (c q.2 + q.1) :=
      hG''.comp continuous_swap
    refine h1.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using h.nondegenerate α
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hstrip
  set r := min (ρ / 2) (w / 3) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrρ : r ≤ ρ / 2 := min_le_left _ _
  have hrw : r ≤ w / 3 := min_le_right _ _
  -- the field strength near the contour is below its maximum
  have hlt (α s : ℝ) (hs : |s| < w) (hs0 : s ≠ 0) : G α s < Bm := by
    rcases lt_or_gt_of_ne hs0 with h1 | h1
    · have h2 := fieldOnLine_nextMaximum (ι := ι) hθ hζ a b c (α - 2 * Real.pi * (a - ι * b)) s
      rw [sub_add_cancel] at h2
      simp only [hG]
      rw [← h2]
      refine h.lt_max hθ hζ ⟨?_, by linarith⟩
      have := hwle (α - 2 * Real.pi * (a - ι * b))
      rw [abs_of_neg h1] at hs
      linarith
    · refine h.lt_max hθ hζ ⟨by linarith, ?_⟩
      have := hwle α
      rw [abs_of_pos h1] at hs
      linarith
  have hcrit (α : ℝ) : deriv (G α) 0 = 0 := by
    have h1 : IsLocalMax (G α) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hw0] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have h2 : G α 0 = Bm := by
        simp only [hG, add_zero]
        exact h.eq_max α
      rw [h2]
      rcases eq_or_ne s 0 with rfl | hs0
      · exact h2.le
      · exact (hlt α s hs hs0).le
    exact h1.deriv_eq_zero
  have hslope (α : ℝ) (hα : α ∈ Icc 0 |lam|) (s : ℝ) (hs0 : s ≠ 0) (hs : |s| ≤ r) :
      deriv (G α) s * s < 0 := by
    have h1 : StrictAntiOn (deriv (G α)) (Icc (-r) r) := by
      have h2 : deriv (G α) = fun s => deriv (fieldOnLine ι B α) (c α + s) := funext (hshift α)
      have h3 : Continuous (deriv (G α)) := by
        rw [h2]
        exact (hg1.continuous.comp hcs).comp (by fun_prop : Continuous fun s : ℝ => (α, s))
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h3.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [h2, deriv_comp_const_add (f := deriv (fieldOnLine ι B α)) (c α) t]
      refine hball ?_ α hα
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨h4, h5⟩ := abs_le.mp hs
    have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
    rcases lt_or_gt_of_ne hs0 with h6 | h6
    · have h7 := h1 ⟨h4, h5⟩ h0 h6
      rw [hcrit] at h7
      exact mul_neg_of_pos_of_neg h7 h6
    · have h7 := h1 h0 ⟨h4, h5⟩ h6
      rw [hcrit] at h7
      exact mul_neg_of_neg_of_pos h7 h6
  -- the depth at the distance `r`
  have hdepth (s : ℝ) (hs : |s| = r) : ∃ ε > 0, ∀ α, ε ≤ Bm - G α s := by
    have h1 : Continuous fun α => Bm - G α s :=
      continuous_const.sub (hGc.comp (by fun_prop : Continuous fun α : ℝ => (α, s)))
    obtain ⟨α₂, -, h2⟩ := hKc.exists_isMinOn hKn h1.continuousOn
    refine ⟨Bm - G α₂ s, sub_pos.mpr (hlt α₂ s (by linarith) ?_), fun α => ?_⟩
    · intro h3
      rw [h3, abs_zero] at hs
      exact hr0.ne hs
    · obtain ⟨α', h3, h4, -⟩ := hred α
      rw [h4]
      exact h2 h3
  obtain ⟨ε₁, hε₁, h1⟩ := hdepth r (abs_of_pos hr0)
  obtain ⟨ε₂, hε₂, h2⟩ := hdepth (-r) (by rw [abs_neg, abs_of_pos hr0])
  refine ⟨r, hr0, √(min ε₁ ε₂), Real.sqrt_pos.mpr (lt_min hε₁ hε₂), fun α => ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith [hwle α]
  · intro s hs0 hs
    obtain ⟨α', h3, h4, -⟩ := hred α
    have h5 := hslope α' h3 s hs0 hs
    rw [← h4] at h5
    exact h5
  · rw [Real.sq_sqrt (lt_min hε₁ hε₂).le]
    exact (min_le_left _ _).trans (h1 α)
  · rw [Real.sq_sqrt (lt_min hε₁ hε₂).le]
    exact (min_le_right _ _).trans (h2 α)

end IsMaximumContour

/-- **The theorem of Cary and Shasharina.** On a surface with an irrational rotational transform let
the field strength be positive, analytic and omnigenous, with a contour of maximal field strength
that closes after `N` poloidal and `M` toroidal turns and has a single well on each field line
between successive maxima. Then the field strength is a function of `M θ - N ζ`. -/
theorem IsOmnigenous.isQuasisymmetric_of_analytic {H : ℝ} (homn : IsOmnigenous H ι B) (hH : H ≠ 0)
    (hB : AnalyticOnNhd ℝ (Function.uncurry B) univ) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (hι : Irrational ι) (hMN : IsCoprime M N) (h : IsMaximumContour ι Bm M N a b B c) :
    IsQuasisymmetric M N B := by
  have hπ := Real.pi_pos
  have hBs : ContDiff ℝ 2 (Function.uncurry B) :=
    (contDiff_iff_contDiffAt.mpr fun x => (hB x (mem_univ x)).contDiffAt)
  have hBc := hBs.continuous
  -- the two translations of the label
  set lam := 2 * Real.pi * (N - ι * M) with hlam
  set sig := 2 * Real.pi * (a - ι * b) with hsig
  have hint (x y : ℤ) (hxy : (x : ℝ) - ι * y = 0) : x = 0 ∧ y = 0 := by
    have hy : y = 0 := by
      by_contra hy
      have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
      refine hι ⟨(x : ℚ) / y, ?_⟩
      push_cast
      rw [div_eq_iff hy']
      linarith
    rw [hy, Int.cast_zero, mul_zero, sub_zero] at hxy
    exact ⟨by exact_mod_cast hxy, hy⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := hint N M ((mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne')
    rw [h1, h2] at hMN
    exact not_isCoprime_zero_zero hMN
  have hirr : Irrational (sig / lam) := by
    rintro ⟨x, hx⟩
    rw [eq_div_iff hlam0, hsig, hlam] at hx
    have h1 : (x : ℝ) * (N - ι * M) = a - ι * b := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linear_combination hx
    have hden : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have h2 : (x.num : ℝ) * (N - ι * M) = x.den * (a - ι * b) := by
      rw [← h1, ← mul_assoc, ← Rat.cast_natCast (α := ℝ) x.den, ← Rat.cast_mul,
        Rat.den_mul_eq_num, Rat.cast_intCast]
    obtain ⟨h3, h4⟩ := hint (x.num * N - x.den * a) (x.num * M - x.den * b) (by
      push_cast
      linear_combination h2)
    refine h.not_parallel (mul_left_cancel₀ (a := (x.den : ℤ))
      (by exact_mod_cast x.den_ne_zero) ?_)
    linear_combination (-M : ℤ) * h3 + N * h4
  have hirr2 : Irrational (2 * sig / lam) := by
    rw [mul_div_assoc]
    exact_mod_cast hirr.ratCast_mul (q := 2) two_ne_zero
  set d := nextMaximum ι a b c with hd
  set G : ℝ → ℝ → ℝ := fun α s => fieldOnLine ι B α (c α + s) with hG
  have hG0 (α : ℝ) : G α 0 = Bm := by
    simp only [hG, add_zero]
    exact h.eq_max α
  have hGa (α : ℝ) : AnalyticOnNhd ℝ (G α) univ := fun s _ => by
    have h1 : AnalyticAt ℝ (fun s : ℝ => (α + ι * (c α + s), c α + s)) s := by fun_prop
    exact (hB _ (mem_univ _)).comp h1
  have hGc : Continuous (Function.uncurry G) := by
    have := h.continuous
    exact (continuous_fieldOnLine hBc).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, c p.1 + p.2))
  have hGper (α s : ℝ) : G (α + lam) s = G α s := by
    have h1 := fieldOnLine_translate (ι := ι) hθ hζ N M α (c α + s)
    rw [← hlam] at h1
    simp only [hG]
    rw [h.closed α, ← h1]
    congr 1
    ring
  have hGnext (α s : ℝ) : fieldOnLine ι B α (d α + s) = G (α + sig) s :=
    fieldOnLine_nextMaximum hθ hζ a b c α s
  -- the analytic coordinate at the maximum on each field line
  obtain ⟨r, hr, ε, hε, hunif⟩ := h.exists_uniform hBs hlam0 hθ hζ
  have hcoord (α : ℝ) := exists_analytic_coordinate_of_max (hGa α) hr hε (hunif α).2.1
    (by
      have h1 : deriv (deriv (G α)) 0 = deriv (deriv (fieldOnLine ι B α)) (c α + 0) := by
        have h2 : deriv (G α) = fun s => deriv (fieldOnLine ι B α) (c α + s) :=
          funext fun s => deriv_comp_const_add (f := fieldOnLine ι B α) (c α) s
        rw [h2]
        exact deriv_comp_const_add (f := deriv (fieldOnLine ι B α)) (c α) 0
      rw [h1, add_zero]
      exact h.nondegenerate α)
    (by rw [hG0]; exact (hunif α).2.2.1) (by rw [hG0]; exact (hunif α).2.2.2)
  choose S hSa hS0 hS hSpos hSneg using hcoord
  have hmem0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hnegmem {x : ℝ} (hx : x ∈ Ioo (-ε) ε) : -x ∈ Ioo (-ε) ε :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- the distance of the turning points
  have hdist (α x : ℝ) (hx : x ∈ Ioo 0 ε) :
      (volume.restrict (Icc (c α) (d α))).real {ζ | fieldOnLine ι B α ζ < Bm - x ^ 2} =
        d α - c α + S (α + sig) (-x) - S α x := by
    have hx' : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨e, he, hanti, hmono⟩ := h.well α
    obtain ⟨h1, h2⟩ := hS α x hx'
    obtain ⟨h3, h4⟩ := hS (α + sig) (-x) (hnegmem hx')
    have h5 := hSpos α x hx
    have h6 := hSneg (α + sig) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h7 := (hunif α).1
    rw [hG0] at h2 h4
    have hp : c α ≤ c α + S α x := by linarith
    have hq : d α + S (α + sig) (-x) ≤ d α := by linarith
    have hpq : c α + S α x < d α + S (α + sig) (-x) := by linarith [h1.2, h3.1]
    have h8 (ζ : ℝ) (hz : ζ ∈ Icc (c α) (d α)) := sublevel_iff (y := Bm - x ^ 2) hanti hmono hp hpq
      hq h2 (by rw [hGnext, h4]; ring) hz
    rw [measureReal_restrict_apply' measurableSet_Icc]
    have h9 : {ζ | fieldOnLine ι B α ζ < Bm - x ^ 2} ∩ Icc (c α) (d α) =
        Ioo (c α + S α x) (d α + S (α + sig) (-x)) := by
      ext ζ
      constructor
      · rintro ⟨h10, h11⟩
        exact (h8 ζ h11).mp h10
      · intro h10
        have h11 : ζ ∈ Icc (c α) (d α) := ⟨hp.trans h10.1.le, h10.2.le.trans hq⟩
        exact ⟨(h8 ζ h11).mpr h10, h11⟩
    rw [h9, Real.volume_real_Ioo_of_le hpq.le]
    ring
  -- the relation extends to both signs, because all functions are analytic
  have hrel (α x : ℝ) (hx : x ∈ Ioo (-ε) ε) : d α - c α + S (α + sig) (-x) - S α x =
      d 0 - c 0 + S (0 + sig) (-x) - S 0 x := by
    have hla (α : ℝ) : AnalyticOnNhd ℝ (fun x => d α - c α + S (α + sig) (-x) - S α x)
        (Ioo (-ε) ε) := fun x hx =>
      (analyticAt_const.add (((hSa (α + sig) (-x) (hnegmem hx))).comp analyticAt_id.neg)).sub
        (hSa α x hx)
    refine (hla α).eqOn_of_preconnected_of_frequently_eq (hla 0) isPreconnected_Ioo hmem0 ?_ hx
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), d α - c α + S (α + sig) (-x) - S α x =
        d 0 - c 0 + S (0 + sig) (-x) - S 0 x := by
      filter_upwards [Ioo_mem_nhdsGT hε] with x hx
      rw [← hdist α x hx, ← hdist 0 x hx]
      exact h.volume_sublevel_eq hBc hpos hθ hζ hH homn (by nlinarith [hx.1]) α 0
    exact h1.frequently.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hgap (α : ℝ) : d α - c α = d 0 - c 0 := by
    simpa [hS0] using hrel α 0 hmem0
  -- after two steps the coordinate is the same
  have hSper (α x : ℝ) (hx : x ∈ Ioo (-ε) ε) : S (α + 2 * sig) x = S α x := by
    have h1 (α : ℝ) : S (α + 2 * sig) x = S α x + (S (0 + sig) (-x) - S 0 x +
        (S (0 + sig) x - S 0 (-x))) := by
      have h2 := hrel α x hx
      have h3 := hrel (α + sig) (-x) (hnegmem hx)
      rw [neg_neg, show α + sig + sig = α + 2 * sig by ring] at h3
      linarith [hgap α, hgap (α + sig)]
    set v := S (0 + sig) (-x) - S 0 x + (S (0 + sig) x - S 0 (-x)) with hv
    have h4 (n : ℕ) : S (α + n * (2 * sig)) x = S α x + n * v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h1, ih]
        ring
    have h5 : v = 0 := eq_zero_of_bounded (x := S α x) (C := r) fun n => by
      rw [← h4 n, abs_le]
      exact ⟨(hS _ x hx).1.1.le, (hS _ x hx).1.2.le⟩
    rw [h1, h5, add_zero]
  -- the field strength as a function of the distance from the contour
  have hG2 (α s : ℝ) : G (α + 2 * sig) s = G α s := by
    refine congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (hGa _) (hGa α) ?_) s
    have h1 : Tendsto (S α) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h2 := (hSa α 0 hmem0).continuousAt.tendsto
        rw [hS0] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε] with x hx
        exact (hSpos α x hx).ne'
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with x hx
    have hx' : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1], hx.2⟩
    have h3 := (hS (α + 2 * sig) x hx').2
    rw [hSper α x hx', hG0] at h3
    rw [h3, (hS α x hx').2, hG0]
  have hGconst (α s : ℝ) : G α s = G 0 s :=
    const_of_two_periods (f := fun α => G α s)
      (hGc.comp (by fun_prop : Continuous fun α : ℝ => (α, s))) hirr2 (fun α => hG2 α s)
      (fun α => hGper α s) α
  -- the contour is straight
  set κ := 2 * Real.pi * M / lam with hκ
  have hκl : κ * lam = 2 * Real.pi * M := div_mul_cancel₀ _ hlam0
  set q : ℝ → ℝ := fun α => c α - κ * α with hq
  have hqc : Continuous q := h.continuous.sub (by fun_prop)
  have hqper : Function.Periodic q lam := fun α => by
    simp only [hq]
    rw [h.closed α, mul_add, hκl]
    ring
  have hqstep (α : ℝ) : q (α + sig) = q α + (q sig - q 0) := by
    have h1 := hgap α
    simp only [hd, nextMaximum, ← hsig, zero_add] at h1
    simp only [hq]
    linear_combination h1
  have hqbound : ∃ C, ∀ α, |q α| ≤ C := by
    have h1 : Function.Periodic q |lam| := by
      rcases abs_choice lam with h2 | h2 <;> rw [h2]
      exacts [hqper, hqper.neg]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := |lam|)).exists_bound_of_continuousOn
      hqc.continuousOn
    refine ⟨C, fun α => ?_⟩
    obtain ⟨α', h2, h3⟩ := h1.exists_mem_Ico₀ (abs_pos.mpr hlam0) α
    rw [h3]
    exact hC α' (Ico_subset_Icc_self h2)
  have hqsig : Function.Periodic q sig := by
    obtain ⟨C, hC⟩ := hqbound
    have h1 (n : ℕ) : q (n * sig) = q 0 + n * (q sig - q 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hqstep, ih]
        ring
    have h2 : q sig - q 0 = 0 := eq_zero_of_bounded (x := q 0) (C := C) fun n => by
      rw [← h1 n]
      exact hC _
    exact fun α => by rw [hqstep, h2, add_zero]
  have hqconst := const_of_two_periods hqc hirr hqsig hqper
  have hcα (α : ℝ) : c α = c 0 + κ * α := by
    have h1 := hqconst α
    simp only [hq, mul_zero, sub_zero] at h1
    linarith
  -- the direction of the contour
  have hBG (θ ζ : ℝ) : B θ ζ = G 0 (ζ - c 0 - κ * (θ - ι * ζ)) := by
    rw [← hGconst (θ - ι * ζ)]
    simp only [hG, fieldOnLine]
    rw [hcα (θ - ι * ζ)]
    congr 1 <;> ring
  refine (isQuasisymmetric_iff hMN hθ hζ).mpr fun θ ζ s => ?_
  rw [hBG, hBG θ ζ]
  congr 1
  have h1 : κ * (N - ι * M) = M := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    rw [← hκl, hlam]
    ring
  linear_combination (-s) * h1

/-!

## E. An example of the contour

-/

/-- The field strength `2 + cos ζ` satisfies the assumptions. The contour is `ζ = 0`, and the next
maximum on each field line is at `ζ = 2 π`. -/
lemma isMaximumContour_cos (ι : ℝ) :
    IsMaximumContour ι 3 0 1 0 (-1) (fun _ ζ => 2 + Real.cos ζ) fun _ => 0 := by
  have hn (α : ℝ) : nextMaximum ι 0 (-1) (fun _ => 0) α = 2 * Real.pi := by
    simp [nextMaximum]
  have hf (α : ℝ) : fieldOnLine ι (fun _ ζ => 2 + Real.cos ζ) α = fun ζ => 2 + Real.cos ζ := rfl
  refine ⟨continuous_const, fun α => by simp, by simp, fun α => ?_, fun α => ?_, fun α => ?_,
    fun α => ?_⟩
  · rw [hn]
    positivity
  · simp only [hf, Real.cos_zero]
    norm_num
  · rw [hn, hf]
    refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, fun x hx y hy hxy => ?_,
      fun x hx y hy hxy => ?_⟩
    · simpa using Real.strictAntiOn_cos hx hy hxy
    · have h := Real.strictAntiOn_cos (a := 2 * Real.pi - y) (b := 2 * Real.pi - x)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (by linarith)
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h
      simpa using h
  · have h1 : deriv (fun ζ => 2 + Real.cos ζ) = fun ζ => -Real.sin ζ := by
      funext ζ
      simp
    rw [hf, h1]
    simp

end Plasma
