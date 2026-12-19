/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.Omnigenity
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Alpha.Mathematics.ForMathlib.AbelSublevel
import Alpha.Mathematics.ForMathlib.AnalyticMaximum
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.IntermediateValue

/-!

# Analytic omnigenous fields

An analytic field without mean radial drift is quasisymmetric.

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

/-- A bounded function that changes by the same amount in each step `σ` has the period `σ`. -/
private lemma periodic_of_add_const {f : ℝ → ℝ} {σ v C : ℝ} (h : ∀ α, f (α + σ) = f α + v)
    (hC : ∀ α, |f α| ≤ C) : Function.Periodic f σ := by
  have h1 (n : ℕ) : f (n * σ) = f 0 + n * v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, h, ih]
      ring
  have h2 : v = 0 := eq_zero_of_bounded (x := f 0) (C := C) fun n => by
    rw [← h1 n]
    exact hC _
  exact fun α => by rw [h, h2, add_zero]

/-- For an irrational number `ι` the numbers `1` and `ι` are independent over the integers. -/
private lemma eq_zero_of_sub_mul_eq_zero {ι : ℝ} (hι : Irrational ι) {x y : ℤ}
    (hxy : (x : ℝ) - ι * y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    refine hι ⟨(x : ℚ) / y, ?_⟩
    push_cast
    rw [div_eq_iff hy']
    linarith
  rw [hy, Int.cast_zero, mul_zero, sub_zero] at hxy
  exact ⟨by exact_mod_cast hxy, hy⟩

/-- The translation of the label along a closed contour is not zero. -/
private lemma translation_ne_zero {ι : ℝ} (hι : Irrational ι) {M N : ℤ} (hMN : IsCoprime M N) :
    2 * Real.pi * (N - ι * M) ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := eq_zero_of_sub_mul_eq_zero hι
    ((mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne')
  rw [h1, h2] at hMN
  exact not_isCoprime_zero_zero hMN

/-- The translations of the label by `a` poloidal and `b` toroidal turns and by `N` poloidal and `M`
toroidal turns have an irrational ratio if the turns are not parallel. -/
private lemma irrational_translation_ratio {ι : ℝ} (hι : Irrational ι) {M N a b : ℤ}
    (hab : a * M ≠ b * N) (hlam0 : 2 * Real.pi * (N - ι * M) ≠ 0) :
    Irrational (2 * Real.pi * (a - ι * b) / (2 * Real.pi * (N - ι * M))) := by
  rintro ⟨x, hx⟩
  rw [eq_div_iff hlam0] at hx
  have h1 : (x : ℝ) * (N - ι * M) = a - ι * b := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination hx
  have h2 : (x.num : ℝ) * (N - ι * M) = x.den * (a - ι * b) := by
    rw [← h1, ← mul_assoc, ← Rat.cast_natCast (α := ℝ) x.den, ← Rat.cast_mul,
      Rat.den_mul_eq_num, Rat.cast_intCast]
  obtain ⟨h3, h4⟩ := eq_zero_of_sub_mul_eq_zero hι (x := x.num * N - x.den * a)
    (y := x.num * M - x.den * b) (by
      push_cast
      linear_combination h2)
  refine hab (mul_left_cancel₀ (a := (x.den : ℤ)) (by exact_mod_cast x.den_ne_zero) ?_)
  linear_combination (-M : ℤ) * h3 + N * h4

/-- The second derivative of a function of a shifted variable. -/
private lemma deriv_deriv_comp_const_add (g : ℝ → ℝ) (x s : ℝ) :
    deriv (deriv fun s => g (x + s)) s = deriv (deriv g) (x + s) := by
  have h : (deriv fun s => g (x + s)) = fun s => deriv g (x + s) :=
    funext fun s => deriv_comp_const_add (f := g) x s
  rw [h]
  exact deriv_comp_const_add (f := deriv g) x s

/-- A function with a critical point at `0` and a negative second derivative for `|s| < ρ` increases
before this point and decreases after it. -/
private lemma deriv_mul_neg_of_deriv_deriv_neg {g : ℝ → ℝ} {ρ s : ℝ} (hg : Continuous (deriv g))
    (h0 : deriv g 0 = 0) (hdd : ∀ t, |t| < ρ → deriv (deriv g) t < 0) (hs0 : s ≠ 0)
    (hs : |s| < ρ) : deriv g s * s < 0 := by
  have h1 : StrictAntiOn (deriv g) (Ioo (-ρ) ρ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hg.continuousOn fun t ht => ?_
    rw [interior_Ioo] at ht
    exact hdd t (abs_lt.mpr ht)
  have hρ : 0 < ρ := (abs_nonneg s).trans_lt hs
  have h2 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  rcases lt_or_gt_of_ne hs0 with h3 | h3
  · have h4 := h1 (abs_lt.mp hs) h2 h3
    rw [h0] at h4
    exact mul_neg_of_pos_of_neg h4 h3
  · have h4 := h1 h2 (abs_lt.mp hs) h3
    rw [h0] at h4
    exact mul_neg_of_neg_of_pos h4 h3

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

/-- The minimum of a single well lies between two points with the same value. -/
private lemma minimum_mem_Ioo {g : ℝ → ℝ} {c d e p q y : ℝ} (hanti : StrictAntiOn g (Icc c e))
    (hmono : StrictMonoOn g (Icc e d)) (hp : c ≤ p) (hpq : p < q) (hq : q ≤ d) (hgp : g p = y)
    (hgq : g q = y) : e ∈ Ioo p q := by
  have hpe : p < e := by
    by_contra h
    exact (hmono ⟨not_lt.mp h, hpq.le.trans hq⟩ ⟨(not_lt.mp h).trans hpq.le, hq⟩ hpq).ne
      (hgp.trans hgq.symm)
  have heq : e < q := by
    by_contra h
    exact (hanti ⟨hp, hpe.le⟩ ⟨hp.trans hpq.le, not_lt.mp h⟩ hpq).ne (hgq.trans hgp.symm)
  exact ⟨hpe, heq⟩

/-- The two endpoints of the interval with the field strength below `y`, and the interval. -/
private lemma sublevel_iff {g : ℝ → ℝ} {c d e p q y : ℝ} (hanti : StrictAntiOn g (Icc c e))
    (hmono : StrictMonoOn g (Icc e d)) (hp : c ≤ p) (hpq : p < q) (hq : q ≤ d) (hgp : g p = y)
    (hgq : g q = y) {ζ : ℝ} (hζ : ζ ∈ Icc c d) : g ζ < y ↔ ζ ∈ Ioo p q := by
  obtain ⟨hpe, heq⟩ := minimum_mem_Ioo hanti hmono hp hpq hq hgp hgq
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

/-- In a single well the values outside the interval between two points with the value `y` are above
`y`. -/
private lemma lt_of_notMem_Icc {g : ℝ → ℝ} {c d e p q y : ℝ} (hanti : StrictAntiOn g (Icc c e))
    (hmono : StrictMonoOn g (Icc e d)) (hp : c ≤ p) (hpq : p < q) (hq : q ≤ d) (hgp : g p = y)
    (hgq : g q = y) {ζ : ℝ} (hζ : ζ ∈ Icc c d) (hζ' : ζ ∉ Icc p q) : y < g ζ := by
  obtain ⟨hpe, heq⟩ := minimum_mem_Ioo hanti hmono hp hpq hq hgp hgq
  rw [mem_Icc, not_and_or, not_le, not_le] at hζ'
  rcases hζ' with h | h
  · rw [← hgp]
    exact hanti ⟨hζ.1, (h.trans hpe).le⟩ ⟨hp, hpe.le⟩ h
  · rw [← hgq]
    exact hmono ⟨heq.le, hq⟩ ⟨(heq.trans h).le, hζ.2⟩ h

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

/-- Let `p < q` be the ends of intervals that depend on a parameter. If each inner point and each
outer point of the interval for `α₀` keeps this property for nearby parameters then the ends are
continuous at `α₀`. -/
private lemma continuousAt_endpoints {p q : ℝ → ℝ} {α₀ c d : ℝ} (h1 : c < p α₀)
    (h2 : p α₀ < q α₀) (h3 : q α₀ < d)
    (hin : ∀ ζ ∈ Ioo (p α₀) (q α₀), ∀ᶠ α in 𝓝 α₀, ζ ∈ Ioo (p α) (q α))
    (hout : ∀ ζ ∈ Ioo c d, ζ ∉ Icc (p α₀) (q α₀) → ∀ᶠ α in 𝓝 α₀, ζ ∉ Ioo (p α) (q α)) :
    ContinuousAt p α₀ ∧ ContinuousAt q α₀ := by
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

/-- A continuous function is constant if it vanishes outside an open set and takes equal values at
the ends of each interval in this set. -/
private lemma eq_of_eq_on_Icc {Φ : ℝ → ℝ} {U : Set ℝ} (hΦc : Continuous Φ) (hUo : IsOpen U)
    (hzero : ∀ α ∉ U, Φ α = 0)
    (hseg : ∀ α₀ α₁, α₀ ≤ α₁ → Icc α₀ α₁ ⊆ U → Φ α₀ = Φ α₁) (α β : ℝ) : Φ α = Φ β := by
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
  by_cases h1 : Φ α = 0
  · by_cases h2 : Φ β = 0
    · rw [h1, h2]
    · exact key β α h2
  · exact (key α β h1).symm

/-- The integral over the well depends continuously on the field line. -/
private lemma continuous_wellIntegral (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (hpos : ∀ θ ζ, 0 < B θ ζ) (y : ℝ) :
    Continuous fun α => wellIntegral ι a b B c α y := by
  have hgc := continuous_fieldOnLine (ι := ι) hB
  have hF : Continuous (Function.uncurry fun α ζ =>
      √(y - fieldOnLine ι B α ζ) / fieldOnLine ι B α ζ) :=
    ((continuous_const.sub hgc).sqrt).div hgc fun p => (hpos _ _).ne'
  have h1 : (fun α => wellIntegral ι a b B c α y) = fun α =>
      (∫ ζ in (0 : ℝ)..nextMaximum ι a b c α, √(y - fieldOnLine ι B α ζ) /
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
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF
    h.continuous_nextMaximum).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF
      h.continuous)

/-- The field lines with a field strength below `y` in the well form an open set. -/
private lemma isOpen_lines_lt (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (y : ℝ) :
    IsOpen {α | ∃ ζ ∈ Ioo (c α) (nextMaximum ι a b c α), fieldOnLine ι B α ζ < y} := by
  have hgc := continuous_fieldOnLine (ι := ι) hB
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨ζ, hz, hzy⟩
  have h1 : ContinuousAt (fun α => fieldOnLine ι B α ζ) α :=
    (hgc.comp (by fun_prop : Continuous fun α : ℝ => (α, ζ))).continuousAt
  filter_upwards [h.continuous.continuousAt.eventually (gt_mem_nhds hz.1),
    h.continuous_nextMaximum.continuousAt.eventually (lt_mem_nhds hz.2),
    h1.eventually (gt_mem_nhds hzy)]
    with α' h2 h3 h4
  exact ⟨ζ, ⟨h2, h3⟩, h4⟩

/-- The integral vanishes on a field line without a field strength below `y` in the well. -/
private lemma wellIntegral_eq_zero (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {y : ℝ} (hy : y < Bm) {α : ℝ}
    (hα : ¬∃ ζ ∈ Ioo (c α) (nextMaximum ι a b c α), fieldOnLine ι B α ζ < y) :
    wellIntegral ι a b B c α y = 0 := by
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

/-- The turning points `p` and `q` depend continuously on the field line. -/
private lemma continuousAt_turningPoints (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) {y α₀ : ℝ} {p q : ℝ → ℝ} (hcp : c α₀ < p α₀)
    (hpq : p α₀ < q α₀) (hqd : q α₀ < nextMaximum ι a b c α₀)
    (hpy : fieldOnLine ι B α₀ (p α₀) = y) (hqy : fieldOnLine ι B α₀ (q α₀) = y)
    (hiff : ∀ᶠ α in 𝓝 α₀, ∀ ζ ∈ Icc (c α) (nextMaximum ι a b c α),
      fieldOnLine ι B α ζ < y ↔ ζ ∈ Ioo (p α) (q α)) :
    ContinuousAt p α₀ ∧ ContinuousAt q α₀ := by
  have hg (ζ : ℝ) : ContinuousAt (fun α => fieldOnLine ι B α ζ) α₀ :=
    ((continuous_fieldOnLine hB).comp
      (by fun_prop : Continuous fun α : ℝ => (α, ζ))).continuousAt
  have hcc := h.continuous.continuousAt (x := α₀)
  have hdc := h.continuous_nextMaximum.continuousAt (x := α₀)
  obtain ⟨e, -, hanti, hmono⟩ := h.well α₀
  refine continuousAt_endpoints hcp hpq hqd (fun ζ hz => ?_) fun ζ hz hz' => ?_
  · have hz' : ζ ∈ Ioo (c α₀) (nextMaximum ι a b c α₀) := ⟨hcp.trans hz.1, hz.2.trans hqd⟩
    have h1 := (hiff.self_of_nhds ζ (Ioo_subset_Icc_self hz')).mpr hz
    filter_upwards [hiff, hcc.eventually (gt_mem_nhds hz'.1), hdc.eventually (lt_mem_nhds hz'.2),
      (hg ζ).eventually (gt_mem_nhds h1)] with α h2 h3 h4 h5
    exact (h2 ζ ⟨h3.le, h4.le⟩).mp h5
  · have h1 := lt_of_notMem_Icc hanti hmono hcp.le hpq hqd.le hpy hqy (Ioo_subset_Icc_self hz) hz'
    filter_upwards [hiff, hcc.eventually (gt_mem_nhds hz.1), hdc.eventually (lt_mem_nhds hz.2),
      (hg ζ).eventually (lt_mem_nhds h1)] with α h2 h3 h4 h5 h6
    exact h5.not_gt ((h2 ζ ⟨h3.le, h4.le⟩).mpr h6)

/-- The integral takes the same value at the ends of an interval of field lines that all have a
field strength below `y` in the well. -/
private lemma wellIntegral_eq_of_Icc (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B))
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {H : ℝ} (hH : H ≠ 0) (homn : IsOmnigenous H ι B) {y : ℝ} (hy : y < Bm) {α₀ α₁ : ℝ}
    (hle : α₀ ≤ α₁)
    (hsub : Icc α₀ α₁ ⊆ {α | ∃ ζ ∈ Ioo (c α) (nextMaximum ι a b c α), fieldOnLine ι B α ζ < y}) :
    wellIntegral ι a b B c α₀ y = wellIntegral ι a b B c α₁ y := by
  set U : Set ℝ := {α | ∃ ζ ∈ Ioo (c α) (nextMaximum ι a b c α), fieldOnLine ι B α ζ < y}
  choose! p q hcp hpq hqd hpy hqy hiff using fun α (hα : α ∈ U) => h.exists_turning hB hθ hζ hy hα
  have hcont (α₀ : ℝ) (hα₀ : α₀ ∈ U) : ContinuousAt p α₀ ∧ ContinuousAt q α₀ :=
    h.continuousAt_turningPoints hB (hcp α₀ hα₀) (hpq α₀ hα₀) (hqd α₀ hα₀) (hpy α₀ hα₀)
      (hqy α₀ hα₀) (by filter_upwards [(h.isOpen_lines_lt hB y).mem_nhds hα₀] using hiff)
  have h1 := homn 1 y 1 one_pos one_pos α₀ α₁ hle p q
    (fun α hα => (hcont α (hsub hα)).1.continuousWithinAt)
    (fun α hα => (hcont α (hsub hα)).2.continuousWithinAt) fun α hα => by
      have hα' := hsub hα
      refine ⟨hpq α hα', by rw [one_mul]; exact hpy α hα', by rw [one_mul]; exact hqy α hα',
        fun ζ hz => ?_⟩
      rw [one_mul]
      exact (hiff α hα' ζ ⟨((hcp α hα').trans hz.1).le, (hz.2.trans (hqd α hα')).le⟩).mpr hz
  have h2 (α : ℝ) (hα : α ∈ U) : lineAction 1 y 1 H (fun ζ => B (α + ι * ζ) ζ) (p α) (q α) =
      2 * √2 * H * wellIntegral ι a b B c α y :=
    lineAction_eq H (hcp α hα).le (hqd α hα).le (hiff α hα)
  rw [h2 α₀ (hsub (left_mem_Icc.mpr hle)), h2 α₁ (hsub (right_mem_Icc.mpr hle))] at h1
  exact mul_left_cancel₀ (by positivity) h1

/-- **The second invariant is the same on all field lines.** The definition of omnigenity compares
field lines that are connected by a continuous family of wells. Here the depth of the well could
vary with the field line. For a fixed energy the invariant is continuous and it is constant where it
is not zero, so that all wells have the same depth. -/
lemma wellIntegral_eq (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {H : ℝ} (hH : H ≠ 0) (homn : IsOmnigenous H ι B) {y : ℝ} (hy : y < Bm) (α β : ℝ) :
    wellIntegral ι a b B c α y = wellIntegral ι a b B c β y :=
  eq_of_eq_on_Icc (h.continuous_wellIntegral hB hpos y) (h.isOpen_lines_lt hB y)
    (fun _ hα => h.wellIntegral_eq_zero hθ hζ hy hα)
    (fun _ _ hle hsub => h.wellIntegral_eq_of_Icc hB hθ hζ hH homn hy hle hsub) α β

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

/-- The field strength at a given distance from the contour has the same value after the contour
closes. -/
private lemma fieldOnLine_closed (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (α s : ℝ) : fieldOnLine ι B (α + 2 * Real.pi * (N - ι * M))
      (c (α + 2 * Real.pi * (N - ι * M)) + s) = fieldOnLine ι B α (c α + s) := by
  rw [h.closed α, ← fieldOnLine_translate (ι := ι) hθ hζ N M α (c α + s)]
  congr 1
  ring

/-- Each field line is equivalent to one with a label in a compact interval. -/
private lemma exists_mem_Icc (h : IsMaximumContour ι Bm M N a b B c)
    (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (α : ℝ) : ∃ α' ∈ Icc 0 |2 * Real.pi * (N - ι * M)|,
      (fun s => fieldOnLine ι B α (c α + s)) = (fun s => fieldOnLine ι B α' (c α' + s)) ∧
        nextMaximum ι a b c α - c α = nextMaximum ι a b c α' - c α' := by
  set d := nextMaximum ι a b c with hd
  set lam := 2 * Real.pi * (N - ι * M) with hlamd
  have hperd (α : ℝ) : d (α + lam) - c (α + lam) = d α - c α := by
    have h1 := h.closed (α + 2 * Real.pi * (a - ι * b))
    have h2 := h.closed α
    simp only [hd, nextMaximum]
    rw [add_right_comm, h1, h2]
    ring
  set F : ℝ → (ℝ → ℝ) × ℝ := fun α => (fun s => fieldOnLine ι B α (c α + s), d α - c α) with hF
  have hperF : Function.Periodic F |lam| := by
    have h1 : Function.Periodic F lam := fun α =>
      Prod.ext (funext (h.fieldOnLine_closed hθ hζ α)) (hperd α)
    rcases abs_choice lam with h2 | h2 <;> rw [h2]
    exacts [h1, h1.neg]
  obtain ⟨α', h1, h2⟩ := hperF.exists_mem_Ico₀ (abs_pos.mpr hlam) α
  exact ⟨α', Ico_subset_Icc_self h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- The distance between successive maxima has a positive lower bound. -/
private lemma exists_le_gap (h : IsMaximumContour ι Bm M N a b B c)
    (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ w > 0, ∀ α, w ≤ nextMaximum ι a b c α - c α := by
  obtain ⟨α₁, -, hα₁⟩ := (isCompact_Icc (a := 0) (b := |2 * Real.pi * (N - ι * M)|)).exists_isMinOn
    ⟨0, le_rfl, abs_nonneg _⟩ (h.continuous_nextMaximum.sub h.continuous).continuousOn
  refine ⟨nextMaximum ι a b c α₁ - c α₁, sub_pos.mpr (h.lt_next α₁), fun α => ?_⟩
  obtain ⟨α', h1, -, h2⟩ := h.exists_mem_Icc hlam hθ hζ α
  rw [h2]
  exact hα₁ h1

/-- Near the contour, on both sides, the field strength is below its maximum. -/
private lemma fieldOnLine_add_lt (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {w : ℝ} (hw : ∀ α, w ≤ nextMaximum ι a b c α - c α) (α : ℝ) {s : ℝ} (hs : |s| < w)
    (hs0 : s ≠ 0) : fieldOnLine ι B α (c α + s) < Bm := by
  rcases lt_or_gt_of_ne hs0 with h1 | h1
  · have h2 := fieldOnLine_nextMaximum (ι := ι) hθ hζ a b c (α - 2 * Real.pi * (a - ι * b)) s
    rw [sub_add_cancel] at h2
    rw [← h2]
    refine h.lt_max hθ hζ ⟨?_, by linarith⟩
    have := hw (α - 2 * Real.pi * (a - ι * b))
    rw [abs_of_neg h1] at hs
    linarith
  · refine h.lt_max hθ hζ ⟨by linarith, ?_⟩
    have := hw α
    rw [abs_of_pos h1] at hs
    linarith

/-- The derivative of the field strength along the field line vanishes on the contour. -/
private lemma deriv_fieldOnLine_eq_zero (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {w : ℝ} (hw0 : 0 < w) (hw : ∀ α, w ≤ nextMaximum ι a b c α - c α) (α : ℝ) :
    deriv (fun s => fieldOnLine ι B α (c α + s)) 0 = 0 := by
  have h1 : IsLocalMax (fun s => fieldOnLine ι B α (c α + s)) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hw0] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [add_zero, h.eq_max α]
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [add_zero, h.eq_max α]
    · exact (h.fieldOnLine_add_lt hθ hζ hw α hs hs0).le
  exact h1.deriv_eq_zero

/-- The second derivative along the field lines is negative in a strip around the contour. -/
private lemma exists_strip (h : IsMaximumContour ι Bm M N a b B c)
    (hB : ContDiff ℝ 2 (Function.uncurry B)) (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ ρ > 0, ∀ α s, |s| < ρ →
      deriv (deriv fun s => fieldOnLine ι B α (c α + s)) s < 0 := by
  have hgs : ContDiff ℝ 2 (Function.uncurry (fieldOnLine ι B)) :=
    hB.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 + ι * p.2, p.2))
  have hg1 : ContDiff ℝ 1 (Function.uncurry fun α ζ => deriv (fieldOnLine ι B α) ζ) :=
    contDiff_deriv_snd (n := 1) (by rwa [one_add_one_eq_two])
  have hg2 : Continuous (Function.uncurry fun α ζ => deriv (deriv (fieldOnLine ι B α)) ζ) :=
    (contDiff_deriv_snd (n := 0) (f := fun α ζ => deriv (fieldOnLine ι B α) ζ)
      (by simpa using hg1)).continuous
  have hc := h.continuous
  have hG'' : Continuous fun q : ℝ × ℝ => deriv (deriv (fieldOnLine ι B q.2)) (c q.2 + q.1) :=
    hg2.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, c q.2 + q.1))
  have hstrip : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ α ∈ Icc 0 |2 * Real.pi * (N - ι * M)|,
      deriv (deriv (fieldOnLine ι B α)) (c α + s) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s α => deriv (deriv (fieldOnLine ι B α)) (c α + s) < 0) fun α _ => ?_
    refine hG''.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using h.nondegenerate α
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hstrip
  refine ⟨ρ, hρ, fun α s hs => ?_⟩
  obtain ⟨α', h1, h2, -⟩ := h.exists_mem_Icc hlam hθ hζ α
  rw [h2, deriv_deriv_comp_const_add]
  exact hball (by rwa [Real.dist_eq, sub_zero]) α' h1

/-- At a given small distance from the contour the field strength is below its maximum by a positive
amount that does not depend on the field line. -/
private lemma exists_depth (h : IsMaximumContour ι Bm M N a b B c)
    (hB : Continuous (Function.uncurry B)) (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    {w s : ℝ} (hw : ∀ α, w ≤ nextMaximum ι a b c α - c α) (hs : |s| < w) (hs0 : s ≠ 0) :
    ∃ ε > 0, ∀ α, ε ≤ Bm - fieldOnLine ι B α (c α + s) := by
  have hc := h.continuous
  have h1 : Continuous fun α => Bm - fieldOnLine ι B α (c α + s) :=
    continuous_const.sub ((continuous_fieldOnLine hB).comp
      (by fun_prop : Continuous fun α : ℝ => (α, c α + s)))
  obtain ⟨α₂, -, h2⟩ := (isCompact_Icc (a := 0) (b := |2 * Real.pi * (N - ι * M)|)).exists_isMinOn
    ⟨0, le_rfl, abs_nonneg _⟩ h1.continuousOn
  refine ⟨_, sub_pos.mpr (h.fieldOnLine_add_lt hθ hζ hw α₂ hs hs0), fun α => ?_⟩
  obtain ⟨α', h3, h4, -⟩ := h.exists_mem_Icc hlam hθ hζ α
  rw [congrFun h4 s]
  exact h2 h3

/-- Uniform bounds near the contour: a distance `r` and a depth `ε²`. -/
private lemma exists_uniform (h : IsMaximumContour ι Bm M N a b B c)
    (hB : ContDiff ℝ 2 (Function.uncurry B)) (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ r > 0, ∃ ε > 0, ∀ α, 2 * r < nextMaximum ι a b c α - c α ∧
      (∀ s, s ≠ 0 → |s| ≤ r → deriv (fun s => fieldOnLine ι B α (c α + s)) s * s < 0) ∧
      ε ^ 2 ≤ Bm - fieldOnLine ι B α (c α + r) ∧
        ε ^ 2 ≤ Bm - fieldOnLine ι B α (c α + -r) := by
  have hgs : ContDiff ℝ 2 (Function.uncurry (fieldOnLine ι B)) :=
    hB.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 + ι * p.2, p.2))
  obtain ⟨w, hw0, hw⟩ := h.exists_le_gap hlam hθ hζ
  obtain ⟨ρ, hρ, hstrip⟩ := h.exists_strip hB hlam hθ hζ
  set r := min (ρ / 2) (w / 3) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrρ : r ≤ ρ / 2 := min_le_left _ _
  have hrw : r ≤ w / 3 := min_le_right _ _
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_depth hB.continuous hlam hθ hζ hw (s := r)
    (by rw [abs_of_pos hr0]; linarith) hr0.ne'
  obtain ⟨ε₂, hε₂, h2⟩ := h.exists_depth hB.continuous hlam hθ hζ hw (s := -r)
    (by rw [abs_neg, abs_of_pos hr0]; linarith) (neg_ne_zero.mpr hr0.ne')
  refine ⟨r, hr0, √(min ε₁ ε₂), Real.sqrt_pos.mpr (lt_min hε₁ hε₂), fun α => ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith [hw α]
  · intro s hs0 hs
    have h3 : ContDiff ℝ 2 fun s => fieldOnLine ι B α (c α + s) :=
      hgs.comp (by fun_prop : ContDiff ℝ 2 fun s : ℝ => (α, c α + s))
    exact deriv_mul_neg_of_deriv_deriv_neg (h3.continuous_deriv one_le_two)
      (h.deriv_fieldOnLine_eq_zero hθ hζ hw0 hw α) (hstrip α) hs0 (by linarith)
  · rw [Real.sq_sqrt (lt_min hε₁ hε₂).le]
    exact (min_le_left _ _).trans (h1 α)
  · rw [Real.sq_sqrt (lt_min hε₁ hε₂).le]
    exact (min_le_right _ _).trans (h2 α)

/-- If the distance between successive maxima is the same on all field lines and the two
translations of the label have an irrational ratio then the contour is a straight line. -/
private lemma eq_linear (h : IsMaximumContour ι Bm M N a b B c)
    (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hirr : Irrational (2 * Real.pi * (a - ι * b) / (2 * Real.pi * (N - ι * M))))
    (hgap : ∀ α, nextMaximum ι a b c α - c α = nextMaximum ι a b c 0 - c 0) (α : ℝ) :
    c α = c 0 + 2 * Real.pi * M / (2 * Real.pi * (N - ι * M)) * α := by
  set lam := 2 * Real.pi * (N - ι * M)
  set sig := 2 * Real.pi * (a - ι * b) with hsig
  set κ := 2 * Real.pi * M / lam
  have hκl : κ * lam = 2 * Real.pi * M := div_mul_cancel₀ _ hlam
  -- the deviation from the straight line has two periods
  set q : ℝ → ℝ := fun α => c α - κ * α with hq
  have hqc : Continuous q := h.continuous.sub (by fun_prop)
  have hqper : Function.Periodic q lam := fun α => by
    simp only [hq]
    rw [h.closed α, mul_add, hκl]
    ring
  have hqstep (α : ℝ) : q (α + sig) = q α + (q sig - q 0) := by
    have h1 := hgap α
    simp only [nextMaximum, ← hsig, zero_add] at h1
    simp only [hq]
    linear_combination h1
  obtain ⟨C, hC⟩ := (hqper.isBounded_of_continuous hlam hqc).exists_norm_le
  have h1 := const_of_two_periods hqc hirr
    (periodic_of_add_const hqstep fun α => hC _ ⟨α, rfl⟩) hqper α
  simp only [hq, mul_zero, sub_zero] at h1
  linarith

end IsMaximumContour

/-- The function `S α` is an analytic coordinate at the maximum `ζ = c(α)` on each field line `α`.
At the distance `S α x` from the maximum the field strength is `Bm - x²`, so that the values at `x`
and `-x` are the turning points on the two sides of the maximum. The range of `x` is the same for
all field lines. -/
private structure IsTurningCoordinate (ι Bm : ℝ) (a b : ℤ) (B : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (r ε : ℝ)
    (S : ℝ → ℝ → ℝ) : Prop where
  /-- The range of the parameter is not empty. -/
  pos : 0 < ε
  /-- The turning points near successive maxima do not overlap. -/
  lt_gap : ∀ α, 2 * r < nextMaximum ι a b c α - c α
  /-- The coordinate is analytic. -/
  analytic : ∀ α, AnalyticOnNhd ℝ (S α) (Ioo (-ε) ε)
  /-- The maximum is at `x = 0`. -/
  map_zero : ∀ α, S α 0 = 0
  /-- The turning points are at a distance less than `r` from the maximum. -/
  mem : ∀ α, ∀ x ∈ Ioo (-ε) ε, S α x ∈ Ioo (-r) r
  /-- The field strength at the turning points. -/
  field : ∀ α, ∀ x ∈ Ioo (-ε) ε, fieldOnLine ι B α (c α + S α x) = Bm - x ^ 2
  /-- The turning points for `x > 0` are to the right of the maximum. -/
  pos_of_pos : ∀ α, ∀ x ∈ Ioo 0 ε, 0 < S α x
  /-- The turning points for `x < 0` are to the left of the maximum. -/
  neg_of_neg : ∀ α, ∀ x ∈ Ioo (-ε) 0, S α x < 0

/-- The distance between the turning points with the parameter `x` near the two successive maxima on
the field line `α`, in terms of the coordinates `S` at these maxima. -/
private noncomputable def turningDistance (ι : ℝ) (a b : ℤ) (c : ℝ → ℝ) (S : ℝ → ℝ → ℝ)
    (α x : ℝ) : ℝ :=
  nextMaximum ι a b c α - c α + S (α + 2 * Real.pi * (a - ι * b)) (-x) - S α x

/-- The field strength on a field line is analytic. -/
private lemma analyticOnNhd_fieldOnLine_add (hB : AnalyticOnNhd ℝ (Function.uncurry B) univ)
    (α x : ℝ) : AnalyticOnNhd ℝ (fun s => fieldOnLine ι B α (x + s)) univ := fun s _ => by
  have h1 : AnalyticAt ℝ (fun s : ℝ => (α + ι * (x + s), x + s)) s := by fun_prop
  exact (hB _ (mem_univ _)).comp h1

/-- The reflection of a symmetric interval. -/
private lemma neg_mem_Ioo {x ε : ℝ} (hx : x ∈ Ioo (-ε) ε) : -x ∈ Ioo (-ε) ε :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- An analytic field strength has an analytic coordinate at the maximum on each field line. -/
private lemma IsMaximumContour.exists_isTurningCoordinate (h : IsMaximumContour ι Bm M N a b B c)
    (hB : AnalyticOnNhd ℝ (Function.uncurry B) univ) (hlam : 2 * Real.pi * (N - ι * M) ≠ 0)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) :
    ∃ r ε S, IsTurningCoordinate ι Bm a b B c r ε S := by
  have hBs : ContDiff ℝ 2 (Function.uncurry B) :=
    (contDiff_iff_contDiffAt.mpr fun x => (hB x (mem_univ x)).contDiffAt)
  obtain ⟨r, hr, ε, hε, hunif⟩ := h.exists_uniform hBs hlam hθ hζ
  have hG0 (α : ℝ) : fieldOnLine ι B α (c α + 0) = Bm := by rw [add_zero, h.eq_max]
  have hcoord (α : ℝ) := exists_analytic_coordinate_of_max
    (analyticOnNhd_fieldOnLine_add (ι := ι) hB α (c α)) hr hε (hunif α).2.1
    (by
      rw [deriv_deriv_comp_const_add, add_zero]
      exact h.nondegenerate α)
    (by rw [hG0]; exact (hunif α).2.2.1) (by rw [hG0]; exact (hunif α).2.2.2)
  choose S hSa hS0 hS hSpos hSneg using hcoord
  exact ⟨r, ε, S, hε, fun α => (hunif α).1, hSa, hS0, fun α x hx => (hS α x hx).1,
    fun α x hx => by rw [(hS α x hx).2, hG0], hSpos, hSneg⟩

namespace IsTurningCoordinate

variable {r ε : ℝ} {S : ℝ → ℝ → ℝ}

/-- The length of the part of the well with a field strength below `Bm - x²` in terms of the
coordinates at the two maxima. -/
private lemma volume_sublevel (hS : IsTurningCoordinate ι Bm a b B c r ε S)
    (h : IsMaximumContour ι Bm M N a b B c)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (α : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 ε) :
    (volume.restrict (Icc (c α) (nextMaximum ι a b c α))).real
        {ζ | fieldOnLine ι B α ζ < Bm - x ^ 2} =
      turningDistance ι a b c S α x := by
  rw [turningDistance]
  set d := nextMaximum ι a b c
  set sig := 2 * Real.pi * (a - ι * b)
  have hx' : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1, hS.pos], hx.2⟩
  obtain ⟨e, he, hanti, hmono⟩ := h.well α
  have h1 := hS.mem α x hx'
  have h3 := hS.mem (α + sig) (-x) (neg_mem_Ioo hx')
  have h4 : fieldOnLine ι B α (d α + S (α + sig) (-x)) = Bm - x ^ 2 := by
    rw [fieldOnLine_nextMaximum hθ hζ a b c α, hS.field _ _ (neg_mem_Ioo hx'), neg_sq]
  have h5 := hS.pos_of_pos α x hx
  have h6 := hS.neg_of_neg (α + sig) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h7 := hS.lt_gap α
  have hp : c α ≤ c α + S α x := by linarith
  have hq : d α + S (α + sig) (-x) ≤ d α := by linarith
  have hpq : c α + S α x < d α + S (α + sig) (-x) := by linarith [h1.2, h3.1]
  have h8 (ζ : ℝ) (hz : ζ ∈ Icc (c α) (d α)) := sublevel_iff hanti hmono hp hpq hq
    (hS.field α x hx') h4 hz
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

/-- For `x = 0` the turning points are the two maxima. -/
private lemma turningDistance_zero (hS : IsTurningCoordinate ι Bm a b B c r ε S) (α : ℝ) :
    turningDistance ι a b c S α 0 = nextMaximum ι a b c α - c α := by
  simp [turningDistance, hS.map_zero]

/-- If the distance of the turning points is the same on all field lines for `x > 0` then this holds
for both signs of `x`, because the distance is analytic in `x`. -/
private lemma distance_eq (hS : IsTurningCoordinate ι Bm a b B c r ε S)
    (hpos : ∀ x ∈ Ioo 0 ε, ∀ α β,
      turningDistance ι a b c S α x = turningDistance ι a b c S β x)
    {x : ℝ} (hx : x ∈ Ioo (-ε) ε) (α β : ℝ) :
    turningDistance ι a b c S α x = turningDistance ι a b c S β x := by
  have hla (α : ℝ) : AnalyticOnNhd ℝ (turningDistance ι a b c S α) (Ioo (-ε) ε) := fun x hx =>
    (analyticAt_const.add ((hS.analytic _ (-x) (neg_mem_Ioo hx)).comp analyticAt_id.neg)).sub
      (hS.analytic α x hx)
  refine (hla α).eqOn_of_preconnected_of_frequently_eq (hla β) isPreconnected_Ioo
    ⟨neg_lt_zero.mpr hS.pos, hS.pos⟩ ?_ hx
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      turningDistance ι a b c S α x = turningDistance ι a b c S β x := by
    filter_upwards [Ioo_mem_nhdsGT hS.pos] with x hx using hpos x hx α β
  exact h1.frequently.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)

/-- The coordinate is the same after two translations to the next maximum. -/
private lemma periodic (hS : IsTurningCoordinate ι Bm a b B c r ε S)
    (hrel : ∀ x ∈ Ioo (-ε) ε, ∀ α β,
      turningDistance ι a b c S α x = turningDistance ι a b c S β x)
    {x : ℝ} (hx : x ∈ Ioo (-ε) ε) :
    Function.Periodic (fun α => S α x) (2 * (2 * Real.pi * (a - ι * b))) := by
  set sig := 2 * Real.pi * (a - ι * b) with hsig
  have hgap (α : ℝ) : nextMaximum ι a b c α - c α = nextMaximum ι a b c 0 - c 0 := by
    simpa only [hS.turningDistance_zero] using hrel 0 ⟨neg_lt_zero.mpr hS.pos, hS.pos⟩ α 0
  refine periodic_of_add_const (C := r) (v := S (0 + sig) (-x) - S 0 x +
    (S (0 + sig) x - S 0 (-x))) (fun α => ?_) fun α => ?_
  · have h2 := hrel x hx α 0
    have h3 := hrel (-x) (neg_mem_Ioo hx) (α + sig) 0
    simp only [turningDistance, neg_neg, ← hsig] at h2 h3
    rw [show α + sig + sig = α + 2 * sig by ring] at h3
    linarith [hgap α, hgap (α + sig)]
  · exact abs_le.mpr ⟨(hS.mem α x hx).1.le, (hS.mem α x hx).2.le⟩

/-- If the coordinates at the maxima of two field lines are the same then the field strength as a
function of the distance from the maximum is the same. -/
private lemma fieldOnLine_eq (hS : IsTurningCoordinate ι Bm a b B c r ε S)
    (hB : AnalyticOnNhd ℝ (Function.uncurry B) univ) {α β : ℝ}
    (hαβ : ∀ x ∈ Ioo (-ε) ε, S α x = S β x) (s : ℝ) :
    fieldOnLine ι B α (c α + s) = fieldOnLine ι B β (c β + s) := by
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (analyticOnNhd_fieldOnLine_add hB α (c α)) (analyticOnNhd_fieldOnLine_add hB β (c β)) ?_) s
  have h1 : Tendsto (S β) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h2 := (hS.analytic β 0 ⟨neg_lt_zero.mpr hS.pos, hS.pos⟩).continuousAt.tendsto
      rw [hS.map_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hS.pos] with x hx
      exact (hS.pos_of_pos β x hx).ne'
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hS.pos] with x hx
  have hx' : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1, hS.pos], hx.2⟩
  have h3 := hS.field α x hx'
  rw [hαβ x hx'] at h3
  rw [h3, hS.field β x hx']

end IsTurningCoordinate

/-- **The theorem of Cary and Shasharina.** On a surface with an irrational rotational transform let
the field strength be positive, analytic and omnigenous, with a contour of maximal field strength
that closes after `N` poloidal and `M` toroidal turns and has a single well on each field line
between successive maxima. Then the field strength is a function of `M θ - N ζ`. -/
theorem IsOmnigenous.isQuasisymmetric_of_analytic {H : ℝ} (homn : IsOmnigenous H ι B) (hH : H ≠ 0)
    (hB : AnalyticOnNhd ℝ (Function.uncurry B) univ) (hpos : ∀ θ ζ, 0 < B θ ζ)
    (hθ : ∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) (hζ : ∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ)
    (hι : Irrational ι) (hMN : IsCoprime M N) (h : IsMaximumContour ι Bm M N a b B c) :
    IsQuasisymmetric M N B := by
  have hBc : Continuous (Function.uncurry B) := continuousOn_univ.mp hB.continuousOn
  have hlam0 := translation_ne_zero hι hMN
  have hirr := irrational_translation_ratio hι h.not_parallel hlam0
  have hirr2 : Irrational (2 * (2 * Real.pi * (a - ι * b)) / (2 * Real.pi * (N - ι * M))) := by
    rw [mul_div_assoc]
    exact_mod_cast hirr.ratCast_mul (q := 2) two_ne_zero
  obtain ⟨r, ε, S, hS⟩ := h.exists_isTurningCoordinate hB hlam0 hθ hζ
  -- the distance of the turning points, for both signs of `x`
  have hrel (x : ℝ) (hx : x ∈ Ioo (-ε) ε) := hS.distance_eq (fun x hx α β => by
    rw [← hS.volume_sublevel h hθ hζ α hx, ← hS.volume_sublevel h hθ hζ β hx]
    exact h.volume_sublevel_eq hBc hpos hθ hζ hH homn (by nlinarith [hx.1]) α β) hx
  -- the field strength as a function of the distance from the contour
  have hGconst (α s : ℝ) : fieldOnLine ι B α (c α + s) = fieldOnLine ι B 0 (c 0 + s) := by
    have hc := h.continuous
    exact const_of_two_periods (f := fun α => fieldOnLine ι B α (c α + s))
      ((continuous_fieldOnLine hBc).comp (by fun_prop : Continuous fun α : ℝ => (α, c α + s)))
      hirr2 (fun α => hS.fieldOnLine_eq hB (fun x hx => hS.periodic hrel hx α) s)
      (fun α => h.fieldOnLine_closed hθ hζ α s) α
  -- the contour is straight
  have hcα := h.eq_linear hlam0 hirr fun α => by
    simpa only [hS.turningDistance_zero] using hrel 0 ⟨neg_lt_zero.mpr hS.pos, hS.pos⟩ α 0
  set κ := 2 * Real.pi * M / (2 * Real.pi * (N - ι * M))
  have hκ : κ * (N - ι * M) = M := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    rw [← div_mul_cancel₀ (2 * Real.pi * M) hlam0]
    ring
  -- the direction of the contour
  have hBG (θ ζ : ℝ) : B θ ζ = fieldOnLine ι B 0 (c 0 + (ζ - c 0 - κ * (θ - ι * ζ))) := by
    rw [← hGconst (θ - ι * ζ)]
    simp only [fieldOnLine]
    rw [hcα (θ - ι * ζ)]
    congr 1 <;> ring
  refine (isQuasisymmetric_iff hMN hθ hζ).mpr fun θ ζ s => ?_
  rw [hBG, hBG θ ζ]
  congr 1
  linear_combination (-s) * hκ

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
