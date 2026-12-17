/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.MagneticSurface.Omnigenity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!

# An omnigenous field that is not quasisymmetric

A smooth field strength that shows that omnigenity is weaker than quasisymmetry.

## i. Overview

On a surface with the rotational transform `ι` there is an omnigenous field strength that is not
quasisymmetric. The field strength on the field line `θ = α + ι ζ` is `2 + cos X`, where the
parameter `X` is related to the toroidal angle `ζ` in the well between `0` and `2 π` by

`ζ = X + p(X) cos α`.

The function `p` is smooth, it is symmetric about `X = π`, it has a small derivative, and it is zero
near `X = 0` and `X = 2 π`. The two turning points of a particle are at `X` and `2 π - X`, and they
are shifted by the same amount `p(X) cos α`. Their distance in `ζ` does not depend on the field
line, and neither does the second invariant.

The field strength is infinitely differentiable. On each field line its maxima and minima are not
degenerate. The line of maximal field strength is `ζ = 0`. Near this line the field strength is
`2 + cos ζ`, and it does not depend on the poloidal angle. The line of minimal field strength is
curved. If the field strength is analytic then a symmetry near the maximum implies the symmetry
everywhere, so this construction has no analytic version.

## ii. Key results

- `Plasma.exists_isOmnigenous_not_isQuasisymmetric` : The field strength and its properties.

## iii. Table of contents

- A. The shift of the contours
- B. The field strength
- C. The turning points and the second invariant
- D. The main result

## iv. References

* J. R. Cary and S. G. Shasharina, Omnigenity and quasihelicity in helical plasma confinement
  systems. [ref: cary_shasharina_1997]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Set MeasureTheory Filter Topology
open scoped ContDiff

/-!

## A. The shift of the contours

-/

/-- A smooth function that is symmetric about `π`, zero at a distance of at least two from `π`, and
different from zero at `π`, with a derivative of at most one half. -/
private structure IsContourShift (p : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ p
  /-- The derivative is at most one half in absolute value. -/
  deriv_le : ∀ x, |deriv p x| ≤ 1 / 2
  /-- The function is symmetric about `π`. -/
  symm : ∀ x, p (2 * Real.pi - x) = p x
  /-- The function is zero at a distance of at least two from `π`. -/
  zero : ∀ x, 2 ≤ |x - Real.pi| → p x = 0
  /-- The function is positive at `π`. -/
  pos : 0 < p Real.pi
  /-- The function is at most one in absolute value. -/
  le : ∀ x, |p x| ≤ 1

/-- There is a function with the properties that the construction of the example requires. -/
private lemma exists_isContourShift : ∃ p, IsContourShift p := by
  let f : ContDiffBump Real.pi := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨K, hK⟩ := (hf.continuous_deriv (by simp)).bounded_above_of_compact_support
    f.hasCompactSupport.deriv
  set ε := 1 / (2 * (|K| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [abs_nonneg K]
  refine ⟨fun x => ε * f x, contDiff_const.mul hf, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_,
    fun x => ?_⟩
  · rw [deriv_const_mul _ (hf.differentiable (by simp) x), abs_mul, abs_of_pos hε0]
    have h1 : |deriv f x| ≤ |K| + 1 := ((hK x).trans (le_abs_self K)).trans (by linarith)
    calc ε * |deriv f x| ≤ ε * (|K| + 1) := by gcongr
      _ = 1 / 2 := by rw [hε]; field_simp
  · have h := f.sub (x - Real.pi)
    rw [show Real.pi - (x - Real.pi) = 2 * Real.pi - x by ring,
      show Real.pi + (x - Real.pi) = x by ring] at h
    simp only [h]
  · have h : f x = 0 := f.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    simp only [h, mul_zero]
  · have h : f Real.pi = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [h, mul_one]
    exact hε0
  · rw [abs_mul, abs_of_pos hε0, abs_of_nonneg f.nonneg]
    exact (mul_le_of_le_one_right hε0.le f.le_one).trans hε1

/-- The toroidal angle as a function of the parameter `X` for the field line with the label `α`. -/
private noncomputable def contourAngle (p : ℝ → ℝ) (α x : ℝ) : ℝ := x + p x * Real.cos α

variable {p : ℝ → ℝ}

/-- The derivative of the angle along the field line with respect to the parameter `x`. -/
private lemma hasDerivAt_contourAngle (hp : IsContourShift p) (α x : ℝ) :
    HasDerivAt (contourAngle p α) (1 + deriv p x * Real.cos α) x :=
  (hasDerivAt_id' x).fun_add
    ((hp.contDiff.differentiable (by simp) x).hasDerivAt.mul_const _)

/-- The derivative of the angle along the field line with respect to the parameter `x` is positive.
-/
private lemma contourAngle_deriv_pos (hp : IsContourShift p) (α x : ℝ) :
    0 < 1 + deriv p x * Real.cos α := by
  have h1 : |deriv p x * Real.cos α| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |deriv p x| * |Real.cos α| ≤ 1 / 2 * 1 :=
          mul_le_mul (hp.deriv_le x) (Real.abs_cos_le_one α) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  linarith [(abs_le.mp h1).1]

/-- The angle along the field line increases strictly with the parameter. -/
private lemma strictMono_contourAngle (hp : IsContourShift p) (α : ℝ) :
    StrictMono (contourAngle p α) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_contourAngle hp α x).deriv]
    exact contourAngle_deriv_pos hp α x

/-- The angle along the field line takes all real values. -/
private lemma surjective_contourAngle (hp : IsContourShift p) (α : ℝ) :
    Function.Surjective (contourAngle p α) := by
  have hc : Continuous (contourAngle p α) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_contourAngle hp α x).continuousAt
  have hb (x : ℝ) : |p x * Real.cos α| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one α)).trans (hp.le x)
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono (f := fun x : ℝ => x + -1) (fun x => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    have := (abs_le.mp (hb x)).1
    rw [contourAngle]
    linarith
  · refine tendsto_atBot_mono (f := fun x : ℝ => x + 1) (fun x => ?_)
      (tendsto_atBot_add_const_right _ _ tendsto_id)
    have := (abs_le.mp (hb x)).2
    rw [contourAngle]
    linarith

/-- The parameter `X` as a function of the toroidal angle. -/
private noncomputable def contourParameter (p : ℝ → ℝ) (α ζ : ℝ) : ℝ :=
  Function.invFun (contourAngle p α) ζ

/-- The angle at the parameter that belongs to `ζ` is `ζ`. -/
private lemma contourAngle_parameter (hp : IsContourShift p) (α ζ : ℝ) :
    contourAngle p α (contourParameter p α ζ) = ζ :=
  Function.invFun_eq (surjective_contourAngle hp α ζ)

/-- The parameter that belongs to the angle at `x` is `x`. -/
private lemma contourParameter_angle (hp : IsContourShift p) (α x : ℝ) :
    contourParameter p α (contourAngle p α x) = x :=
  (strictMono_contourAngle hp α).injective (contourAngle_parameter hp α _)

/-- Away from the middle of the well the parameter is equal to the angle `ζ`. -/
private lemma contourParameter_eq (hp : IsContourShift p) (α : ℝ) {ζ : ℝ}
    (hζ : 2 ≤ |ζ - Real.pi|) : contourParameter p α ζ = ζ := by
  have h : contourAngle p α ζ = ζ := by rw [contourAngle, hp.zero ζ hζ]; ring
  nth_rewrite 1 [← h]
  exact contourParameter_angle hp α ζ

/-- The parameter at `ζ` is less than `x` exactly if `ζ` is less than the angle at `x`. -/
private lemma contourParameter_lt_iff (hp : IsContourShift p) (α : ℝ) {ζ x : ℝ} :
    contourParameter p α ζ < x ↔ ζ < contourAngle p α x := by
  rw [← (strictMono_contourAngle hp α).lt_iff_lt, contourAngle_parameter hp]

/-- The parameter at `ζ` is greater than `x` exactly if `ζ` is greater than the angle at `x`. -/
private lemma lt_contourParameter_iff (hp : IsContourShift p) (α : ℝ) {ζ x : ℝ} :
    x < contourParameter p α ζ ↔ contourAngle p α x < ζ := by
  rw [← (strictMono_contourAngle hp α).lt_iff_lt, contourAngle_parameter hp]

/-- The parameter `X` is a smooth function of the label and the toroidal angle. -/
private lemma contDiff_contourParameter (hp : IsContourShift p) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => contourParameter p q.1 q.2 := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, contourAngle p q.1 q.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => p q.2 := hp.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.cos q.1 := Real.contDiff_cos.comp contDiff_fst
    exact contDiff_fst.prodMk (contDiff_snd.add (h1.mul h2))
  have hinj : Function.Injective Φ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [(strictMono_contourAngle hp a).injective h]
  have hright (q : ℝ × ℝ) : Φ (q.1, contourParameter p q.1 q.2) = q :=
    Prod.ext rfl (contourAngle_parameter hp q.1 q.2)
  refine contDiff_iff_contDiffAt.mpr fun q₀ => ?_
  set x₀ : ℝ × ℝ := (q₀.1, contourParameter p q₀.1 q₀.2) with hx₀
  set D := 1 + deriv p x₀.2 * Real.cos x₀.1 with hD
  have hD0 : D ≠ 0 := (contourAngle_deriv_pos hp _ _).ne'
  set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.smulLeft (Units.mk0 D hD0))
    ((p x₀.2 * -Real.sin x₀.1) • ContinuousLinearMap.id ℝ ℝ) with hL
  have hderiv : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) x₀ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => p q.2)
        (deriv p x₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ :=
      (hp.contDiff.differentiable (by simp) x₀.2).hasDerivAt.comp_hasFDerivAt x₀ hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.1)
        (-Real.sin x₀.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ :=
      (Real.hasDerivAt_cos x₀.1).comp_hasFDerivAt x₀ hasFDerivAt_fst
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (h1.mul h2))).congr_fderiv ?_
    ext <;> simp [hL, hD, ContinuousLinearEquiv.skewProd, ContinuousLinearEquiv.smulLeft,
      Units.smul_def, mul_comm]
  have hloc := hΦs.contDiffAt.to_localInverse hderiv (by simp)
  have hx₀' : Φ x₀ = q₀ := hright q₀
  rw [hx₀'] at hloc
  have hev := (hΦs.contDiffAt.hasStrictFDerivAt hderiv (by simp)).eventually_right_inverse
  rw [hx₀'] at hev
  have heq : (fun q : ℝ × ℝ => (q.1, contourParameter p q.1 q.2)) =ᶠ[𝓝 q₀]
      hΦs.contDiffAt.localInverse hderiv (by simp) := by
    filter_upwards [hev] with q hq
    exact hinj ((hright q).trans hq.symm)
  exact contDiffAt_snd.comp q₀ (hloc.congr_of_eventuallyEq heq)

/-!

## B. The field strength

-/

/-- The field strength as a function of the angles on the surface. -/
private noncomputable def omnigenousField (p : ℝ → ℝ) (ι θ ζ : ℝ) : ℝ :=
  2 + Real.cos (contourParameter p (θ - ι * toIcoMod Real.two_pi_pos 0 ζ)
    (toIcoMod Real.two_pi_pos 0 ζ))

/-- The field strength in terms of the toroidal angle in one well. -/
private lemma omnigenousField_eq (hp : IsContourShift p) (ι θ : ℝ) {ζ u : ℝ} (n : ℤ)
    (hu : ζ = u + n * (2 * Real.pi)) (h1 : -1 < u) (h2 : u < 2 * Real.pi + 1) :
    omnigenousField p ι θ ζ = 2 + Real.cos (contourParameter p (θ - ι * u) u) := by
  have hπ := Real.pi_gt_three
  have hmod (k : ℤ) (hk : u - k * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi)) :
      toIcoMod Real.two_pi_pos 0 ζ = u - k * (2 * Real.pi) := by
    rw [toIcoMod_eq_iff]
    refine ⟨by simpa using hk, n + k, ?_⟩
    rw [hu, zsmul_eq_mul]
    push_cast
    ring
  rcases lt_or_ge u 0 with h | h
  · have hk := hmod (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [omnigenousField, hk, contourParameter_eq hp _ (by
      rw [le_abs]; left; push_cast; linarith), contourParameter_eq hp _ (by
      rw [le_abs]; right; linarith)]
    push_cast
    rw [show u - -1 * (2 * Real.pi) = u + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · rcases lt_or_ge u (2 * Real.pi) with h' | h'
    · have hk := hmod 0 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [omnigenousField, hk]
      simp
    · have hk := hmod 1 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [omnigenousField, hk, contourParameter_eq hp _ (by
        rw [le_abs]; right; push_cast; linarith), contourParameter_eq hp _ (by
        rw [le_abs]; left; linarith)]
      push_cast
      rw [one_mul, Real.cos_sub_two_pi]

/-- The field strength of the example lies between one and three. -/
private lemma omnigenousField_mem (p : ℝ → ℝ) (ι θ ζ : ℝ) :
    omnigenousField p ι θ ζ ∈ Icc 1 3 := by
  rw [omnigenousField]
  generalize contourParameter p _ _ = x
  constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x]

/-- The field strength of the example is a smooth function of both angles. -/
private lemma contDiff_omnigenousField (hp : IsContourShift p) (ι : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (omnigenousField p ι)) := by
  refine contDiff_iff_contDiffAt.mpr fun q₀ => ?_
  set n : ℤ := toIcoDiv Real.two_pi_pos 0 q₀.2
  have hn := toIcoMod_mem_Ico Real.two_pi_pos 0 q₀.2
  rw [toIcoMod, zsmul_eq_mul, zero_add] at hn
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 + Real.cos (contourParameter p
      (q.1 - ι * (q.2 - n * (2 * Real.pi))) (q.2 - n * (2 * Real.pi))) := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (q.1 - ι * (q.2 - n * (2 * Real.pi)), q.2 - n * (2 * Real.pi)) := by fun_prop
    exact contDiff_const.add (Real.contDiff_cos.comp ((contDiff_contourParameter hp).comp h2))
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, q.2 - n * (2 * Real.pi) ∈ Ioo (-1) (2 * Real.pi + 1) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 - n * (2 * Real.pi)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds ⟨by linarith [hn.1], by linarith [hn.2]⟩)
  filter_upwards [h3] with q hq
  exact omnigenousField_eq hp ι q.1 n (by ring) hq.1 hq.2

/-- A continuous function of two variables is continuous along a line. -/
private lemma continuous_along_line {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (α ι : ℝ) : Continuous fun ζ => f (α + ι * ζ) ζ :=
  hf.comp (by fun_prop : Continuous fun ζ : ℝ => (α + ι * ζ, ζ))

/-- The field strength of the example has the period `2 π` in both angles. -/
private lemma omnigenousField_periodic (p : ℝ → ℝ) (ι θ ζ : ℝ) :
    omnigenousField p ι (θ + 2 * Real.pi) ζ = omnigenousField p ι θ ζ ∧
      omnigenousField p ι θ (ζ + 2 * Real.pi) = omnigenousField p ι θ ζ := by
  constructor
  · have h (α ζ : ℝ) : contourParameter p (α + 2 * Real.pi) ζ = contourParameter p α ζ := by
      have : contourAngle p (α + 2 * Real.pi) = contourAngle p α := by
        funext x
        rw [contourAngle, contourAngle, Real.cos_add_two_pi]
      rw [contourParameter, this, contourParameter]
    rw [omnigenousField, omnigenousField, add_sub_right_comm, h]
  · rw [omnigenousField, omnigenousField, toIcoMod_add_right]

/-!

## C. The turning points and the second invariant

-/

/-- For `0 ≤ x < π` the cosine is less than `cos x` between `x` and `2 π - x`. -/
private lemma cos_lt_of_mem {x y : ℝ} (hx : x ∈ Ico 0 Real.pi) (hy : y ∈ Ioo x (2 * Real.pi - x)) :
    Real.cos y < Real.cos x := by
  rcases le_total y Real.pi with h | h
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 h hy.1
  · rw [← Real.cos_two_pi_sub y]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith) (by linarith [hy.2])

/-- The angle at the parameter zero is zero. -/
private lemma contourAngle_zero (hp : IsContourShift p) (α : ℝ) : contourAngle p α 0 = 0 := by
  have hπ := Real.pi_gt_three
  rw [contourAngle, hp.zero 0 (by rw [le_abs]; right; linarith)]
  ring

/-- The angle at the parameter `2 π` is `2 π`. -/
private lemma contourAngle_two_pi (hp : IsContourShift p) (α : ℝ) :
    contourAngle p α (2 * Real.pi) = 2 * Real.pi := by
  have hπ := Real.pi_gt_three
  rw [contourAngle, hp.zero (2 * Real.pi) (by rw [le_abs]; left; linarith)]
  ring

/-- The field strength on a field line in terms of the parameter `X`. -/
private lemma omnigenousField_line (hp : IsContourShift p) (ι α : ℝ) (n : ℤ) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * Real.pi)) :
    omnigenousField p ι
        (α + ι * (contourAngle p (α + ι * (n * (2 * Real.pi))) x + n * (2 * Real.pi)))
        (contourAngle p (α + ι * (n * (2 * Real.pi))) x + n * (2 * Real.pi)) =
      2 + Real.cos x := by
  set A := α + ι * (n * (2 * Real.pi)) with hA
  have hm := (strictMono_contourAngle hp A).monotone
  have h1 := hm hx.1
  have h2 := hm hx.2
  rw [contourAngle_zero hp] at h1
  rw [contourAngle_two_pi hp] at h2
  rw [omnigenousField_eq hp ι _ n rfl (by linarith) (by linarith),
    show α + ι * (contourAngle p A x + n * (2 * Real.pi)) - ι * contourAngle p A x = A by
      rw [hA]; ring, contourParameter_angle hp]

/-- The parameter of an angle in one period lies in the same period. -/
private lemma contourParameter_mem_Ico (hp : IsContourShift p) (α : ℝ) {u : ℝ}
    (hu : u ∈ Ico 0 (2 * Real.pi)) : contourParameter p α u ∈ Ico 0 (2 * Real.pi) := by
  constructor
  · rw [← not_lt, contourParameter_lt_iff hp, contourAngle_zero hp, not_lt]
    exact hu.1
  · rw [contourParameter_lt_iff hp, contourAngle_two_pi hp]
    exact hu.2

/-- An interval from `x` to `y` in which the cosine is smaller than at the ends lies symmetrically
about `π`. -/
private lemma lt_pi_and_eq_of_cos_lt {x y : ℝ} (hx : x ∈ Ico 0 (2 * Real.pi)) (hxy : x < y)
    (hin : ∀ u ∈ Ioo x y, u ≤ 2 * Real.pi → Real.cos u < Real.cos x)
    (hend : y ≤ 2 * Real.pi → Real.cos y = Real.cos x) :
    x < Real.pi ∧ y = 2 * Real.pi - x := by
  have hxπ : x < Real.pi := by
    by_contra! hcon
    -- the cosine increases between `π` and `2 π`
    obtain ⟨u, h1, h2⟩ := exists_between (lt_min hxy hx.2)
    have h3 := h2.trans_le (min_le_right _ _)
    refine (hin u ⟨h1, h2.trans_le (min_le_left _ _)⟩ h3.le).not_gt ?_
    rw [← Real.cos_two_pi_sub x, ← Real.cos_two_pi_sub u]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  refine ⟨hxπ, le_antisymm ?_ ?_⟩
  · by_contra! hcon
    have h1 := hin (2 * Real.pi - x) ⟨by linarith, hcon⟩ (by linarith [hx.1])
    rw [Real.cos_two_pi_sub] at h1
    exact h1.false
  · by_contra! hcon
    exact (cos_lt_of_mem ⟨hx.1, hxπ⟩ ⟨hxy, hcon⟩).ne (hend (by linarith [hx.1]))

/-- The turning points of each well are at the parameters `x` and `2 π - x`. -/
private lemma exists_turning_parameter (hp : IsContourShift p) {ι α E μ a b : ℝ} (hμ : 0 < μ)
    (h : IsTurningPair E μ (fun ζ => omnigenousField p ι (α + ι * ζ) ζ) a b) :
    ∃ n : ℤ, ∃ x ∈ Ico 0 Real.pi, μ * (2 + Real.cos x) = E ∧
      a = contourAngle p (α + ι * (n * (2 * Real.pi))) x + n * (2 * Real.pi) ∧
      b = contourAngle p (α + ι * (n * (2 * Real.pi))) (2 * Real.pi - x) + n * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  set n : ℤ := toIcoDiv Real.two_pi_pos 0 a
  have hn := toIcoMod_mem_Ico Real.two_pi_pos 0 a
  rw [toIcoMod, zsmul_eq_mul, zero_add] at hn
  set A := α + ι * (n * (2 * Real.pi)) with hA
  set T : ℝ := n * (2 * Real.pi) with hT
  have hmono := strictMono_contourAngle hp A
  set g : ℝ → ℝ := fun ζ => omnigenousField p ι (α + ι * ζ) ζ with hg
  have hval {x : ℝ} (hx : x ∈ Icc 0 (2 * Real.pi)) : g (contourAngle p A x + T) = 2 + Real.cos x :=
    omnigenousField_line hp ι α n hx
  set x := contourParameter p A (a - T) with hx
  have hax : a = contourAngle p A x + T := by rw [hx, contourAngle_parameter hp]; ring
  have hx0 : x ∈ Ico 0 (2 * Real.pi) := contourParameter_mem_Ico hp A hn
  have hEx : μ * (2 + Real.cos x) = E := by
    rw [← hval ⟨hx0.1, hx0.2.le⟩, ← hax]
    exact h.left
  set y := contourParameter p A (b - T) with hy
  have hby : b = contourAngle p A y + T := by rw [hy, contourAngle_parameter hp]; ring
  have hxy : x < y := by
    rw [hy, lt_contourParameter_iff hp]
    linarith [h.lt]
  obtain ⟨hxπ, hyx⟩ := lt_pi_and_eq_of_cos_lt hx0 hxy (fun u hu hu2 => by
      -- inside the well the cosine is smaller than at the turning points
      have h1 := h.inside (contourAngle p A u + T)
        ⟨by rw [hax]; linarith [hmono hu.1], by rw [hby]; linarith [hmono hu.2]⟩
      change μ * g _ < E at h1
      rw [hval ⟨hx0.1.trans hu.1.le, hu2⟩, ← hEx] at h1
      linarith [lt_of_mul_lt_mul_left h1 hμ.le]) fun hy2 => by
    have h1 := h.right
    change μ * g b = E at h1
    rw [hby, hval ⟨hx0.1.trans hxy.le, hy2⟩, ← hEx] at h1
    linarith [mul_left_cancel₀ hμ.ne' h1]
  exact ⟨n, x, ⟨hx0.1, hxπ⟩, hEx, hax, by rw [← hyx]; exact hby⟩

/-- The shift of the contours does not contribute to an integral over a well. -/
private lemma integral_mul_deriv_shift (hp : IsContourShift p) (G : ℝ → ℝ) (c x : ℝ) :
    ∫ y in x..2 * Real.pi - x, G (Real.cos y) * (deriv p y * c) = 0 := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := x) (b := 2 * Real.pi - x)
    (fun y => G (Real.cos y) * (deriv p y * c)) (2 * Real.pi)
  have h2 (y : ℝ) : deriv p (2 * Real.pi - y) = -deriv p y := by
    have h3 : deriv (fun y => p (2 * Real.pi - y)) y = deriv p y := by
      rw [show (fun y => p (2 * Real.pi - y)) = p from funext hp.symm]
    rw [deriv_comp_const_sub] at h3
    linarith
  simp only [Real.cos_two_pi_sub, h2, sub_sub_cancel, neg_mul, mul_neg,
    intervalIntegral.integral_neg] at h1
  linarith

/-- A change of variables `ζ = ψ y` with the derivative `1 + q`. -/
private lemma integral_eq_add_of_comp {G ψ K q : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hG : Continuous G)
    (hψ : ∀ y, HasDerivAt ψ (1 + q y) y) (hq : Continuous q) (hK : Continuous K)
    (h : ∀ y ∈ Icc c d, G (ψ y) = K y) :
    ∫ ζ in ψ c..ψ d, G ζ = (∫ y in c..d, K y) + ∫ y in c..d, K y * q y := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := c) (b := d) (f := ψ)
    (f' := fun y => 1 + q y) (g := G) (fun y _ => hψ y) (by fun_prop) hG
  have hKq : Continuous fun y => K y * q y := hK.mul hq
  rw [← hsub, ← intervalIntegral.integral_add (hK.intervalIntegrable _ _)
    (hKq.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hcd] at hy
  simp only [Function.comp_apply, h y hy]
  ring

/-- The integral of a function of the field strength over a well. -/
private lemma integral_omnigenousField (hp : IsContourShift p) (ι α : ℝ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ioi 0)) (n : ℤ) {x a b : ℝ} (hx : x ∈ Ico 0 Real.pi)
    (ha : a = contourAngle p (α + ι * (n * (2 * Real.pi))) x + n * (2 * Real.pi))
    (hb : b = contourAngle p (α + ι * (n * (2 * Real.pi))) (2 * Real.pi - x) +
      n * (2 * Real.pi)) :
    ∫ ζ in a..b, F (omnigenousField p ι (α + ι * ζ) ζ) =
      ∫ y in x..2 * Real.pi - x, F (2 + Real.cos y) := by
  have hval (y : ℝ) (hy : y ∈ Icc x (2 * Real.pi - x)) := omnigenousField_line hp ι α n
    (x := y) ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.1]⟩
  have hder := hasDerivAt_contourAngle hp (α + ι * (n * (2 * Real.pi)))
  generalize α + ι * (n * (2 * Real.pi)) = A at ha hb hval hder
  generalize (n : ℝ) * (2 * Real.pi) = T at ha hb hval
  have hgpos (ζ : ℝ) : omnigenousField p ι (α + ι * ζ) ζ ∈ Ioi 0 :=
    one_pos.trans_le (omnigenousField_mem p ι _ ζ).1
  have hgc : Continuous fun ζ => omnigenousField p ι (α + ι * ζ) ζ :=
    continuous_along_line (contDiff_omnigenousField hp ι).continuous α ι
  have hcos : Continuous fun y => F (2 + Real.cos y) :=
    hF.comp_continuous (by fun_prop) fun y => by
      rw [mem_Ioi]
      linarith [Real.neg_one_le_cos y]
  have hp'c : Continuous (deriv p) := hp.contDiff.continuous_deriv (by simp)
  have h1 := integral_eq_add_of_comp
    (G := fun ζ => F (omnigenousField p ι (α + ι * ζ) ζ)) (ψ := fun x => contourAngle p A x + T)
    (q := fun y => deriv p y * Real.cos A) (K := fun y => F (2 + Real.cos y))
    (by linarith [hx.2] : x ≤ 2 * Real.pi - x) (hF.comp_continuous hgc hgpos)
    (fun y => (hder y).add_const _) (hp'c.mul continuous_const) hcos
    fun y hy => congrArg F (hval y hy)
  rw [integral_mul_deriv_shift hp (fun c => F (2 + c)), add_zero] at h1
  rw [ha, hb]
  exact h1

/-- The second invariant is the same for each well and each field line. -/
private lemma lineAction_omnigenousField (hp : IsContourShift p) {ι α E μ a b : ℝ} (m H : ℝ)
    (hμ : 0 < μ) (h : IsTurningPair E μ (fun ζ => omnigenousField p ι (α + ι * ζ) ζ) a b) :
    lineAction m E μ H (fun ζ => omnigenousField p ι (α + ι * ζ) ζ) a b =
      2 * ∫ x in Real.arccos (E / μ - 2)..2 * Real.pi - Real.arccos (E / μ - 2),
        m * parallelSpeedOfField m E μ (2 + Real.cos x) * (H / (2 + Real.cos x)) := by
  have hab := h.lt
  obtain ⟨n, x, hx, hE, ha, hb⟩ := exists_turning_parameter hp hμ h
  have hxE : Real.arccos (E / μ - 2) = x := by
    rw [← hE, mul_div_cancel_left₀ _ hμ.ne', add_sub_cancel_left,
      Real.arccos_cos hx.1 hx.2.le]
  have hF : ContinuousOn (fun B => m * parallelSpeedOfField m E μ B * (H / B)) (Ioi 0) := by
    refine ContinuousOn.mul ?_ (continuousOn_const.div continuousOn_id fun B hB => ne_of_gt hB)
    simp only [parallelSpeedOfField]
    fun_prop
  have h1 := integral_omnigenousField hp ι α hF n hx ha hb
  rw [hxE, lineAction, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, h1]

/-!

## D. The main result

-/

/-- The maximal field strength is attained only at multiples of `2 π` of the toroidal angle. -/
private lemma omnigenousField_eq_three_iff (hp : IsContourShift p) (ι θ ζ : ℝ) :
    omnigenousField p ι θ ζ = 3 ↔ ∃ n : ℤ, ζ = n * (2 * Real.pi) := by
  have hπ := Real.pi_gt_three
  set n : ℤ := toIcoDiv Real.two_pi_pos 0 ζ
  have hn := toIcoMod_mem_Ico Real.two_pi_pos 0 ζ
  rw [toIcoMod, zsmul_eq_mul, zero_add] at hn
  constructor
  · intro h
    rw [omnigenousField_eq hp ι θ (u := ζ - n * (2 * Real.pi)) n (by ring) (by linarith [hn.1])
      (by linarith [hn.2])] at h
    set A := θ - ι * (ζ - n * (2 * Real.pi))
    set x := contourParameter p A (ζ - n * (2 * Real.pi)) with hx
    have hx0 : x ∈ Ico 0 (2 * Real.pi) := contourParameter_mem_Ico hp A hn
    have h1 : x = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx0.1]) hx0.2).mp
      (by linarith)
    have h2 := contourAngle_parameter hp A (ζ - n * (2 * Real.pi))
    rw [← hx, h1, contourAngle_zero hp] at h2
    exact ⟨n, by linarith⟩
  · rintro ⟨k, hk⟩
    rw [omnigenousField_eq hp ι θ (u := 0) k (by rw [hk, zero_add]) (by norm_num) (by linarith),
      contourParameter_eq hp _ (by rw [le_abs]; right; linarith), Real.cos_zero]
    norm_num

/-- The field strength depends on the poloidal angle, because the line of minimal field strength is
curved. -/
private lemma exists_omnigenousField_ne (hp : IsContourShift p) (ι : ℝ) :
    ∃ θ ζ : ℝ, omnigenousField p ι θ ζ ≠ omnigenousField p ι 0 ζ := by
  by_contra! hsame
  have hπ := Real.pi_gt_three
  have hc1 := hp.le Real.pi
  rw [abs_of_pos hp.pos] at hc1
  set ζ₁ := contourAngle p 0 Real.pi with hζ₁
  have hζ₁' : ζ₁ = Real.pi + p Real.pi := by rw [hζ₁, contourAngle, Real.cos_zero, mul_one]
  have hv (α : ℝ) : omnigenousField p ι (α + ι * ζ₁) ζ₁ =
      2 + Real.cos (contourParameter p α ζ₁) := by
    rw [omnigenousField_eq hp ι _ (u := ζ₁) 0 (by simp) (by rw [hζ₁']; linarith [hp.pos])
      (by rw [hζ₁']; linarith), add_sub_cancel_right]
  have h1 := hv 0
  rw [hζ₁, contourParameter_angle hp, ← hζ₁, Real.cos_pi, hsame] at h1
  have h2 := hv Real.pi
  rw [hsame, h1] at h2
  set y := contourParameter p Real.pi ζ₁ with hy
  have h3 : Real.pi < y := by
    rw [hy, lt_contourParameter_iff hp, contourAngle, Real.cos_pi, hζ₁']
    linarith [hp.pos]
  have h4 : y < 2 * Real.pi := by
    rw [hy, contourParameter_lt_iff hp, contourAngle_two_pi hp, hζ₁']
    linarith
  have h5 : Real.cos Real.pi < Real.cos y := by
    rw [← Real.cos_two_pi_sub y]
    have h6 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi - y) (y := Real.pi)
      (by linarith) le_rfl (by linarith)
    exact h6
  rw [Real.cos_pi] at h5
  linarith

/-- The field strength is not a function of one linear combination of the angles with integer
coefficients. -/
private lemma not_isQuasisymmetric_omnigenousField (hp : IsContourShift p) (ι : ℝ) (M N : ℤ) :
    ¬ IsQuasisymmetric M N (omnigenousField p ι) := by
  intro h
  -- the line of maximal field strength is `ζ = 0`
  have hM : M = 0 := by
    by_contra hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    have h1 := h.add_eq 0 0 (Real.pi / M)
    rw [mul_div_cancel₀ _ hM', zero_add, zero_add,
      (omnigenousField_eq_three_iff hp ι 0 0).mpr ⟨0, by simp⟩,
      omnigenousField_eq_three_iff hp] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : (1 : ℝ) = n * 2 := by
      refine mul_right_cancel₀ Real.pi_pos.ne' ?_
      linarith
    have h3 : (1 : ℤ) = n * 2 := by exact_mod_cast h2
    omega
  subst hM
  obtain ⟨b, -, hb⟩ := h
  obtain ⟨θ, ζ, hne⟩ := exists_omnigenousField_ne hp ι
  exact hne (by simp [hb])

/-- **Omnigenous fields without quasisymmetry.** For each rotational transform `ι` there is an
infinitely differentiable field strength on the surface that is omnigenous and not quasisymmetric
for any pair of integers. Near the line `ζ = 0` of maximal field strength it is equal to
`2 + cos ζ`, and the maximal value `3` is not attained elsewhere. -/
lemma exists_isOmnigenous_not_isQuasisymmetric (ι : ℝ) :
    ∃ B : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry B) ∧
      (∀ θ ζ, B (θ + 2 * Real.pi) ζ = B θ ζ) ∧ (∀ θ ζ, B θ (ζ + 2 * Real.pi) = B θ ζ) ∧
      (∀ θ ζ, B θ ζ ∈ Icc 1 3) ∧ (∀ θ, ∀ ζ ∈ Ioo (-1 : ℝ) 1, B θ ζ = 2 + Real.cos ζ) ∧
      (∀ θ ζ, B θ ζ = 3 ↔ ∃ n : ℤ, ζ = n * (2 * Real.pi)) ∧
      (∀ H, IsOmnigenous H ι B) ∧ ∀ M N : ℤ, ¬ IsQuasisymmetric M N B := by
  have hπ := Real.pi_gt_three
  obtain ⟨p, hp⟩ := exists_isContourShift
  refine ⟨omnigenousField p ι, contDiff_omnigenousField hp ι,
    fun θ ζ => (omnigenousField_periodic p ι θ ζ).1,
    fun θ ζ => (omnigenousField_periodic p ι θ ζ).2, omnigenousField_mem p ι,
    fun θ ζ hζ => ?_, omnigenousField_eq_three_iff hp ι,
    fun H => ?_, not_isQuasisymmetric_omnigenousField hp ι⟩
  · rw [omnigenousField_eq hp ι θ (u := ζ) 0 (by simp) hζ.1 (by linarith [hζ.2]),
      contourParameter_eq hp _ (by rw [le_abs]; right; linarith [hζ.2])]
  · intro m E μ _ hμ α₀ α₁ hα a b _ _ hwell
    rw [lineAction_omnigenousField hp m H hμ (hwell α₀ (left_mem_Icc.mpr hα)),
      lineAction_omnigenousField hp m H hμ (hwell α₁ (right_mem_Icc.mpr hα))]

end Plasma
