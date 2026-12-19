/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Alpha.Mathematics.ForMathlib.HalfPlaneRealValues
import Alpha.Mathematics.ForMathlib.QuantitativeZero
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.Conformal.Rouche
/-!

# The number of roots in the upper half-plane

The number of solutions of `f u = κ` from the real boundary values of `f`.

## i. Overview

Let `f` be continuous on the closed upper half-plane, holomorphic on the open half-plane and zero in
the limit at infinity. The number of roots `u` of `f u = κ` in the open half-plane, for `κ > 0`, is
determined by the real numbers `x` at which `f x` is a positive real number. Let there be finitely
many of these, and let the derivative `c x` of `f` at each of them, from within the closed
half-plane, not be real. Then the number of roots with multiplicity is the number of `x` with
`f x > κ` and `Im c x > 0` minus the number of `x` with `f x ≥ κ` and `Im c x < 0`.

This is the count of the argument principle, in which the curve `f x` for real `x` crosses the half
line `(κ, ∞)` upwards or downwards. The proof does not use the curve. It shows that the difference
of the two sides is locally constant in `κ`. Roots in the open half-plane persist by Rouché's
theorem. If `κ` passes through a value `f x`, one root enters or leaves the half-plane at `x`. There
is no root for large `κ`.

## ii. Key results

- `halfPlaneRootCount` : The number of roots with multiplicity.
- `finite_setOf_im_pos_eq` : The set of the roots is finite.
- `halfPlaneRootCount_add_card` : The formula for the number of roots.
- `halfPlaneRootCount_eq_zero_iff` : The number is zero if and only if there is no root.
- `eventually_halfPlaneRootCount_eq_add_card` : The local variation of the number of roots.

## iii. Table of contents

- A. Values near the boundary
- B. The set of the roots
- C. The roots near a root in the open half-plane
- D. The roots near a real number
- E. The number of roots near a given value
- F. The formula for the number of roots

## iv. References

* None.
-/

public section

open Complex Filter Topology Set Metric Bornology
open UpperHalfPlane (isOpen_upperHalfPlaneSet)

/-!

## A. Values near the boundary

-/

/-- The number of roots `u` of `f u = κ` in the open upper half-plane, counted with multiplicity,
for a function `f` that is holomorphic there and not constant. The value is zero by convention if
there are infinitely many such roots. For other functions `f` the sum contains only the points where
`f` is analytic and `f - κ` has a zero of finite order. -/
@[expose] noncomputable def halfPlaneRootCount (f : ℂ → ℂ) (κ : ℂ) : ℕ :=
  ∑ᶠ u ∈ {u : ℂ | 0 < u.im}, analyticOrderNatAt (fun w => f w - κ) u

variable {f : ℂ → ℂ}

/-- The order of the zero of `f - κ` is zero at a point where `f` does not have the value `κ`. -/
private lemma order_eq_zero {κ u : ℂ} (h : f u ≠ κ) :
    analyticOrderNatAt (fun w => f w - κ) u = 0 := by
  by_contra h1
  exact h (sub_eq_zero.mp
    (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := fun w => f w - κ) h1))

/-- A sum over a set in which only the term of one element `a` can be different from zero is equal
to that term. -/
private lemma finsum_mem_eq_single {g : ℂ → ℕ} {s : Set ℂ} {a : ℂ} (ha : a ∈ s)
    (h : ∀ u ∈ s, u ≠ a → g u = 0) : ∑ᶠ u ∈ s, g u = g a := by
  rw [finsum_eq_single _ a fun u hu => ?_]
  · simp [ha]
  · by_cases hus : u ∈ s
    · simp [hus, h u hus hu]
    · simp [hus]

/-!

## B. The set of the roots

-/

/-- Let `f` be continuous on the closed upper half-plane, holomorphic on the open half-plane and
zero in the limit at infinity. The equation `f u = κ` with `κ ≠ 0` has finitely many roots in the
open half-plane if the roots do not accumulate at a real number. -/
lemma finite_setOf_im_pos_eq (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ : ℂ} (hκ : κ ≠ 0)
    (hreal : ∀ x : ℝ, f x = κ → ∃ δ > 0, ∀ u ∈ ball (x : ℂ) δ, 0 < u.im → f u ≠ κ) :
    {u : ℂ | 0 < u.im ∧ f u = κ}.Finite := by
  by_contra hinf
  obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 (norm_pos_iff.mpr hκ)
  have hsub : {u : ℂ | 0 < u.im ∧ f u = κ} ⊆ closedBall (0 : ℂ) R ∩ {u | 0 ≤ u.im} := by
    rintro u ⟨hu, hfu⟩
    refine ⟨?_, hu.le⟩
    rw [mem_closedBall_zero_iff]
    by_contra h
    have h1 := hR u hu.le (not_le.mp h)
    rw [hfu] at h1
    exact lt_irrefl _ h1
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall_inter_im_nonneg R) hsub
  have hfreq : ∃ᶠ u in 𝓝[≠] z, 0 < u.im ∧ f u = κ := accPt_iff_frequently_nhdsNE.mp hacc
  have hz0 : 0 ≤ z.im := hz.2
  rcases eq_or_lt_of_le hz0 with hzi | hzi
  · -- A real accumulation point.
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← hzi])
    have hcl : z ∈ closure {u : ℂ | 0 < u.im ∧ f u = κ} := mem_closure_iff_frequently.mpr
      (hfreq.filter_mono nhdsWithin_le_nhds)
    have hfz : f z = κ := by
      have h1 : ContinuousWithinAt f {u : ℂ | 0 < u.im ∧ f u = κ} z :=
        (hc z hz0).mono fun u hu => le_of_lt hu.1
      have h2 := h1.mem_closure_image hcl
      have h3 : f '' {u : ℂ | 0 < u.im ∧ f u = κ} ⊆ {κ} := by
        rintro _ ⟨u, hu, rfl⟩
        exact hu.2
      simpa using closure_mono h3 h2
    obtain ⟨δ, hδ, hball⟩ := hreal z.re (by rw [hzr]; exact hfz)
    rw [hzr] at hball
    obtain ⟨u, ⟨hu, hfu⟩, hub⟩ :=
      (hfreq.and_eventually (nhdsWithin_le_nhds (ball_mem_nhds z hδ))).exists
    exact hball u hub hu hfu
  · -- An accumulation point in the open half-plane.
    have han := hd.analyticOnNhd isOpen_upperHalfPlaneSet
    have heq : EqOn f (fun _ => κ) {u | 0 < u.im} :=
      han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_halfSpace_im_gt 0).isPreconnected hzi (hfreq.mono fun _ hu => hu.2)
    have h1 : 0 < ((|R| + 1 : ℝ) * I : ℂ).im := by
      rw [im_ofReal_mul, I_im, mul_one]
      positivity
    have h2 := hR _ h1.le (by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R])
    rw [heq h1] at h2
    exact lt_irrefl _ h2

/-!

## C. The roots near a root in the open half-plane

-/

/-- Let `p` be a point of the open half-plane. In a small disk about `p` the number of roots of
`f u = κ`, counted with multiplicity, is for `κ` close to `κ₀` equal to the multiplicity of `p` as a
root of `f u = κ₀`. -/
private lemma eventually_interior (hd : DifferentiableOn ℂ f {u | 0 < u.im}) {κ₀ : ℝ} {p : ℂ}
    (hp : 0 < p.im) (hfin : {u : ℂ | 0 < u.im ∧ f u = κ₀}.Finite) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝 κ₀,
      ∑ᶠ u ∈ ball p r ∩ {u | 0 < u.im}, analyticOrderNatAt (fun w => f w - (κ : ℝ)) u =
        analyticOrderNatAt (fun w => f w - κ₀) p := by
  have han := hd.analyticOnNhd isOpen_upperHalfPlaneSet
  have hnhds : {u : ℂ | 0 < u.im} ∩ ({u : ℂ | 0 < u.im ∧ f u = κ₀} \ {p})ᶜ ∈ 𝓝 p :=
    inter_mem (isOpen_upperHalfPlaneSet.mem_nhds hp)
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hcb : closedBall p r ⊆ {u : ℂ | 0 < u.im} ∩ ({u : ℂ | 0 < u.im ∧ f u = κ₀} \ {p})ᶜ :=
    (closedBall_subset_ball hr.2).trans hball
  have hne : ∀ u ∈ closedBall p r, u ≠ p → f u ≠ κ₀ := fun u hu hup hfu =>
    (hcb hu).2 ⟨⟨(hcb hu).1, hfu⟩, hup⟩
  have hba : AnalyticOnNhd ℂ f (closedBall p r) := han.mono fun u hu => (hcb hu).1
  have hinter : ball p r ∩ {u | 0 < u.im} = ball p r :=
    inter_eq_left.mpr fun u hu => (hcb (ball_subset_closedBall hu)).1
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ u ∈ sphere p r, η ≤ ‖f u - κ₀‖ := by
    have hcs : ContinuousOn (fun u => ‖f u - κ₀‖) (sphere p r) :=
      ((hba.continuousOn.mono sphere_subset_closedBall).sub continuousOn_const).norm
    obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere p r).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hr.1.le) hcs
    refine ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (hne u₁ (sphere_subset_closedBall hu₁) ?_)),
      fun u hu => hmin hu⟩
    exact ne_of_mem_sphere hu₁ hr.1.ne'
  filter_upwards [ball_mem_nhds κ₀ hη] with κ hκ
  rw [hinter, ← TauCeti.rouche (f := fun w => f w - κ₀) (g := fun w => f w - κ)
    (hba.sub analyticOnNhd_const) (hba.sub analyticOnNhd_const) (fun u hu => ?_)]
  · refine finsum_mem_eq_single (mem_ball_self hr.1) fun u hu hup => ?_
    exact order_eq_zero (hne u (ball_subset_closedBall hu) hup)
  · refine lt_of_lt_of_le ?_ (hηs u hu)
    rw [mem_ball, Real.dist_eq] at hκ
    have h1 : f u - κ₀ - (f u - κ) = ((κ - κ₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, norm_real]
    exact hκ

/-!

## D. The roots near a real number

-/

/-- The sign of the imaginary part of an approximate solution of `c v = t`. -/
private lemma im_sign {c v : ℂ} {t : ℝ} (hci : c.im ≠ 0) (ht : t ≠ 0)
    (h : ‖(t : ℂ) - c * v‖ ≤ |c.im| / 4 * ‖v‖) : 0 < v.im ↔ 0 < -t * c.im := by
  have hc0 : c ≠ 0 := fun h => hci (by simp [h])
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hic : |c.im| ≤ ‖c‖ := abs_im_le_norm c
  have h1 : 3 / 4 * (‖c‖ * ‖v‖) ≤ |t| := by
    have h2 := norm_sub_norm_le (c * v) (t : ℂ)
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_sub_rev] at h2
    nlinarith [mul_le_mul_of_nonneg_right hic (norm_nonneg v)]
  have h3 : |-t * c.im - normSq c * v.im| ≤ |t * c.im| / 3 := by
    have h4 : (((t : ℂ) - c * v) * (starRingEnd ℂ) c).im = -t * c.im - normSq c * v.im := by
      simp only [mul_im, sub_re, sub_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im,
        normSq_apply]
      ring
    rw [← h4]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, abs_mul]
    calc ‖(t : ℂ) - c * v‖ * ‖c‖ ≤ |c.im| / 4 * ‖v‖ * ‖c‖ := by gcongr
      _ = |c.im| / 3 * (3 / 4 * (‖c‖ * ‖v‖)) := by ring
      _ ≤ |c.im| / 3 * |t| := by gcongr
      _ = _ := by ring
  have hN : 0 < normSq c := normSq_pos.mpr hc0
  have htc : 0 < |t * c.im| := abs_pos.mpr (mul_ne_zero ht hci)
  obtain ⟨h5, h6⟩ := abs_le.mp h3
  constructor
  · intro hv
    by_contra hneg
    have h7 : |t * c.im| = t * c.im := abs_of_nonneg (by linarith)
    nlinarith [mul_pos hN hv]
  · intro hpos
    have h7 : |t * c.im| = -(t * c.im) := abs_of_neg (by linarith)
    by_contra hneg
    nlinarith [mul_nonneg hN.le (neg_nonneg.mpr (not_lt.mp hneg))]

/-- The projection of the plane on the closed upper half-plane. -/
private noncomputable def halfProj (u : ℂ) : ℂ := ⟨u.re, max u.im 0⟩

/-- The projection to the closed upper half-plane does not move the points of the half-plane. -/
private lemma halfProj_of_nonneg {u : ℂ} (hu : 0 ≤ u.im) : halfProj u = u :=
  Complex.ext rfl (max_eq_left hu)

/-- The projection to the closed upper half-plane does not increase distances. -/
private lemma norm_halfProj_sub_le (u w : ℂ) : ‖halfProj u - halfProj w‖ ≤ ‖u - w‖ := by
  have h1 : |max u.im 0 - max w.im 0| ≤ |u.im - w.im| := abs_max_sub_max_le_abs _ _ _
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [normSq_apply, normSq_apply]
  simp only [halfProj, sub_re, sub_im]
  nlinarith [sq_le_sq' (neg_le_of_abs_le (h1.trans (le_refl _))) (le_of_abs_le h1),
    sq_abs (u.im - w.im)]

/-- If the increment of `f` between two points differs from `c (u - w)` by at most `ε |u - w|` with
`ε < |c|`, then `f` takes different values at the two points. -/
private lemma eq_of_norm_sub_sub_le {c u w : ℂ} {ε : ℝ} (hε : ε < ‖c‖)
    (h : ‖f u - f w - c * (u - w)‖ ≤ ε * ‖u - w‖) (hf : f u = f w) : u = w := by
  rw [hf, sub_self, zero_sub, norm_neg, norm_mul] at h
  by_contra hne
  have h1 : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- A root `u` of `f u = κ` in the open upper half-plane near a real number `x` with the real value
`f x = κ₀` and the approximate derivative `c` exists only if `κ - κ₀` and `Im c` have opposite
signs. -/
private lemma mul_im_pos_of_root {x κ κ₀ : ℝ} {c u : ℂ} (hx : f x = κ₀) (hci : c.im ≠ 0)
    (hui : 0 < u.im) (hfu : f u = κ)
    (h : ‖f u - f x - c * (u - x)‖ ≤ |c.im| / 4 * ‖u - x‖) : 0 < (κ₀ - κ) * c.im := by
  have hne : κ - κ₀ ≠ 0 := by
    intro h3
    have h4 : u = x := by
      refine eq_of_norm_sub_sub_le ?_ h (by rw [hfu, hx, sub_eq_zero.mp h3])
      linarith [abs_im_le_norm c, abs_pos.mpr hci]
    simp [h4] at hui
  have h2 : (κ : ℂ) - κ₀ = ((κ - κ₀ : ℝ) : ℂ) := by push_cast; ring
  rw [hfu, hx, h2] at h
  have h5 := (im_sign hci hne h).mp (by simpa using hui)
  linarith

/-- If `f` is analytic at `u` and its increments from `u` differ from `c (w - u)` by at most
`ε |w - u|` with `ε < |c|`, then `u` is a simple zero of `f - f u`. -/
private lemma analyticOrderNatAt_eq_one {c u κ : ℂ} {ε : ℝ} (han : AnalyticAt ℂ f u) (hε0 : 0 ≤ ε)
    (hε : ε < ‖c‖) (hfu : f u = κ)
    (h : ∀ᶠ w in 𝓝 u, ‖f w - f u - c * (w - u)‖ ≤ ε * ‖w - u‖) :
    analyticOrderNatAt (fun w => f w - κ) u = 1 := by
  have hder : deriv f u ≠ 0 := by
    intro hzero
    have h1 : HasDerivAt (fun w => f w - c * w) (0 - c) u := by
      have h2 := (hasDerivAt_id u).const_mul c
      rw [mul_one] at h2
      rw [← hzero]
      exact han.differentiableAt.hasDerivAt.fun_sub h2
    have h3 : ‖0 - c‖ ≤ ε := by
      refine h1.le_of_lip' hε0 ?_
      filter_upwards [h] with w hw
      have h5 : f w - c * w - (f u - c * u) = f w - f u - c * (w - u) := by ring
      rwa [h5]
    rw [zero_sub, norm_neg] at h3
    linarith
  have h6 := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder
  rw [hfu] at h6
  rw [analyticOrderNatAt, h6]
  rfl

/-- Extend `f` from the closed upper half-plane to the plane by `f (p u) + c (u - p u)` with the
projection `p` on the half-plane. A bound of `f w - f z - c (w - z)` by `ε |w - z|` in the
half-plane carries over to the extension. -/
private lemma norm_extension_sub_sub_le {c u w : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖f (halfProj u) - f (halfProj w) - c * (halfProj u - halfProj w)‖ ≤
      ε * ‖halfProj u - halfProj w‖) :
    ‖f (halfProj u) + c * (u - halfProj u) - (f (halfProj w) + c * (w - halfProj w)) -
      c * (u - w)‖ ≤ ε * ‖u - w‖ := by
  have h2 : f (halfProj u) + c * (u - halfProj u) - (f (halfProj w) + c * (w - halfProj w)) -
      c * (u - w) = f (halfProj u) - f (halfProj w) - c * (halfProj u - halfProj w) := by ring
  rw [h2]
  exact h.trans (by gcongr; exact norm_halfProj_sub_le u w)

/-- Let `f x = κ₀` at the real number `x`, and let `f` have the approximate derivative `c` in the
half-disc with center `x` and radius `δ`. If `κ - κ₀` is small and has the sign opposite to that of
`Im c`, then `f u = κ` has a root in the open half-disc. The root is the zero of a function on a
full disc that differs little from a linear function. -/
private lemma exists_root_near_boundary {x κ κ₀ δ r : ℝ} {c : ℂ} (hx : f x = κ₀)
    (hball : ∀ w ∈ ball (x : ℂ) δ, ∀ z ∈ ball (x : ℂ) δ,
      0 ≤ w.im → 0 ≤ z.im → ‖f w - f z - c * (w - z)‖ ≤ |c.im| / 4 * ‖w - z‖)
    (hr0 : 0 < r) (hr : r < δ) (hκ : |κ - κ₀| < ‖c‖ * r / 4) (hpos : 0 < (κ₀ - κ) * c.im) :
    ∃ z ∈ ball (x : ℂ) r, 0 < z.im ∧ f z = κ := by
  obtain ⟨hκne, hci⟩ := mul_ne_zero_iff.mp hpos.ne'
  have hc0 : c ≠ 0 := fun h => hci (by simp [h])
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hic : |c.im| ≤ ‖c‖ := abs_im_le_norm c
  set h : ℂ → ℂ := fun u => f (halfProj u) + c * (u - halfProj u) - κ with hh
  have hpx : halfProj x = x := halfProj_of_nonneg (by simp)
  have hhx : h x = ((κ₀ - κ : ℝ) : ℂ) := by
    simp only [hh, hpx, hx, sub_self, mul_zero, add_zero]
    push_cast
    ring
  have hmem {u : ℂ} (hu : u ∈ closedBall (x : ℂ) (r / 2)) : halfProj u ∈ ball (x : ℂ) δ := by
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_ball, dist_eq_norm, ← hpx]
    exact (norm_halfProj_sub_le u x).trans_lt (by linarith)
  have hlip : ∀ u ∈ closedBall (x : ℂ) (r / 2), ∀ w ∈ closedBall (x : ℂ) (r / 2),
      ‖h u - h w - c * (u - w)‖ ≤ |c.im| / 4 * ‖u - w‖ := fun u hu w hw => by
    simp only [hh, sub_sub_sub_cancel_right]
    exact norm_extension_sub_sub_le (by positivity)
      (hball _ (hmem hu) _ (hmem hw) (le_max_right _ _) (le_max_right _ _))
  have hq : |c.im| / 4 / ‖c‖ ≤ 1 / 4 := by
    rw [div_le_iff₀ hcn]
    linarith
  obtain ⟨z, hz, hz0, -, -, -⟩ := exists_unique_zero_of_norm_sub_sub_le (h := h) (x := (x : ℂ))
    (a := c) (r := r / 2) (q := |c.im| / 4 / ‖c‖) (by positivity) hc0 (by positivity)
    (by linarith) (fun u hu w hw => by
      rw [div_mul_cancel₀ _ hcn.ne']
      exact hlip u hu w hw) (by
      rw [hhx, norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc |κ - κ₀| ≤ 3 / 4 * ‖c‖ * (r / 2) := by nlinarith [mul_pos hcn hr0]
        _ ≤ _ := by gcongr; linarith)
  have hzi : 0 < z.im := by
    have h1 := hlip z hz x (mem_closedBall_self (by positivity))
    rw [hz0, hhx, zero_sub, ← ofReal_neg, neg_sub] at h1
    have h2 := (im_sign hci (sub_ne_zero.mpr (sub_ne_zero.mp hκne).symm) h1).mpr (by linarith)
    simpa using h2
  refine ⟨z, closedBall_subset_ball (by linarith) hz, hzi, ?_⟩
  simp only [hh, halfProj_of_nonneg hzi.le, sub_self, mul_zero, add_zero] at hz0
  exact sub_eq_zero.mp hz0

/-- Near a real number `x` at which `f` has the real value `κ₀` and the derivative `c` with a
nonzero imaginary part, the equation `f u = κ` has one simple root in the open half-plane if `κ -
κ₀` and `Im c` have opposite signs, and no root otherwise. -/
private lemma eventually_boundary (hd : DifferentiableOn ℂ f {u | 0 < u.im}) {x κ₀ : ℝ} {c : ℂ}
    (hx : f x = κ₀) (hci : c.im ≠ 0)
    (hs : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball (x : ℂ) δ, ∀ z ∈ ball (x : ℂ) δ,
      0 ≤ w.im → 0 ≤ z.im → ‖f w - f z - c * (w - z)‖ ≤ ε * ‖w - z‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝 κ₀,
      (∑ᶠ u ∈ ball (x : ℂ) r ∩ {u | 0 < u.im}, analyticOrderNatAt (fun w => f w - (κ : ℝ)) u =
        if 0 < (κ₀ - κ) * c.im then 1 else 0) := by
  have hia : 0 < |c.im| := abs_pos.mpr hci
  have hic : |c.im| / 4 < ‖c‖ := by linarith [abs_im_le_norm c]
  obtain ⟨δ, hδ, hball⟩ := hs (|c.im| / 4) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hr⟩
  have hη : 0 < ‖c‖ * r / 4 := by nlinarith
  filter_upwards [ball_mem_nhds κ₀ hη] with κ hκ
  rw [mem_ball, Real.dist_eq] at hκ
  have hsub : ball (x : ℂ) r ⊆ ball (x : ℂ) δ := ball_subset_ball hr.le
  split_ifs with hpos
  · obtain ⟨z, hzb, hzi, hfz⟩ := exists_root_near_boundary hx hball hr0 hr hκ hpos
    rw [finsum_mem_eq_single (show z ∈ ball (x : ℂ) r ∩ {u | 0 < u.im} from ⟨hzb, hzi⟩)
      fun u hu huz => ?_]
    · refine analyticOrderNatAt_eq_one (hd.analyticOnNhd isOpen_upperHalfPlaneSet z hzi)
        (by positivity) hic hfz ?_
      filter_upwards [isOpen_ball.mem_nhds (hsub hzb), isOpen_upperHalfPlaneSet.mem_nhds hzi]
        with w hw hwi
      exact hball w hw z (hsub hzb) (le_of_lt hwi) hzi.le
    · exact order_eq_zero fun hfu => huz (eq_of_norm_sub_sub_le hic
        (hball u (hsub hu.1) z (hsub hzb) (le_of_lt hu.2) hzi.le) (hfu.trans hfz.symm))
  · exact finsum_mem_eq_zero_of_forall_eq_zero fun u hu => order_eq_zero fun hfu =>
      hpos (mul_im_pos_of_root hx hci hu.2 hfu
        (hball u (hsub hu.1) x (mem_ball_self hδ) (le_of_lt hu.2) (by simp)))

/-!

## E. The number of roots near a given value

-/

/-- Distinct points of a finite set have disjoint discs of radius `r` around them, with a positive
distance between the discs, if `r` is small enough. -/
private lemma eventually_two_mul_lt_dist (A : Finset ℂ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 2 * r < dist p q := by
  rw [Filter.eventually_all_finset]
  intro p _
  rw [Filter.eventually_all_finset]
  intro q _
  by_cases hpq : p = q
  · exact Eventually.of_forall fun r h => absurd hpq h
  · have h1 : 0 < dist p q / 2 := half_pos (dist_pos.mpr hpq)
    filter_upwards [Ioo_mem_nhdsGT h1] with r hr _
    linarith [hr.2]

/-- Let `f` be continuous on the closed upper half-plane and zero in the limit at infinity. If an
open set contains all solutions `u` of `f u = κ₀` in the closed half-plane, with `κ₀ ≠ 0`, then it
contains all solutions of `f u = κ` for `κ` near `κ₀`. -/
private lemma eventually_forall_root_mem (hc : ContinuousOn f {u | 0 ≤ u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) {V : Set ℂ}
    (hV : IsOpen V) (hA : ∀ u : ℂ, 0 ≤ u.im → f u = κ₀ → u ∈ V) :
    ∀ᶠ κ : ℝ in 𝓝 κ₀, ∀ u : ℂ, 0 ≤ u.im → f u = κ → u ∈ V := by
  obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 (half_pos (abs_pos.mpr hκ₀))
  set C : Set ℂ := (closedBall (0 : ℂ) R ∩ {u | 0 ≤ u.im}) ∩ Vᶜ
  have hCc : IsCompact C := (isCompact_closedBall_inter_im_nonneg R).inter_right hV.isClosed_compl
  have himg : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hc.mono fun u hu => hu.1.2)).isClosed
  have hnot : (κ₀ : ℂ) ∉ f '' C := by
    rintro ⟨u, hu, hfu⟩
    exact hu.2 (hA u hu.1.2 hfu)
  have h1 : ∀ᶠ κ : ℝ in 𝓝 κ₀, (κ : ℂ) ∉ f '' C :=
    continuous_ofReal.continuousAt.eventually (himg.isOpen_compl.mem_nhds hnot)
  filter_upwards [h1, ball_mem_nhds κ₀ (half_pos (abs_pos.mpr hκ₀))] with κ hκ hκ' u hu hfu
  by_contra hcon
  refine hκ ⟨u, ⟨⟨?_, hu⟩, hcon⟩, hfu⟩
  rw [mem_closedBall_zero_iff]
  by_contra h2
  have h3 := hR u hu (not_le.mp h2)
  rw [hfu, norm_real, Real.norm_eq_abs] at h3
  rw [mem_ball, Real.dist_eq] at hκ'
  have h4 := abs_sub_abs_le_abs_sub κ₀ κ
  rw [abs_sub_comm] at h4
  linarith

/-- The number of roots in a part of the upper half-plane is the sum of the multiplicities over the
set of the roots in that part. -/
private lemma finsum_mem_inter_im_pos (S : Set ℂ) (κ : ℂ) :
    ∑ᶠ u ∈ S ∩ {u | 0 < u.im}, analyticOrderNatAt (fun w => f w - κ) u =
      ∑ᶠ u ∈ S ∩ {u : ℂ | 0 < u.im ∧ f u = κ}, analyticOrderNatAt (fun w => f w - κ) u := by
  refine finsum_mem_inter_support_eq' _ _ _ fun u hu => ?_
  have hfu : f u = κ := by
    by_contra h
    exact hu (order_eq_zero h)
  simp [hfu]

/-- The roots for `κ` near `κ₀` are near the roots for `κ₀`. -/
private lemma eventually_count_eq_sum (hc : ContinuousOn f {u | 0 ≤ u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hfin : ∀ κ : ℝ, 0 < κ → {u : ℂ | 0 < u.im ∧ f u = κ}.Finite) (A : Finset ℂ)
    (hA : ∀ u : ℂ, 0 ≤ u.im → f u = κ₀ → u ∈ A) (N : ℂ → ℝ → ℕ)
    (hN : ∀ p ∈ A, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝 κ₀,
      ∑ᶠ u ∈ ball p r ∩ {u | 0 < u.im}, analyticOrderNatAt (fun w => f w - (κ : ℝ)) u = N p κ) :
    ∀ᶠ κ in 𝓝 κ₀, halfPlaneRootCount f (κ : ℝ) = ∑ p ∈ A, N p κ := by
  obtain ⟨r, ⟨hr, hrsep⟩, hr0⟩ := (((Filter.eventually_all_finset A).mpr hN).and
    (eventually_two_mul_lt_dist A) |>.and self_mem_nhdsWithin).exists
  have hcover := eventually_forall_root_mem hc h0 hκ₀.ne' (V := ⋃ p ∈ A, ball p r)
    (isOpen_biUnion fun _ _ => isOpen_ball)
    fun u hu hfu => mem_biUnion (hA u hu hfu) (mem_ball_self hr0)
  filter_upwards [hcover, (Filter.eventually_all_finset A).mpr hr,
    Ioi_mem_nhds hκ₀] with κ hκ hκN hκ0
  have hκfin := hfin κ hκ0
  set t : ℂ → Set ℂ := fun p => ball p r ∩ {u : ℂ | 0 < u.im ∧ f u = κ} with ht
  have hdisj : (A : Set ℂ).PairwiseDisjoint t := fun p hp q hq hpq => by
    refine Set.disjoint_left.mpr fun u hu hu' => ?_
    have h1 := hrsep p hp q hq hpq
    have h2 := dist_triangle_left p q u
    have h3 := mem_ball.mp hu.1
    have h4 := mem_ball.mp hu'.1
    linarith
  have hunion : ⋃ p ∈ (A : Set ℂ), t p = {u : ℂ | 0 < u.im ∧ f u = κ} := by
    ext u
    simp only [mem_iUnion, ht, mem_inter_iff, exists_prop, Finset.mem_coe]
    constructor
    · rintro ⟨p, -, -, hu⟩
      exact hu
    · rintro ⟨hu, hfu⟩
      obtain ⟨p, hp, hup⟩ := mem_iUnion₂.mp (hκ u hu.le hfu)
      exact ⟨p, hp, hup, hu, hfu⟩
  have h1 := finsum_mem_inter_im_pos (f := f) univ κ
  rw [univ_inter, univ_inter] at h1
  rw [halfPlaneRootCount, h1, ← hunion,
    finsum_mem_biUnion hdisj A.finite_toSet fun p _ => hκfin.subset inter_subset_right,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← hκN p hp, finsum_mem_inter_im_pos]

/-!

## F. The formula for the number of roots

-/

/-- The equation `f u = κ` with `κ ≠ 0` has finitely many roots in the open upper half-plane if `f`
has a nonzero derivative, from within the half-plane, at every real number `x` with `f x = κ`. The
function `f` is continuous on the closed half-plane, holomorphic on the open half-plane and zero in
the limit at infinity. -/
private lemma finite_setOf_im_pos_eq_of_deriv (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) {κ : ℂ} (hκ : κ ≠ 0)
    (hs : ∀ x : ℝ, f x = κ → ∃ c : ℂ, c ≠ 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ u ∈ ball (x : ℂ) δ, 0 ≤ u.im →
      ‖f u - f x - c * (u - x)‖ ≤ ε * ‖u - x‖) :
    {u : ℂ | 0 < u.im ∧ f u = κ}.Finite := by
  refine finite_setOf_im_pos_eq hc hd h0 hκ fun x hx => ?_
  obtain ⟨c, hc0, h⟩ := hs x hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  obtain ⟨δ, hδ, hball⟩ := h (‖c‖ / 2) (by positivity)
  refine ⟨δ, hδ, fun u hu hui hfu => ?_⟩
  have h1 := eq_of_norm_sub_sub_le (by linarith) (hball u hu hui.le) (hfu.trans hx.symm)
  simp [h1] at hui

/-- The local variation of the number of roots. Let `f` be as in `halfPlaneRootCount_add_card`. For
`κ` near `κ₀ > 0` the number of roots for `κ` is the number for `κ₀` plus the number of the real
numbers `x` with `f x = κ₀` at which `κ - κ₀` and the imaginary part of the derivative have opposite
signs. -/
lemma eventually_halfPlaneRootCount_eq_add_card (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) (c : ℝ → ℂ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (W₀ : Finset ℝ) (hW₀ : ∀ x : ℝ, x ∈ W₀ ↔ f x = κ₀) (hci : ∀ x ∈ W₀, (c x).im ≠ 0)
    (hs : ∀ x ∈ W₀, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball (x : ℂ) δ, ∀ z ∈ ball (x : ℂ) δ,
      0 ≤ w.im → 0 ≤ z.im → ‖f w - f z - c x * (w - z)‖ ≤ ε * ‖w - z‖)
    (hfin : ∀ κ : ℝ, 0 < κ → {u : ℂ | 0 < u.im ∧ f u = κ}.Finite) :
    ∀ᶠ κ : ℝ in 𝓝 κ₀, halfPlaneRootCount f κ =
      halfPlaneRootCount f κ₀ + (W₀.filter fun x => 0 < (κ₀ - κ) * (c x).im).card := by
  set Z : Finset ℂ := (hfin κ₀ hκ₀).toFinset with hZ
  have hmemZ {p : ℂ} : p ∈ Z ↔ 0 < p.im ∧ f p = κ₀ := by simp [hZ]
  set B : Finset ℂ := W₀.map ⟨((↑) : ℝ → ℂ), ofReal_injective⟩ with hB
  have hZB : Disjoint Z B := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu'
    simpa using (hmemZ.mp hu).1
  -- The number of roots for `κ` near the point `p` of the closed half-plane.
  set N : ℂ → ℝ → ℕ := fun p κ => if 0 < p.im then
    analyticOrderNatAt (fun w => f w - κ₀) p else
      if 0 < (κ₀ - κ) * (c p.re).im then 1 else 0 with hN
  have hroots (u : ℂ) (hu : 0 ≤ u.im) (hfu : f u = κ₀) : u ∈ Z ∪ B := by
    rcases eq_or_lt_of_le hu with hui | hui
    · have hur : ((u.re : ℝ) : ℂ) = u := Complex.ext (by simp) (by simp [← hui])
      exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨u.re, (hW₀ _).mpr (by rw [hur]; exact hfu), hur⟩)
    · exact Finset.mem_union_left _ (hmemZ.mpr ⟨hui, hfu⟩)
  have hcount := eventually_count_eq_sum hc h0 hκ₀ hfin (Z ∪ B) hroots N fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · simp only [hN, (hmemZ.mp hp).1, ite_true]
      exact eventually_interior hd (hmemZ.mp hp).1 (hfin κ₀ hκ₀)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      simpa [hN] using eventually_boundary hd ((hW₀ x).mp hx) (hci x hx) (hs x hx)
  have hZcount : halfPlaneRootCount f κ₀ =
      ∑ p ∈ Z, analyticOrderNatAt (fun w => f w - κ₀) p := by
    have h1 := finsum_mem_inter_im_pos (f := f) univ κ₀
    rw [univ_inter, univ_inter] at h1
    rw [halfPlaneRootCount, h1, ← finsum_mem_coe_finset, hZ, Set.Finite.coe_toFinset]
  filter_upwards [hcount] with κ h1
  rw [h1, hZcount, Finset.sum_union hZB]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => by simp only [hN, (hmemZ.mp hp).1, ite_true]
  · rw [hB, Finset.sum_map, Finset.card_filter]
    simp [hN]

/-- The contribution `1[κ ≤ p, s < 0] - 1[κ < p, s > 0]` of a crossing at the height `p` in the
direction `s` to the difference of the two sides of the formula for the number of roots. -/
private noncomputable def crossingTerm (p s κ : ℝ) : ℤ :=
  (if κ ≤ p ∧ s < 0 then 1 else 0) - (if κ < p ∧ 0 < s then 1 else 0)

/-- The contribution of a crossing is zero above its height. -/
private lemma crossingTerm_eq_zero {p s κ : ℝ} (h : p < κ) : crossingTerm p s κ = 0 := by
  simp [crossingTerm, h.not_gt, h.not_ge]

/-- If `κ` passes through the height `p` of a crossing with the direction `s ≠ 0`, then the jump of
the contribution of the crossing is compensated by the root that enters or leaves there. -/
private lemma eventually_crossingTerm {p s : ℝ} (hs : s ≠ 0) (κ₀ : ℝ) :
    ∀ᶠ κ in 𝓝 κ₀, p ≠ κ →
      (if p = κ₀ ∧ 0 < (κ₀ - κ) * s then 1 else 0) + crossingTerm p s κ = crossingTerm p s κ₀ := by
  rcases lt_trichotomy p κ₀ with h | h | h
  · filter_upwards [eventually_gt_nhds h] with κ h8 _
    simp [crossingTerm_eq_zero h, crossingTerm_eq_zero h8, h.ne]
  · subst h
    refine Eventually.of_forall fun κ h7 => ?_
    rcases lt_or_gt_of_ne h7 with h8 | h8 <;> rcases lt_or_gt_of_ne hs with h9 | h9
    · have h10 : 0 < (p - κ) * s := mul_pos_of_neg_of_neg (by linarith) h9
      simp [crossingTerm, h9, h10, h8.not_gt, h8.not_ge, h9.not_gt]
    · have h10 : ¬ 0 < (p - κ) * s :=
        not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) h9.le)
      simp [crossingTerm, h10, h8.not_gt, h8.not_ge, h9.not_gt]
    · have h10 : ¬ 0 < (p - κ) * s :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) h9.le)
      simp [crossingTerm, h9, h10, h8, h8.le, h9.not_gt]
    · have h10 : 0 < (p - κ) * s := mul_pos (by linarith) h9
      simp [crossingTerm, h9, h10, h8, h8.le, h9.not_gt]
  · filter_upwards [eventually_lt_nhds h] with κ h8 _
    simp [crossingTerm, h.ne', h, h.le, h8, h8.le]

/-- Continuation along the positive half-line. Let a function `D` on the half-line be locally
constant apart from its values at finitely many points, in the sense that `D κ = D κ₀` for `κ` near
`κ₀` outside the exceptional set. If `D κ = a` for large `κ`, then `D κ = a` for all `κ > 0`. -/
private lemma eq_of_eventually_atTop_of_locally_eq {α : Type*} {D : ℝ → α} {a : α} (E : Finset ℝ)
    (hlocal : ∀ κ₀ : ℝ, 0 < κ₀ → ∀ᶠ κ in 𝓝 κ₀, κ ∉ E → D κ = D κ₀)
    (hlarge : ∀ᶠ κ in atTop, D κ = a) {κ : ℝ} (hκ : 0 < κ) : D κ = a := by
  set U : Set ℝ := {κ₀ | ∀ᶠ κ in 𝓝 κ₀, κ ∉ E → D κ = a}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun κ₀ hκ₀ => eventually_eventually_nhds.mpr hκ₀
  have hdense (κ₀ : ℝ) : ∃ᶠ κ in 𝓝 κ₀, κ ∉ E :=
    mem_closure_iff_frequently.mp (E.finite_toSet.countable.dense_compl (𝕜 := ℝ) κ₀)
  have hne : (Ioi (0 : ℝ) ∩ U).Nonempty := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hlarge
    refine ⟨max K 0 + 1, lt_of_le_of_lt (le_max_right K 0) (lt_add_one _), ?_⟩
    filter_upwards [Ioi_mem_nhds (lt_add_one (max K 0))] with κ hκ _
    exact hK κ ((le_max_left _ _).trans (le_of_lt hκ))
  have hzero {κ₀ : ℝ} (hκ₀ : κ₀ ∈ closure U ∩ Ioi 0) : D κ₀ = a := by
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ := ((mem_closure_iff_frequently.mp hκ₀.1).and_eventually
      (eventually_eventually_nhds.mpr (hlocal κ₀ hκ₀.2))).exists
    obtain ⟨κ₂, hκ₂, h1, h2⟩ := ((hdense κ₁).and_eventually (hκ₁.and hκ₁')).exists
    exact (h2 hκ₂).symm.trans (h1 hκ₂)
  have hcl : closure U ∩ Ioi 0 ⊆ U := fun κ₀ hκ₀ => by
    have h1 := hlocal κ₀ hκ₀.2
    rw [hzero hκ₀] at h1
    exact h1
  have hall := isPreconnected_Ioi.subset_of_closure_inter_subset hUo hne hcl
  exact hzero ⟨subset_closure (hall hκ), hκ⟩

/-- A function that is continuous on the closed upper half-plane and zero in the limit at infinity
is bounded on the closed half-plane. -/
private lemma exists_norm_le_of_tendsto (hc : ContinuousOn f {u | 0 ≤ u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) :
    ∃ M : ℝ, ∀ u : ℂ, 0 ≤ u.im → ‖f u‖ ≤ M := by
  obtain ⟨R, hR⟩ := exists_forall_norm_lt_of_tendsto h0 one_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall_inter_im_nonneg R).exists_bound_of_continuousOn
    (hc.mono inter_subset_right)
  refine ⟨max M 1, fun u hu => ?_⟩
  by_cases h : ‖u‖ ≤ R
  · exact (hM u ⟨by simpa using h, hu⟩).trans (le_max_left _ _)
  · exact (hR u hu (not_le.mp h)).le.trans (le_max_right _ _)

/-- The number of roots in the upper half-plane. Let `f` be continuous on the closed upper
half-plane, holomorphic on the open half-plane and zero in the limit at infinity. Let `W` be a
finite set of real numbers that contains all `x` for which `f x` is a positive real number. For `x ∈
W` let `f x = P x` be real and let `f` be strictly differentiable at `x` from within the closed
half-plane with a derivative `c x` that is not real. For every `κ > 0` the number of the roots `u`
of `f u = κ` in the open half-plane, with multiplicity, plus the number of `x ∈ W` with `P x ≥ κ`
and `Im c x < 0` is equal to the number of `x ∈ W` with `P x > κ` and `Im c x > 0`. -/
lemma halfPlaneRootCount_add_card (hc : ContinuousOn f {u | 0 ≤ u.im})
    (hd : DifferentiableOn ℂ f {u | 0 < u.im})
    (h0 : Tendsto f (cobounded ℂ ⊓ 𝓟 {u | 0 ≤ u.im}) (𝓝 0)) (W : Finset ℝ) (P : ℝ → ℝ)
    (c : ℝ → ℂ) (hP : ∀ x ∈ W, f x = P x) (hci : ∀ x ∈ W, (c x).im ≠ 0)
    (hs : ∀ x ∈ W, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball (x : ℂ) δ, ∀ z ∈ ball (x : ℂ) δ,
      0 ≤ w.im → 0 ≤ z.im → ‖f w - f z - c x * (w - z)‖ ≤ ε * ‖w - z‖)
    (hW : ∀ x κ : ℝ, 0 < κ → f x = κ → x ∈ W) {κ : ℝ} (hκ : 0 < κ) :
    {u : ℂ | 0 < u.im ∧ f u = κ}.Finite ∧
      halfPlaneRootCount f κ + (W.filter fun x => κ ≤ P x ∧ (c x).im < 0).card =
        (W.filter fun x => κ < P x ∧ 0 < (c x).im).card := by
  have hfin (κ : ℝ) (hκ : 0 < κ) : {u : ℂ | 0 < u.im ∧ f u = κ}.Finite :=
    finite_setOf_im_pos_eq_of_deriv hc hd h0 (ofReal_ne_zero.mpr hκ.ne') fun x hx => by
      have hxW := hW x κ hκ hx
      refine ⟨c x, fun h => hci x hxW (by simp [h]), fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hball⟩ := hs x hxW ε hε
      exact ⟨δ, hδ, fun u hu hui => hball u hu x (mem_ball_self hδ) hui (by simp)⟩
  refine ⟨hfin κ hκ, ?_⟩
  -- The difference of the two sides is locally constant and zero for large `κ`.
  have hD0 : (halfPlaneRootCount f κ : ℤ) + ∑ x ∈ W, crossingTerm (P x) (c x).im κ = 0 := by
    refine eq_of_eventually_atTop_of_locally_eq (W.image P) (D := fun κ : ℝ =>
      (halfPlaneRootCount f κ : ℤ) + ∑ x ∈ W, crossingTerm (P x) (c x).im κ)
      (fun κ₀ hκ₀ => ?_) ?_ hκ
    · have hW₀ (x : ℝ) : x ∈ W.filter (fun x => P x = κ₀) ↔ f x = κ₀ := by
        rw [Finset.mem_filter]
        refine ⟨fun h => by rw [hP x h.1, h.2], fun h => ⟨hW x κ₀ hκ₀ h, ?_⟩⟩
        exact_mod_cast (hP x (hW x κ₀ hκ₀ h)).symm.trans h
      filter_upwards [eventually_halfPlaneRootCount_eq_add_card hc hd h0 c hκ₀ _ hW₀
        (fun x hx => hci x (Finset.mem_filter.mp hx).1)
        (fun x hx => hs x (Finset.mem_filter.mp hx).1) hfin,
        (Filter.eventually_all_finset W).mpr fun x hx =>
          eventually_crossingTerm (p := P x) (hci x hx) κ₀] with κ h1 h2 h3
      rw [h1, Finset.filter_filter, Finset.card_filter]
      push_cast
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x hx => h2 x hx fun h => h3 (Finset.mem_image.mpr ⟨x, hx, h⟩)
    · obtain ⟨M, hM⟩ := exists_norm_le_of_tendsto hc h0
      filter_upwards [eventually_gt_atTop M] with κ hκ
      have h1 : halfPlaneRootCount f κ = 0 := finsum_mem_eq_zero_of_forall_eq_zero fun u hu =>
        order_eq_zero fun h => by
          have h1 := hM u (le_of_lt hu)
          rw [h, norm_real, Real.norm_eq_abs] at h1
          linarith [le_abs_self κ]
      rw [h1, Nat.cast_zero, zero_add]
      refine Finset.sum_eq_zero fun x hx => crossingTerm_eq_zero ?_
      have h2 := hM x (by simp)
      rw [hP x hx, norm_real, Real.norm_eq_abs] at h2
      linarith [le_abs_self (P x)]
  simp only [crossingTerm, Finset.sum_sub_distrib, Finset.sum_boole] at hD0
  zify
  linarith

/-- The number of roots in the open upper half-plane is zero if and only if there is no root. The
set of the roots is assumed to be finite. -/
lemma halfPlaneRootCount_eq_zero_iff (hd : DifferentiableOn ℂ f {u | 0 < u.im}) {κ : ℂ}
    (hfin : {u : ℂ | 0 < u.im ∧ f u = κ}.Finite) :
    halfPlaneRootCount f κ = 0 ↔ ∀ u : ℂ, 0 < u.im → f u ≠ κ := by
  constructor
  · intro h u hu hfu
    have han : AnalyticAt ℂ (fun w => f w - κ) u :=
      (hd.analyticOnNhd isOpen_upperHalfPlaneSet u hu).sub analyticAt_const
    have hsupp : ({u : ℂ | 0 < u.im} ∩
        Function.support (analyticOrderNatAt fun w => f w - κ)).Finite := by
      refine hfin.subset fun w hw => ⟨hw.1, ?_⟩
      by_contra h1
      exact hw.2 (order_eq_zero h1)
    have h0 : analyticOrderNatAt (fun w => f w - κ) u = 0 := by
      by_contra hne
      rw [halfPlaneRootCount, ← finsum_mem_inter_support,
        finsum_mem_eq_finite_toFinset_sum _ hsupp,
        Finset.sum_eq_zero_iff] at h
      exact hne (h u (by simpa using ⟨hu, hne⟩))
    rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact han.analyticOrderAt_ne_zero.mpr (by simp [hfu]) h0
    · -- A function that is constant near `u` has infinitely many roots.
      have h1 := analyticOrderAt_eq_top.mp h0
      have h2 : {w : ℂ | 0 < w.im ∧ f w = κ} ∈ 𝓝 u := by
        filter_upwards [h1, isOpen_upperHalfPlaneSet.mem_nhds hu] with w hw hwi
        exact ⟨hwi, sub_eq_zero.mp hw⟩
      exact infinite_of_mem_nhds u h2 hfin
  · exact fun h => finsum_mem_eq_zero_of_forall_eq_zero fun u hu => order_eq_zero (h u hu)
