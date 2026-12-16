/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Plasma.MagneticSurface.Quasisymmetry
public import Plasma.MagneticSurface.StraightFieldLine
import ForMathlib.InverseSqrtIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The second invariant and the radial drift in a bounce

The mean radial drift of a trapped particle from its second invariant.

## i. Overview

On a surface with the Boozer angles `θ` and `ζ` a field line is `θ = α + ι ζ`, where `α` is the
label of the line. The length element along the line is `dl = (H / B) dζ` with `H = G + ι I`. The
electrostatic potential is constant on the surface, and `E` is the kinetic energy of a particle with
the mass `m` and the magnetic moment `μ`. The parallel speed is `|u| = √(2 (E - μ B) / m)`, and the
second invariant of the motion between two turning points is

`J(α) = ∮ m |u| dl = 2 ∫ m |u| (H / B) dζ`.

The radial drift, the sum of the gradient and curvature drifts, gives for the flux `Φ`

`dΦ/dt = -(μ B + m u²) (G ∂B/∂θ - I ∂B/∂ζ) / (q B H)`.

The sum of this drift over a bounce, with `dt = H dζ / (B |u|)`, is `(1 / q) ∂J/∂α`. A particle
stays on the surface on average exactly if `J` does not depend on the field line at first order. The
drift itself is not zero.

The flux `Φ` is the toroidal flux divided by `2 π`. Both directions of the motion contribute
equally. The drift along the surface and the change of `Φ` during the bounce are neglected, as is
correct at first order in the gyroradius.

In a well where `∂B/∂θ` has one sign and `I = 0` the displacement is not zero. This is the case for
the local wells between two coils of a field with ripple, away from the midplane. In an axisymmetric
field, and more generally in a quasisymmetric field, the displacement is zero for each well.

## ii. Key results

- `Plasma.lineAction` : The second invariant.
- `Plasma.radialDrift`, `Plasma.bounceDisplacement` : The radial drift and its sum over a bounce.
- `Plasma.inner_gradientCurvatureDrift_flux` : The relation to the gradient and curvature drifts.
- `Plasma.hasDerivAt_lineAction` : The derivative of the second invariant.
- `Plasma.hasDerivAt_lineAction_displacement` : Its relation to the radial displacement.
- `Plasma.bounceDisplacement_neg` : The displacement in a local well.
- `Plasma.bounceDisplacement_eq_zero` : The displacement in a quasisymmetric field.
- `Plasma.ripple_displacement_neg`, `Plasma.banana_displacement_eq_zero` : A local ripple well and
  an axisymmetric banana.

## iii. Table of contents

- A. The second invariant and the drift
- B. The derivative with respect to the field line
- C. The displacement in a bounce
- D. Ripple and symmetry

## iv. References

* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open Set MeasureTheory InnerProductSpace Filter
open scoped Topology

/-!

## A. The second invariant and the drift

-/

/-- The parallel speed `√(2 (E - μ B) / m)` of a particle with the kinetic energy `E`. -/
noncomputable def parallelSpeedOfField (m E μ B : ℝ) : ℝ := √(2 / m * (E - μ * B))

/-- The second invariant `2 ∫ m |u| (H / B) dζ` of the motion on a field line with the strength `B`
as a function of the toroidal angle. The interval from `c` to `d` contains the well. -/
noncomputable def lineAction (m E μ H : ℝ) (B : ℝ → ℝ) (c d : ℝ) : ℝ :=
  2 * ∫ ζ in Icc c d, m * parallelSpeedOfField m E μ (B ζ) * (H / B ζ)

/-- The rate of change of the flux `Φ` by the gradient and curvature drifts, for the derivatives
`Bθ` and `Bζ` of the field strength `B` on the surface and the parallel velocity `u`. -/
noncomputable def radialDrift (q m μ G I ι B Bθ Bζ u : ℝ) : ℝ :=
  -((μ * B + m * u ^ 2) * (G * Bθ - I * Bζ) / (q * B * (G + ι * I)))

open Space Matrix in
/-- The scalar product of `∇Φ` and the drift velocity `(μ B + m u²) B ⨯ ∇B / (q B³)`, in terms of
the Boozer coordinates. The drift velocity is that in a static equilibrium, where the component of
the curvature within the surface is that of `∇B / B`. -/
lemma inner_gradientCurvatureDrift_flux {q m μ G I ι β u Bv Bθ Bζ Bp : ℝ}
    {gΦ gθ gζ : EuclideanSpace ℝ (Fin 3)} (hB : 0 < Bv)
    (hJ : Bv ^ 2 = (G + ι * I) * inverseJacobian gΦ gθ gζ) :
    ⟪((μ * Bv + m * u ^ 2) / (q * Bv ^ 3)) • ((β • gΦ + I • gθ + G • gζ) ⨯ₑ₃
      (Bp • gΦ + Bθ • gθ + Bζ • gζ)), gΦ⟫_ℝ = radialDrift q m μ G I ι Bv Bθ Bζ u := by
  have hH : G + ι * I ≠ 0 := by
    intro h
    rw [h, zero_mul] at hJ
    exact (pow_pos hB 2).ne' hJ
  have h1 : ⟪(β • gΦ + I • gθ + G • gζ) ⨯ₑ₃ (Bp • gΦ + Bθ • gθ + Bζ • gζ), gΦ⟫_ℝ =
      -(inverseJacobian gΦ gθ gζ * (G * Bθ - I * Bζ)) := by
    simp only [inverseJacobian, inner_eq_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have h2 : inverseJacobian gΦ gθ gζ = Bv ^ 2 / (G + ι * I) := by
    rw [hJ, mul_div_cancel_left₀ _ hH]
  rw [real_inner_smul_left, h1, h2, radialDrift]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  field_simp

/-!

## B. The derivative with respect to the field line

-/

/-- The inverse square root of the absolute value of a function with simple zeros is integrable. -/
private lemma integrableOn_inv_sqrt_abs {F : ℝ → ℝ} {c d : ℝ} (hF : Continuous F)
    (hzero : ∀ ζ ∈ Icc c d, F ζ = 0 → ∃ F', F' ≠ 0 ∧ HasDerivAt F F' ζ) :
    IntegrableOn (fun ζ => (√|F ζ|)⁻¹) (Icc c d) := by
  have h1 := integrableOn_inv_sqrt_abs_sub (U := fun ζ => -F ζ) (E := 0) (c := c) (d := d)
    hF.neg.continuousOn fun ζ hζ h => by
      obtain ⟨F', hF', hd⟩ := hzero ζ hζ (by linarith)
      exact ⟨-F', neg_ne_zero.mpr hF', hd.fun_neg⟩
  simpa only [zero_sub, neg_neg] using h1

/-- The integral of a continuous function divided by the square root of a function with simple
zeros. -/
private lemma integrableOn_mul_inv_sqrt {F k : ℝ → ℝ} {c d : ℝ} (hF : Continuous F)
    (hk : Continuous k) (hzero : ∀ ζ ∈ Icc c d, F ζ = 0 → ∃ F', F' ≠ 0 ∧ HasDerivAt F F' ζ) :
    IntegrableOn (fun ζ => k ζ * (√(F ζ))⁻¹) (Icc c d) := by
  have h1 := integrableOn_inv_sqrt_abs hF hzero
  have h2 : IntegrableOn (fun ζ => (√(F ζ))⁻¹) (Icc c d) := by
    refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt 0 (F ζ) with h | h
    · rw [abs_of_nonneg h]
    · rw [Real.sqrt_eq_zero'.mpr h.le, inv_zero]
      positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc c d) hk.continuousOn
  exact h2.bdd_mul (c := C) hk.aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))

/-- A uniform Lipschitz bound for a function with a continuous derivative. -/
private lemma exists_lipschitz_bound {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (α₀ c d : ℝ) : ∃ L, 0 ≤ L ∧ ∀ ζ ∈ Icc c d, ∀ α ∈ Metric.ball α₀ 1,
      |f α ζ - f α₀ ζ| ≤ L * |α - α₀| := by
  have h1 : Continuous fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (1, 0) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨L, hL⟩ := ((isCompact_Icc (a := α₀ - 1) (b := α₀ + 1)).prod
    (isCompact_Icc (a := c) (b := d))).exists_bound_of_continuousOn h1.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun ζ hζ α hα => ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun α => f α ζ) (fderiv ℝ (Function.uncurry f) (x, ζ) (1, 0)) x :=
    HasFDerivAt.comp_hasDerivAt (f := fun α => (α, ζ)) x
      (hf.differentiable one_ne_zero (x, ζ)).hasFDerivAt
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x ζ))
  have hsub : Metric.ball α₀ 1 ⊆ Icc (α₀ - 1) (α₀ + 1) := by
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self
  have h2 := (convex_ball α₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun α => f α ζ) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => (hL (x, ζ) ⟨hsub hx, hζ⟩).trans (le_max_left L 0))
    (Metric.mem_ball_self one_pos) hα
  simpa only [Real.norm_eq_abs] using h2

/-- An estimate for the change of the product `√x w`. The change of the square root is at most
the change of `x` divided by the root of the initial value. -/
private lemma abs_sqrt_mul_sub_sqrt_mul_le {x₀ x w₀ w h Lx Lw W : ℝ} (h0 : x₀ ≠ 0)
    (hx : |x - x₀| ≤ Lx * h) (hW : |w| ≤ W) (hw : |w - w₀| ≤ Lw * h) :
    |√x * w - √x₀ * w₀| ≤ (Lx * W * (√|x₀|)⁻¹ + √x₀ * Lw) * h := by
  have h1 := (abs_sqrt_sub_sqrt_le h0 x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have h2 : 0 ≤ Lx * h := (abs_nonneg _).trans hx
  calc |√x * w - √x₀ * w₀| = |(√x - √x₀) * w + √x₀ * (w - w₀)| := by ring_nf
    _ ≤ |√x - √x₀| * |w| + √x₀ * |w - w₀| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x₀)]
    _ ≤ (√|x₀|)⁻¹ * (Lx * h) * W + √x₀ * (Lw * h) := by gcongr
    _ = (Lx * W * (√|x₀|)⁻¹ + √x₀ * Lw) * h := by ring

/-- The derivative of `∫ √F w dζ` with respect to a parameter, where `F` has simple zeros. The
derivative of the square root has a singularity at the zeros, which is integrable. -/
private lemma hasDerivAt_integral_sqrt_mul {F w : ℝ → ℝ → ℝ} {α₀ c d : ℝ} {F' w' : ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hw : ContDiff ℝ 1 (Function.uncurry w))
    (hF' : ∀ ζ, HasDerivAt (fun α => F α ζ) (F' ζ) α₀)
    (hw' : ∀ ζ, HasDerivAt (fun α => w α ζ) (w' ζ) α₀) (hF'c : Continuous F') (hw'c : Continuous w')
    (hzero : ∀ ζ ∈ Icc c d, F α₀ ζ = 0 → ∃ D, D ≠ 0 ∧ HasDerivAt (F α₀) D ζ) :
    HasDerivAt (fun α => ∫ ζ in Icc c d, √(F α ζ) * w α ζ)
      (∫ ζ in Icc c d, (F' ζ / (2 * √(F α₀ ζ)) * w α₀ ζ + √(F α₀ ζ) * w' ζ)) α₀ := by
  have hline (α : ℝ) {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
      Continuous (f α) := hf.continuous.comp (by fun_prop : Continuous fun ζ : ℝ => (α, ζ))
  have hcont (α : ℝ) : Continuous fun ζ => √(F α ζ) * w α ζ :=
    (hline α hF).sqrt.mul (hline α hw)
  obtain ⟨LF, -, hLF⟩ := exists_lipschitz_bound hF α₀ c d
  obtain ⟨Lw, -, hLw⟩ := exists_lipschitz_bound hw α₀ c d
  obtain ⟨W, hW⟩ := ((isCompact_Icc (a := α₀ - 1) (b := α₀ + 1)).prod
    (isCompact_Icc (a := c) (b := d))).exists_bound_of_continuousOn hw.continuous.continuousOn
  have hinv := integrableOn_inv_sqrt_abs (hline α₀ hF) hzero
  have hne : ∀ᵐ ζ ∂volume.restrict (Icc c d), F α₀ ζ ≠ 0 := by
    have h1 := volume_setOf_eq_zero_of_hasDerivAt (U := F α₀) (E := 0) hzero
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    convert h1 using 2
    ext ζ
    simp [and_assoc]
  have hsub : Metric.ball α₀ 1 ⊆ Icc (α₀ - 1) (α₀ + 1) := by
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self
  set bound : ℝ → ℝ := fun ζ => LF * W * (√|F α₀ ζ|)⁻¹ + √(F α₀ ζ) * Lw
  have hbi : IntegrableOn bound (Icc c d) :=
    (hinv.const_mul _).add (((hline α₀ hF).sqrt.mul_const _).integrableOn_Icc)
  have hlip : ∀ᵐ ζ ∂volume.restrict (Icc c d), ∀ α ∈ Metric.ball α₀ 1,
      ‖√(F α ζ) * w α ζ - √(F α₀ ζ) * w α₀ ζ‖ ≤ bound ζ * ‖α - α₀‖ := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with ζ h0 hζ α hα
    exact abs_sqrt_mul_sub_sqrt_mul_le h0 (hLF ζ hζ α hα) (hW (α, ζ) ⟨hsub hα, hζ⟩)
      (hLw ζ hζ α hα)
  have hmeas : AEStronglyMeasurable
      (fun ζ => F' ζ / (2 * √(F α₀ ζ)) * w α₀ ζ + √(F α₀ ζ) * w' ζ)
      (volume.restrict (Icc c d)) := by
    have hm1 := (hline α₀ hF).measurable
    have hm2 := (hline α₀ hw).measurable
    have hm3 := hF'c.measurable
    have hm4 := hw'c.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hdiff : ∀ᵐ ζ ∂volume.restrict (Icc c d), HasDerivAt (fun α => √(F α ζ) * w α ζ)
      (F' ζ / (2 * √(F α₀ ζ)) * w α₀ ζ + √(F α₀ ζ) * w' ζ) α₀ := by
    filter_upwards [hne] with ζ h0
    exact ((hF' ζ).sqrt h0).fun_mul (hw' ζ)
  have hm : AEStronglyMeasurable (fun ζ => ContinuousLinearMap.toSpanSingleton ℝ
      (F' ζ / (2 * √(F α₀ ζ)) * w α₀ ζ + √(F α₀ ζ) * w' ζ)) (volume.restrict (Icc c d)) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_aestronglyMeasurable
      hmeas
  obtain ⟨h1, h2⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun α ζ => √(F α ζ) * w α ζ) (Metric.ball_mem_nhds α₀ one_pos)
    (fun α _ => (hcont α).aestronglyMeasurable) ((hcont α₀).integrableOn_Icc) hm hlip hbi
    (hdiff.mono fun ζ h => h.hasFDerivAt)
  refine h2.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply h1]
  simp

/-- A well of the field strength `g` on a field line, between the turning points `a` and `b`, for a
particle with the energy `E` and the magnetic moment `μ`. The motion is not possible in the rest of
the interval from `c` to `d`, and the field strength has a derivative different from zero where the
parallel velocity is zero. -/
structure IsLineWell (E μ : ℝ) (g : ℝ → ℝ) (c a b d : ℝ) : Prop where
  /-- The well has positive length. -/
  lt : a < b
  /-- The left turning point is in the interval. -/
  left_le : c ≤ a
  /-- The right turning point is in the interval. -/
  le_right : b ≤ d
  /-- The motion is possible between the turning points. -/
  inside : ∀ ζ ∈ Ioo a b, μ * g ζ < E
  /-- The motion is not possible outside. -/
  outside : ∀ ζ ∈ Icc c d, ζ ∉ Ioo a b → E ≤ μ * g ζ
  /-- The field strength has a derivative different from zero at the turning points. -/
  regular : ∀ ζ ∈ Icc c d, μ * g ζ = E → ∃ g', g' ≠ 0 ∧ HasDerivAt g g' ζ

variable {m E μ q G I ι : ℝ}

/-- The argument of the square root in the parallel speed has simple zeros. -/
private lemma speed_regular (hm : 0 < m) (hμ : 0 < μ) {g : ℝ → ℝ} {c d : ℝ}
    (hreg : ∀ ζ ∈ Icc c d, μ * g ζ = E → ∃ g', g' ≠ 0 ∧ HasDerivAt g g' ζ) :
    ∀ ζ ∈ Icc c d, 2 / m * (E - μ * g ζ) = 0 →
      ∃ D, D ≠ 0 ∧ HasDerivAt (fun ζ => 2 / m * (E - μ * g ζ)) D ζ := fun ζ hζ h => by
  have h1 : E - μ * g ζ = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨g', hg', hd⟩ := hreg ζ hζ (by linarith)
  exact ⟨2 / m * -(μ * g'), by simp [hg', hμ.ne', hm.ne'],
    ((hd.const_mul μ).const_sub E).const_mul _⟩

/-- The partial derivative of a function of two variables with respect to the first. -/
private lemma hasDerivAt_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x y : ℝ) :
    HasDerivAt (fun x => f x y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun x => (x, y)) x
    (hf.differentiable one_ne_zero (x, y)).hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- The partial derivative of a function of two variables with respect to the second. -/
private lemma hasDerivAt_snd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x y : ℝ) :
    HasDerivAt (f x) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (f := fun y => (x, y)) y
    (hf.differentiable one_ne_zero (x, y)).hasFDerivAt
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- The derivative of the field strength along a field line `θ = α + ι ζ`. -/
private lemma hasDerivAt_line {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (α ι ζ : ℝ) :
    HasDerivAt (fun ζ => f (α + ι * ζ) ζ) (ι * deriv (fun θ => f θ ζ) (α + ι * ζ) +
      deriv (f (α + ι * ζ)) ζ) ζ := by
  have h1 : HasDerivAt (fun ζ : ℝ => (α + ι * ζ, ζ)) (ι, (1 : ℝ)) ζ := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id ζ)
    simpa using ((hasDerivAt_id ζ).const_mul ι).const_add α
  refine (HasFDerivAt.comp_hasDerivAt (f := fun ζ => (α + ι * ζ, ζ)) ζ
    (hf.differentiable one_ne_zero (α + ι * ζ, ζ)).hasFDerivAt h1).congr_deriv ?_
  rw [(hasDerivAt_fst hf _ _).deriv, (hasDerivAt_snd hf _ _).deriv]
  have h2 : ((ι, (1 : ℝ)) : ℝ × ℝ) = ι • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h2, map_add, map_smul, smul_eq_mul]

/-- The partial derivatives of the field strength are continuous along a field line. -/
private lemma continuous_partials {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (α ι : ℝ) : Continuous (fun ζ => deriv (fun θ => f θ ζ) (α + ι * ζ)) ∧
      Continuous fun ζ => deriv (f (α + ι * ζ)) ζ := by
  have h1 (v : ℝ × ℝ) : Continuous fun ζ : ℝ =>
      fderiv ℝ (Function.uncurry f) (α + ι * ζ, ζ) v :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop :
      Continuous fun ζ : ℝ => (α + ι * ζ, ζ))).clm_apply continuous_const
  simp only [(hasDerivAt_fst hf _ _).deriv, (hasDerivAt_snd hf _ _).deriv]
  exact ⟨h1 _, h1 _⟩

/-- The derivative of the second invariant with respect to the label `α` of the field line. The
contribution of the turning points is zero because the parallel speed is zero there. -/
lemma hasDerivAt_lineAction {B : ℝ → ℝ → ℝ} (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hpos : ∀ θ ζ, 0 < B θ ζ) (hm : 0 < m) (hμ : 0 < μ) (H : ℝ) {α₀ c d : ℝ}
    (hreg : ∀ ζ ∈ Icc c d, μ * B (α₀ + ι * ζ) ζ = E →
      ∃ g', g' ≠ 0 ∧ HasDerivAt (fun ζ => B (α₀ + ι * ζ) ζ) g' ζ) :
    HasDerivAt (fun α => lineAction m E μ H (fun ζ => B (α + ι * ζ) ζ) c d)
      (2 * ∫ ζ in Icc c d, -((μ * B (α₀ + ι * ζ) ζ +
          m * parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ) ^ 2) *
            deriv (fun θ => B θ ζ) (α₀ + ι * ζ) * H /
              (B (α₀ + ι * ζ) ζ ^ 2 * parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ)))) α₀ := by
  have hline : ContDiff ℝ 1 (Function.uncurry fun α ζ => B (α + ι * ζ) ζ) :=
    hB.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 + ι * p.2, p.2))
  have hBα (ζ : ℝ) : HasDerivAt (fun α => B (α + ι * ζ) ζ)
      (deriv (fun θ => B θ ζ) (α₀ + ι * ζ)) α₀ := by
    have h1 := (hasDerivAt_fst hB (α₀ + ι * ζ) ζ).differentiableAt.hasDerivAt
    exact HasDerivAt.comp_add_const α₀ (ι * ζ) h1
  have hBc : Continuous fun ζ => B (α₀ + ι * ζ) ζ :=
    hB.continuous.comp (by fun_prop : Continuous fun ζ : ℝ => (α₀ + ι * ζ, ζ))
  have hB' := (continuous_partials hB α₀ ι).1
  have h1 := hasDerivAt_integral_sqrt_mul (α₀ := α₀) (c := c) (d := d)
    (F := fun α ζ => 2 / m * (E - μ * B (α + ι * ζ) ζ))
    (w := fun α ζ => m * H / B (α + ι * ζ) ζ)
    (F' := fun ζ => 2 / m * -(μ * deriv (fun θ => B θ ζ) (α₀ + ι * ζ)))
    (w' := fun ζ => -(m * H * deriv (fun θ => B θ ζ) (α₀ + ι * ζ)) / B (α₀ + ι * ζ) ζ ^ 2)
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hline)))
    (contDiff_const.div hline fun p => (hpos _ _).ne')
    (fun ζ => (((hBα ζ).const_mul μ).const_sub E).const_mul _)
    (fun ζ => ((hasDerivAt_const α₀ (m * H)).fun_div (hBα ζ) (hpos _ _).ne').congr_deriv (by ring))
    (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
      fun ζ => (pow_pos (hpos _ _) 2).ne')
    (speed_regular hm hμ hreg)
  have h2 : (fun α => lineAction m E μ H (fun ζ => B (α + ι * ζ) ζ) c d) = fun α =>
      2 * ∫ ζ in Icc c d, √(2 / m * (E - μ * B (α + ι * ζ) ζ)) * (m * H / B (α + ι * ζ) ζ) := by
    funext α
    rw [lineAction]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun ζ _ => ?_
    simp only [parallelSpeedOfField]
    ring
  rw [h2]
  refine (h1.const_mul 2).congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun ζ _ => ?_
  simp only [parallelSpeedOfField]
  have h3 := (hpos (α₀ + ι * ζ) ζ).ne'
  set u := √(2 / m * (E - μ * B (α₀ + ι * ζ) ζ))
  rcases eq_or_ne u 0 with hu | hu
  · simp [hu]
  · field_simp
    ring

/-!

## C. The displacement in a bounce

-/

/-- The change of the flux `Φ` in a bounce, the integral of the radial drift over the time. The time
element is `dt = H dζ / (B |u|)` with `H = G + ι I`, and the factor two is for the two directions of
the motion. The arguments are the derivatives `Bθ` and `Bζ` and the strength `B` along the field
line. -/
noncomputable def bounceDisplacement (q m E μ G I ι : ℝ) (B Bθ Bζ : ℝ → ℝ) (c d : ℝ) : ℝ :=
  2 * ∫ ζ in Icc c d,
    radialDrift q m μ G I ι (B ζ) (Bθ ζ) (Bζ ζ) (parallelSpeedOfField m E μ (B ζ)) *
      ((G + ι * I) / (B ζ * parallelSpeedOfField m E μ (B ζ)))

/-- The drift that is proportional to the derivative of the field strength along the field line
gives no displacement in a bounce. The integrand is the derivative of `-m |u| / B`. -/
private lemma integral_total_derivative (hm : 0 < m) (hμ : 0 < μ) {g g' : ℝ → ℝ}
    (hg : ∀ ζ, HasDerivAt g (g' ζ) ζ) (hg' : Continuous g') (hpos : ∀ ζ, 0 < g ζ) {c a b d : ℝ}
    (hwell : IsLineWell E μ g c a b d) :
    IntegrableOn (fun ζ => (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ /
        (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ))) (Icc c d) ∧
      ∫ ζ in Icc c d, (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ /
        (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ)) = 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun ζ => (hg ζ).continuousAt
  have huc : Continuous fun ζ => parallelSpeedOfField m E μ (g ζ) := by
    unfold parallelSpeedOfField
    fun_prop
  have hint : IntegrableOn (fun ζ => (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ /
      (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ))) (Icc c d) := by
    have h1 := integrableOn_mul_inv_sqrt (F := fun ζ => 2 / m * (E - μ * g ζ))
      (k := fun ζ => (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ / g ζ ^ 2)
      (by fun_prop) (((by fun_prop : Continuous fun ζ =>
        (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ)).div (hgc.pow 2)
          fun ζ => (pow_pos (hpos ζ) 2).ne') (speed_regular hm hμ hwell.regular)
    refine h1.congr_fun (fun ζ _ => ?_) measurableSet_Icc
    simp only [parallelSpeedOfField]
    rw [div_mul_eq_div_div, ← div_eq_mul_inv]
  refine ⟨hint, ?_⟩
  have hsub : Ioo a b ⊆ Icc c d :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hwell.left_le hwell.le_right)
  have hout {ζ : ℝ} (hζ : E ≤ μ * g ζ) : parallelSpeedOfField m E μ (g ζ) = 0 :=
    Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub fun ζ hζ => by
    rw [hout (hwell.outside ζ hζ.1 hζ.2), mul_zero, div_zero], ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hwell.lt.le]
  have ha : parallelSpeedOfField m E μ (g a) = 0 := hout (hwell.outside a
    ⟨hwell.left_le, hwell.lt.le.trans hwell.le_right⟩ fun h => lt_irrefl a h.1)
  have hb : parallelSpeedOfField m E μ (g b) = 0 := hout (hwell.outside b
    ⟨hwell.left_le.trans hwell.lt.le, hwell.le_right⟩ fun h => lt_irrefl b h.2)
  have hint' : IntervalIntegrable (fun ζ => (μ * g ζ +
      m * parallelSpeedOfField m E μ (g ζ) ^ 2) * g' ζ /
        (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ))) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hwell.lt.le]
    exact hint.mono_set hsub
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hwell.lt.le
    (f := fun ζ => -(m * parallelSpeedOfField m E μ (g ζ) / g ζ))
    (((continuous_const.mul huc).div hgc fun ζ => (hpos ζ).ne').neg.continuousOn)
    (fun ζ hζ => ?_) hint'
  · rw [h1, ha, hb]
    simp
  · have h2 : 0 < 2 / m * (E - μ * g ζ) :=
      mul_pos (by positivity) (by linarith [hwell.inside ζ hζ])
    have h3 : HasDerivAt (fun ζ => parallelSpeedOfField m E μ (g ζ))
        (2 / m * -(μ * g' ζ) / (2 * parallelSpeedOfField m E μ (g ζ))) ζ :=
      ((((hg ζ).const_mul μ).const_sub E).const_mul (2 / m)).sqrt h2.ne'
    refine (((h3.const_mul m).fun_div (hg ζ) (hpos ζ).ne').fun_neg).congr_deriv ?_
    have h4 : parallelSpeedOfField m E μ (g ζ) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    have h5 := (hpos ζ).ne'
    field_simp
    ring

/-- The integrand of the displacement in terms of the derivatives across and along the field line.
-/
private lemma displacement_integrand (hH : G + ι * I ≠ 0) {B u : ℝ} (hB : B ≠ 0) (Bθ Bζ : ℝ) :
    radialDrift q m μ G I ι B Bθ Bζ u * ((G + ι * I) / (B * u)) =
      1 / q * -((μ * B + m * u ^ 2) * Bθ * (G + ι * I) / (B ^ 2 * u)) +
        I / q * ((μ * B + m * u ^ 2) * (ι * Bθ + Bζ) / (B ^ 2 * u)) := by
  rw [radialDrift]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨H, rfl⟩ : ∃ H, G = H - ι * I := ⟨G + ι * I, by ring⟩
  rw [sub_add_cancel] at hH ⊢
  field_simp
  ring

/-- The derivative of the second invariant with respect to the label of the field line is the
product of the charge and the change of the flux `Φ` in a bounce. -/
lemma hasDerivAt_lineAction_displacement {B : ℝ → ℝ → ℝ} (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hpos : ∀ θ ζ, 0 < B θ ζ) (hm : 0 < m) (hμ : 0 < μ) (hq : q ≠ 0) (hH : G + ι * I ≠ 0)
    {α₀ c a b d : ℝ} (hwell : IsLineWell E μ (fun ζ => B (α₀ + ι * ζ) ζ) c a b d) :
    HasDerivAt (fun α => lineAction m E μ (G + ι * I) (fun ζ => B (α + ι * ζ) ζ) c d)
      (q * bounceDisplacement q m E μ G I ι (fun ζ => B (α₀ + ι * ζ) ζ)
        (fun ζ => deriv (fun θ => B θ ζ) (α₀ + ι * ζ)) (fun ζ => deriv (B (α₀ + ι * ζ)) ζ) c d)
      α₀ := by
  refine (hasDerivAt_lineAction hB hpos hm hμ (G + ι * I) hwell.regular).congr_deriv ?_
  obtain ⟨hB1, hB2⟩ := continuous_partials hB α₀ ι
  obtain ⟨h1, h2⟩ := integral_total_derivative hm hμ (hasDerivAt_line hB α₀ ι) (by fun_prop)
    (fun ζ => hpos _ _) hwell
  have hBc : Continuous fun ζ => B (α₀ + ι * ζ) ζ :=
    hB.continuous.comp (by fun_prop : Continuous fun ζ : ℝ => (α₀ + ι * ζ, ζ))
  have huc : Continuous fun ζ => parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ) := by
    unfold parallelSpeedOfField
    fun_prop
  have h3 : IntegrableOn (fun ζ => -((μ * B (α₀ + ι * ζ) ζ +
      m * parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ) ^ 2) *
        deriv (fun θ => B θ ζ) (α₀ + ι * ζ) * (G + ι * I) /
          (B (α₀ + ι * ζ) ζ ^ 2 * parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ)))) (Icc c d) := by
    have h4 := integrableOn_mul_inv_sqrt (F := fun ζ => 2 / m * (E - μ * B (α₀ + ι * ζ) ζ))
      (k := fun ζ => -((μ * B (α₀ + ι * ζ) ζ +
        m * parallelSpeedOfField m E μ (B (α₀ + ι * ζ) ζ) ^ 2) *
          deriv (fun θ => B θ ζ) (α₀ + ι * ζ) * (G + ι * I)) / B (α₀ + ι * ζ) ζ ^ 2)
      (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun ζ => (pow_pos (hpos _ _) 2).ne') (speed_regular hm hμ hwell.regular)
    refine h4.congr_fun (fun ζ _ => ?_) measurableSet_Icc
    simp only [parallelSpeedOfField]
    rw [neg_div, neg_mul, ← div_eq_mul_inv, div_mul_eq_div_div]
  rw [bounceDisplacement]
  simp only [displacement_integrand hH (hpos _ _).ne']
  rw [integral_add (h3.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, h2]
  have h5 (X : ℝ) : 2 * X = q * (2 * (1 / q * X + I / q * 0)) := by
    field_simp
    ring
  exact h5 _

/-!

## D. Ripple and symmetry

-/

/-- In a field without poloidal covariant component a particle in a well where the field strength
increases with the poloidal angle has a displacement to smaller `Φ` in each bounce, for positive
charge. -/
lemma bounceDisplacement_neg (hm : 0 < m) (hμ : 0 < μ) (hq : 0 < q) (hG : 0 < G)
    {g Bθ Bζ : ℝ → ℝ} (hg : Continuous g) (hBθ : Continuous Bθ) (hpos : ∀ ζ, 0 < g ζ)
    {c a b d : ℝ} (hwell : IsLineWell E μ g c a b d) (hsign : ∀ ζ ∈ Ioo a b, 0 < Bθ ζ) :
    bounceDisplacement q m E μ G 0 ι g Bθ Bζ c d < 0 := by
  have hsub : Ioo a b ⊆ Icc c d :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hwell.left_le hwell.le_right)
  have huc : Continuous fun ζ => parallelSpeedOfField m E μ (g ζ) := by
    unfold parallelSpeedOfField
    fun_prop
  have hGne : G + ι * 0 ≠ 0 := by rw [mul_zero, add_zero]; exact hG.ne'
  have hform (ζ : ℝ) : radialDrift q m μ G 0 ι (g ζ) (Bθ ζ) (Bζ ζ)
      (parallelSpeedOfField m E μ (g ζ)) *
        ((G + ι * 0) / (g ζ * parallelSpeedOfField m E μ (g ζ))) =
      -(1 / q * ((μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * Bθ ζ * G /
        (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ)))) := by
    rw [displacement_integrand hGne (hpos ζ).ne', mul_zero, add_zero]
    ring
  rw [bounceDisplacement]
  simp only [hform]
  rw [integral_neg, mul_neg, neg_lt_zero, integral_const_mul]
  refine mul_pos two_pos (mul_pos (by positivity) ?_)
  have hint : IntegrableOn (fun ζ => (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) *
      Bθ ζ * G / (g ζ ^ 2 * parallelSpeedOfField m E μ (g ζ))) (Icc c d) := by
    have h4 := integrableOn_mul_inv_sqrt (F := fun ζ => 2 / m * (E - μ * g ζ))
      (k := fun ζ => (μ * g ζ + m * parallelSpeedOfField m E μ (g ζ) ^ 2) * Bθ ζ * G / g ζ ^ 2)
      (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun ζ => (pow_pos (hpos _) 2).ne') (speed_regular hm hμ hwell.regular)
    refine h4.congr_fun (fun ζ _ => ?_) measurableSet_Icc
    simp only [parallelSpeedOfField]
    rw [← div_eq_mul_inv, div_mul_eq_div_div]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub fun ζ hζ => by
    have h1 : parallelSpeedOfField m E μ (g ζ) = 0 := Real.sqrt_eq_zero'.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hwell.outside ζ hζ.1 hζ.2]))
    rw [h1, mul_zero, div_zero], ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hwell.lt.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun ζ hζ => ?_) hwell.lt
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hwell.lt.le]
    exact hint.mono_set hsub
  · have h2 : 0 < parallelSpeedOfField m E μ (g ζ) := Real.sqrt_pos.mpr
      (mul_pos (by positivity) (by linarith [hwell.inside ζ hζ]))
    have h3 := hpos ζ
    have h4 := hsign ζ hζ
    positivity

/-- The integrand of the displacement in a field that depends on the angles in the combination
`M θ - N ζ`, with the derivative `f'` of the field strength `g`. It is proportional to the integrand
for a field with the derivative `(M ι - N) f'` along the line. -/
private lemma displacement_integrand_quasisymmetric {M N g f' u : ℝ} (hH : G + ι * I ≠ 0)
    (hk : M * ι - N ≠ 0) (hg : g ≠ 0) :
    radialDrift q m μ G I ι g (M * f') (-N * f') u * ((G + ι * I) / (g * u)) =
      -((M * G + N * I) / (q * (M * ι - N))) *
        ((μ * g + m * u ^ 2) * ((M * ι - N) * f') / (g ^ 2 * u)) := by
  rw [radialDrift]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hH' : G + I * ι ≠ 0 := by rwa [mul_comm I]
  field_simp
  ring

/-- In a quasisymmetric field the displacement in a bounce is zero for each well. -/
lemma bounceDisplacement_eq_zero {M N : ℤ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hpos : ∀ χ, 0 < f χ) (hm : 0 < m) (hμ : 0 < μ) (hH : G + ι * I ≠ 0) {α c a b d : ℝ}
    (hwell : IsLineWell E μ (fun ζ => f (M * (α + ι * ζ) - N * ζ)) c a b d) :
    bounceDisplacement q m E μ G I ι (fun ζ => f (M * (α + ι * ζ) - N * ζ))
      (fun ζ => deriv (fun θ => f (M * θ - N * ζ)) (α + ι * ζ))
      (fun ζ => deriv (fun ζ' => f (M * (α + ι * ζ) - N * ζ')) ζ) c d = 0 := by
  have hfd (χ : ℝ) : HasDerivAt f (deriv f χ) χ := (hf.differentiable one_ne_zero χ).hasDerivAt
  have hf' := hf.continuous_deriv le_rfl
  have hθ (ζ : ℝ) : deriv (fun θ => f (M * θ - N * ζ)) (α + ι * ζ) =
      M * deriv f (M * (α + ι * ζ) - N * ζ) := by
    have h1 : HasDerivAt (fun θ : ℝ => M * θ - N * ζ) M (α + ι * ζ) := by
      simpa using ((hasDerivAt_id (α + ι * ζ)).const_mul (M : ℝ)).sub_const (N * ζ)
    have h2 : HasDerivAt (fun θ => f (M * θ - N * ζ))
        (deriv f (M * (α + ι * ζ) - N * ζ) * M) (α + ι * ζ) :=
      HasDerivAt.comp (α + ι * ζ) (hfd _) h1
    rw [h2.deriv, mul_comm]
  have hζ (ζ : ℝ) : deriv (fun ζ' => f (M * (α + ι * ζ) - N * ζ')) ζ =
      -N * deriv f (M * (α + ι * ζ) - N * ζ) := by
    have h1 : HasDerivAt (fun ζ' : ℝ => M * (α + ι * ζ) - N * ζ') (-N) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (N : ℝ)).const_sub (M * (α + ι * ζ))
    have h2 : HasDerivAt (fun ζ' => f (M * (α + ι * ζ) - N * ζ'))
        (deriv f (M * (α + ι * ζ) - N * ζ) * -N) ζ := HasDerivAt.comp ζ (hfd _) h1
    rw [h2.deriv, mul_comm]
  have hline (ζ : ℝ) : HasDerivAt (fun ζ => f (M * (α + ι * ζ) - N * ζ))
      ((M * ι - N) * deriv f (M * (α + ι * ζ) - N * ζ)) ζ := by
    have h1 : HasDerivAt (fun ζ : ℝ => M * (α + ι * ζ) - N * ζ) (M * ι - N) ζ := by
      have h2 := ((((hasDerivAt_id ζ).const_mul ι).const_add α).const_mul (M : ℝ)).fun_sub
        ((hasDerivAt_id ζ).const_mul (N : ℝ))
      simpa using h2
    exact (HasDerivAt.comp ζ (hfd _) h1).congr_deriv (mul_comm _ _)
  -- The field strength is not constant on the line.
  have hk : (M : ℝ) * ι - N ≠ 0 := by
    intro h0
    have hconst (ζ : ℝ) : f (M * (α + ι * ζ) - N * ζ) = f (M * α) := by
      congr 1
      linear_combination ζ * h0
    have h1 := hwell.inside ((a + b) / 2) ⟨by linarith [hwell.lt], by linarith [hwell.lt]⟩
    have h2 := hwell.outside a ⟨hwell.left_le, hwell.lt.le.trans hwell.le_right⟩
      fun h => lt_irrefl a h.1
    simp only [hconst] at h1 h2
    linarith
  obtain ⟨-, h2⟩ := integral_total_derivative hm hμ hline (by fun_prop) (fun ζ => hpos _) hwell
  rw [bounceDisplacement]
  simp only [hθ, hζ, displacement_integrand_quasisymmetric hH hk (hpos _).ne']
  rw [integral_const_mul, h2, mul_zero, mul_zero]

/-- The field strength `B₀ (1 - ε cos θ - η cos (n ζ))` of a torus with the inverse aspect ratio `ε`
and a ripple with the amplitude `η` from `n` coils. -/
noncomputable def rippleField (B₀ ε η : ℝ) (n : ℕ) (θ ζ : ℝ) : ℝ :=
  B₀ * (1 - ε * Real.cos θ - η * Real.cos (n * ζ))

/-- A particle in a local ripple well above the midplane, where `0 < θ < π`, has a displacement in
one direction in each bounce. The drifts of successive bounces add up. -/
lemma ripple_displacement_neg {B₀ ε η : ℝ} {n : ℕ} (hB₀ : 0 < B₀) (hε : 0 < ε)
    (hη : 0 ≤ η) (hsum : ε + η < 1) (hm : 0 < m) (hμ : 0 < μ) (hq : 0 < q) (hG : 0 < G)
    {α c a b d : ℝ}
    (hwell : IsLineWell E μ (fun ζ => rippleField B₀ ε η n (α + ι * ζ) ζ) c a b d)
    (hangle : ∀ ζ ∈ Ioo a b, α + ι * ζ ∈ Ioo 0 Real.pi) :
    bounceDisplacement q m E μ G 0 ι (fun ζ => rippleField B₀ ε η n (α + ι * ζ) ζ)
      (fun ζ => deriv (fun θ => rippleField B₀ ε η n θ ζ) (α + ι * ζ))
      (fun ζ => deriv (rippleField B₀ ε η n (α + ι * ζ)) ζ) c d < 0 := by
  have hθ (θ ζ : ℝ) : deriv (fun θ => rippleField B₀ ε η n θ ζ) θ = B₀ * ε * Real.sin θ := by
    have h1 := ((((Real.hasDerivAt_cos θ).const_mul ε).const_sub 1).sub_const
      (η * Real.cos (n * ζ))).const_mul B₀
    rw [show (fun θ => rippleField B₀ ε η n θ ζ) = fun θ =>
      B₀ * (1 - ε * Real.cos θ - η * Real.cos (n * ζ)) from rfl, h1.deriv]
    ring
  simp only [hθ]
  refine bounceDisplacement_neg hm hμ hq hG ?_ (by fun_prop) (fun ζ => ?_) hwell fun ζ hζ => ?_
  · unfold rippleField
    fun_prop
  · have h1 : ε * Real.cos (α + ι * ζ) ≤ ε := mul_le_of_le_one_right hε.le (Real.cos_le_one _)
    have h2 : η * Real.cos (n * ζ) ≤ η := mul_le_of_le_one_right hη (Real.cos_le_one _)
    exact mul_pos hB₀ (by linarith)
  · exact mul_pos (mul_pos hB₀ hε) (Real.sin_pos_of_mem_Ioo (hangle ζ hζ))

/-- Between two coils there is a ripple well. On a field line with `ι = 0` the particles with
`E = μ B₀ (1 - ε cos α)` move between `ζ = -π / (2 n)` and `ζ = π / (2 n)`. -/
lemma isLineWell_ripple {B₀ ε η α : ℝ} {n : ℕ} (hB₀ : 0 < B₀) (hη : 0 < η) (hn : 0 < n)
    (hμ : 0 < μ) :
    IsLineWell (μ * (B₀ * (1 - ε * Real.cos α))) μ
      (fun ζ => rippleField B₀ ε η n (α + 0 * ζ) ζ) (-(Real.pi / (2 * n))) (-(Real.pi / (2 * n)))
        (Real.pi / (2 * n)) (Real.pi / (2 * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hπ := Real.pi_pos
  have hb : 0 < Real.pi / (2 * n) := by positivity
  have hnb : n * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp
  have hend {ζ : ℝ} (h1 : ζ ∈ Icc (-(Real.pi / (2 * n))) (Real.pi / (2 * n)))
      (h2 : ζ ∉ Ioo (-(Real.pi / (2 * n))) (Real.pi / (2 * n))) :
      ζ = -(Real.pi / (2 * n)) ∨ ζ = Real.pi / (2 * n) := by
    by_contra h
    rw [not_or] at h
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩
  have hcos {ζ : ℝ} (h : ζ = -(Real.pi / (2 * n)) ∨ ζ = Real.pi / (2 * n)) :
      Real.cos (n * ζ) = 0 ∧ Real.sin (n * ζ) ≠ 0 := by
    rcases h with rfl | rfl
    · rw [mul_neg, hnb, Real.cos_neg, Real.sin_neg]
      simp
    · rw [hnb]
      simp
  have hin {ζ : ℝ} (h : ζ ∈ Ioo (-(Real.pi / (2 * n))) (Real.pi / (2 * n))) :
      0 < Real.cos (n * ζ) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [← hnb, ← mul_neg]
      exact mul_lt_mul_of_pos_left h.1 hn'
    · rw [← hnb]
      exact mul_lt_mul_of_pos_left h.2 hn'
  refine ⟨by linarith, le_rfl, le_rfl, fun ζ hζ => ?_, fun ζ hζ hζ' => ?_, fun ζ hζ h => ?_⟩
  · simp only [rippleField, zero_mul, add_zero]
    have h1 := mul_pos hη (hin hζ)
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hB₀) hμ
  · simp only [rippleField, zero_mul, add_zero, (hcos (hend hζ hζ')).1, mul_zero, sub_zero, le_refl]
  · have hζ' : ζ ∉ Ioo (-(Real.pi / (2 * n))) (Real.pi / (2 * n)) := by
      intro h1
      simp only [rippleField, zero_mul, add_zero] at h
      have h2 := mul_pos hη (hin h1)
      have h3 := mul_left_cancel₀ hB₀.ne' (mul_left_cancel₀ hμ.ne' h)
      linarith
    refine ⟨B₀ * (η * (Real.sin (n * ζ) * n)), ?_, ?_⟩
    · have h1 := (hcos (hend hζ hζ')).2
      positivity
    · have h1 : HasDerivAt (fun ζ : ℝ => (n : ℝ) * ζ) n ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (n : ℝ)
      have h2 := ((h1.cos.const_mul η).const_sub (1 - ε * Real.cos α)).const_mul B₀
      simp only [rippleField, zero_mul, add_zero]
      refine h2.congr_deriv ?_
      ring

/-- A trapped particle in an axisymmetric field, with the field strength a function of `θ`, has no
displacement in a bounce. The drifts above and below the midplane cancel. -/
lemma banana_displacement_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ θ, 0 < f θ)
    (hm : 0 < m) (hμ : 0 < μ) (hH : G + ι * I ≠ 0) {α c a b d : ℝ}
    (hwell : IsLineWell E μ (fun ζ => f (α + ι * ζ)) c a b d) :
    bounceDisplacement q m E μ G I ι (fun ζ => f (α + ι * ζ)) (fun ζ => deriv f (α + ι * ζ))
      (fun _ => 0) c d = 0 := by
  have h := bounceDisplacement_eq_zero (M := 1) (N := 0) (q := q) hf hpos hm hμ hH
    (α := α) (ι := ι) (by simpa using hwell)
  simpa using h

end Plasma
