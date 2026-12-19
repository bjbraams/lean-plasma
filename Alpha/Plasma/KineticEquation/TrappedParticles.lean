/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.AbelTransform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# Stationary distributions in a potential well

The trapped particles that belong to a given stationary potential.

## i. Overview

In a stationary potential that depends on one coordinate the distribution function of particles is a
function of the energy, and of the direction of motion for particles that are not reflected. The
units are such that the particles have mass one, and the potential energy is `-φ` with `φ ≥ 0`. The
potential energy is zero at the separatrix. Particles of positive energy `E = v² / 2 - φ` pass over
the well. Particles of negative energy are trapped and move in both directions with the same
distribution function.

The density at a point depends only on `φ` there. The contribution of the trapped particles is an
Abel transform. Therefore a given density determines the distribution function of the trapped
particles, if the distribution functions of the passing particles are given. This requires that the
density is a function of the potential.

## ii. Key results

- `Plasma.wellDistribution` : The distribution function in a potential well.
- `Plasma.wellDistribution_eq_on_trajectory` : It is constant on the trajectories of particles.
- `Plasma.integral_wellDistribution` : The density as a function of the potential.
- `Plasma.abelTransform_eq_iff_density` : The equation for the trapped particles.
- `Plasma.trappedDistribution_eq` : The inversion formula for the trapped particles.
- `Plasma.trappedDistribution_unique` : The uniqueness of the trapped particle distribution.

## iii. Table of contents

- A. The distribution function
- B. The density
- C. The equation for the trapped particles

## iv. References

* R. C. Davidson, Methods in Nonlinear Plasma Theory, on stationary electrostatic waves.
  [ref: davidson_1972]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set

/-!

## A. The distribution function

-/

/-- The distribution function at velocity `v` where the potential energy is `-φ`. Passing particles
have the distribution functions `Fp` and `Fm` of the energy `v² / 2 - φ` for motion to the right and
to the left. Trapped particles have the distribution function `G` of minus the energy. -/
noncomputable def wellDistribution (Fp Fm G : ℝ → ℝ) (φ v : ℝ) : ℝ :=
  if 0 < v ^ 2 / 2 - φ then
    if 0 < v then Fp (v ^ 2 / 2 - φ) else Fm (v ^ 2 / 2 - φ)
  else G (φ - v ^ 2 / 2)

variable {Fp Fm G : ℝ → ℝ}

/-- The distribution function is constant on the trajectory of a particle with position `x` and
velocity `v` in the potential energy `-Φ`. -/
lemma wellDistribution_eq_on_trajectory {Φ Φ' x v : ℝ → ℝ} (hΦ : ∀ y, HasDerivAt Φ (Φ' y) y)
    (h0 : ∀ y, 0 ≤ Φ y) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (Φ' (x t)) t)
    (t t' : ℝ) : wellDistribution Fp Fm G (Φ (x t)) (v t) =
      wellDistribution Fp Fm G (Φ (x t')) (v t') := by
  have hE (t : ℝ) : HasDerivAt (fun t => v t ^ 2 / 2 - Φ (x t)) 0 t := by
    refine ((((hv t).fun_pow 2).div_const 2).fun_sub ((hΦ (x t)).comp t (hx t))).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t t'
  have hneg : Φ (x t) - v t ^ 2 / 2 = Φ (x t') - v t' ^ 2 / 2 := by linarith
  simp only [wellDistribution, hconst, hneg]
  by_cases hpos : 0 < v t' ^ 2 / 2 - Φ (x t')
  · have hne (r : ℝ) : v r ≠ 0 := fun hr => by
      have h := is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
        (fun t => (hE t).deriv) r t'
      rw [← h, hr] at hpos
      linarith [h0 (x r)]
    have hcont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
    have hsign (a b : ℝ) (ha : 0 < v a) : 0 < v b := by
      by_contra! hb
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨b, hb⟩ ⟨a, ha.le⟩
      exact hne c hc
    have hiff : 0 < v t ↔ 0 < v t' := ⟨hsign t t', hsign t' t⟩
    simp only [hiff]
  · simp only [hpos, ite_false]

/-!

## B. The density

-/

/-- The integral over positive velocities in terms of the kinetic energy `w`. -/
private lemma integral_Ioi_velocity (h : ℝ → ℝ) :
    (IntegrableOn (fun w => h √(2 * w) / √w) (Ioi 0) → IntegrableOn h (Ioi 0)) ∧
      ∫ v in Ioi 0, h v = (√2)⁻¹ * ∫ w in Ioi 0, h √(2 * w) / √w := by
  have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w => √(2 * w)) ((√2)⁻¹ / √w) (Ioi 0) w := by
    intro w hw
    have hw' : (0 : ℝ) < w := hw
    refine ((((hasDerivAt_id w).const_mul 2).sqrt
      (mul_pos two_pos hw').ne').congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    rw [Real.sqrt_mul zero_le_two]
    have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
    field_simp
  have hinj : InjOn (fun w => √(2 * w)) (Ioi 0) := fun a ha b hb hab => by
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    have := (Real.sqrt_inj (by positivity) (by positivity)).mp hab
    linarith
  have himage : (fun w => √(2 * w)) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext v
    refine ⟨fun ⟨w, hw, hv⟩ => hv ▸ Real.sqrt_pos.mpr (mul_pos two_pos hw), fun hv => ?_⟩
    have hv' : (0 : ℝ) < v := hv
    refine ⟨v ^ 2 / 2, mem_Ioi.mpr (by positivity), ?_⟩
    change √(2 * (v ^ 2 / 2)) = v
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hv'.le]
  have hfun : EqOn (fun w => |(√2)⁻¹ / √w| • h √(2 * w))
      (fun w => (√2)⁻¹ * (h √(2 * w) / √w)) (Ioi 0) := fun w _ => by
    simp only [smul_eq_mul]
    rw [abs_of_nonneg (by positivity)]
    ring
  constructor
  · intro hi
    rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact (integrableOn_congr_fun hfun measurableSet_Ioi).mpr (hi.const_mul _)
  · conv_lhs => rw [← himage]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,
      setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]

/-- The density of the particles that move in one direction. -/
private lemma integral_Ioi_well {F : ℝ → ℝ} (hG : Continuous G) {φ : ℝ} (hφ : 0 ≤ φ)
    (hF : IntegrableOn (fun E => F E / √(E + φ)) (Ioi 0)) :
    IntegrableOn (fun v => if 0 < v ^ 2 / 2 - φ then F (v ^ 2 / 2 - φ) else G (φ - v ^ 2 / 2))
        (Ioi 0) ∧
      ∫ v in Ioi 0, (if 0 < v ^ 2 / 2 - φ then F (v ^ 2 / 2 - φ) else G (φ - v ^ 2 / 2)) =
        (√2)⁻¹ * ((∫ E in Ioi 0, F E / √(E + φ)) + abelTransform G φ) := by
  set h : ℝ → ℝ := fun v => if 0 < v ^ 2 / 2 - φ then F (v ^ 2 / 2 - φ) else G (φ - v ^ 2 / 2)
  have hsq {w : ℝ} (hw : 0 < w) : √(2 * w) ^ 2 / 2 = w := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlow : EqOn (fun w => h √(2 * w) / √w) (fun w => G (φ - w) / √w) (Ioc 0 φ) := fun w hw => by
    simp only [h, hsq hw.1, not_lt.mpr (sub_nonpos.mpr hw.2), ite_false]
  have hhigh : EqOn (fun w => h √(2 * w) / √w) (fun w => F (w - φ) / √w) (Ioi φ) := fun w hw => by
    have hw' : φ < w := hw
    simp only [h, hsq (hφ.trans_lt hw'), sub_pos.mpr hw', ite_true]
  have hGi := intervalIntegrable_div_sqrt_sub hG hφ
  have hG1 : IntegrableOn (fun w => G (φ - w) / √w) (Ioc 0 φ) := by
    have h1 := hGi.comp_sub_left φ
    simp only [sub_sub_cancel, sub_zero, sub_self] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hφ).mp h1.symm
  have hG2 : ∫ w in Ioc 0 φ, G (φ - w) / √w = abelTransform G φ := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := φ)
      (fun t => G t / √(φ - t)) φ
    simp only [sub_sub_cancel, sub_zero, sub_self] at h1
    rw [← intervalIntegral.integral_of_le hφ, h1, abelTransform_def]
  have hpre : (fun E => E + φ) ⁻¹' Ioi φ = Ioi 0 := by
    ext E
    simp
  have hmp := measurePreserving_add_right volume φ
  have hemb := measurableEmbedding_addRight φ
  have hF1 : IntegrableOn (fun w => F (w - φ) / √w) (Ioi φ) := by
    rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    simpa [Function.comp_def] using hF
  have hF2 : ∫ w in Ioi φ, F (w - φ) / √w = ∫ E in Ioi 0, F E / √(E + φ) := by
    rw [← hmp.setIntegral_preimage_emb hemb, hpre]
    simp
  have hunion : Ioi (0 : ℝ) = Ioc 0 φ ∪ Ioi φ := (Ioc_union_Ioi_eq_Ioi hφ).symm
  have hi1 := (integrableOn_congr_fun hlow measurableSet_Ioc).mpr hG1
  have hi2 := (integrableOn_congr_fun hhigh measurableSet_Ioi).mpr hF1
  obtain ⟨hint, hval⟩ := integral_Ioi_velocity h
  refine ⟨hint (hunion ▸ hi1.union hi2), ?_⟩
  have hsplit : ∫ w in Ioi 0, h √(2 * w) / √w =
      (∫ w in Ioc 0 φ, h √(2 * w) / √w) + ∫ w in Ioi φ, h √(2 * w) / √w := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
  rw [hval, hsplit, setIntegral_congr_fun measurableSet_Ioc hlow,
    setIntegral_congr_fun measurableSet_Ioi hhigh, hG2, hF2, add_comm (abelTransform G φ)]

/-- The density where the potential energy is `-φ`. The passing particles contribute an integral
over the positive energies, and the trapped particles contribute an Abel transform. -/
lemma integral_wellDistribution (hG : Continuous G) {φ : ℝ} (hφ : 0 ≤ φ)
    (hp : IntegrableOn (fun E => Fp E / √(E + φ)) (Ioi 0))
    (hm : IntegrableOn (fun E => Fm E / √(E + φ)) (Ioi 0)) :
    Integrable (wellDistribution Fp Fm G φ) ∧ ∫ v, wellDistribution Fp Fm G φ v =
      (√2)⁻¹ * (∫ E in Ioi 0, (Fp E + Fm E) / √(E + φ)) + √2 * abelTransform G φ := by
  obtain ⟨hpi, hpv⟩ := integral_Ioi_well hG hφ hp
  obtain ⟨hmi, hmv⟩ := integral_Ioi_well hG hφ hm
  have hright : EqOn (wellDistribution Fp Fm G φ) (fun v => if 0 < v ^ 2 / 2 - φ then
      Fp (v ^ 2 / 2 - φ) else G (φ - v ^ 2 / 2)) (Ioi 0) := fun v hv => by
    have hv' : 0 < v := hv
    simp only [wellDistribution, hv', ite_true]
  have hleft : EqOn (fun v => wellDistribution Fp Fm G φ (-v)) (fun v => if 0 < v ^ 2 / 2 - φ then
      Fm (v ^ 2 / 2 - φ) else G (φ - v ^ 2 / 2)) (Ioi 0) := fun v hv => by
    have hv' : ¬ 0 < -v := by
      have : 0 < v := hv
      linarith
    simp only [wellDistribution, neg_sq, hv', ite_false]
  have hi1 := (integrableOn_congr_fun hright measurableSet_Ioi).mpr hpi
  have hi2 := (integrableOn_congr_fun hleft measurableSet_Ioi).mpr hmi
  have hi3 : IntegrableOn (wellDistribution Fp Fm G φ) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := wellDistribution Fp Fm G φ) (s := Iio 0)
    refine h.mp ?_
    have hset : (Neg.neg ⁻¹' Iio 0 : Set ℝ) = Ioi 0 := by
      ext v
      simp
    rw [hset]
    exact hi2
  have hi : Integrable (wellDistribution Fp Fm G φ) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hi3.union hi1
  refine ⟨hi, ?_⟩
  have hl : ∫ v in Iic 0, wellDistribution Fp Fm G φ v =
      ∫ v in Ioi 0, wellDistribution Fp Fm G φ (-v) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  have hsum : ∫ E in Ioi 0, (Fp E + Fm E) / √(E + φ) =
      (∫ E in Ioi 0, Fp E / √(E + φ)) + ∫ E in Ioi 0, Fm E / √(E + φ) := by
    simp only [add_div]
    exact integral_add hp hm
  have h2 : √2 = 2 * (√2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), Real.mul_self_sqrt zero_le_two]
  rw [← intervalIntegral.integral_Iic_add_Ioi hi3 hi1, hl,
    setIntegral_congr_fun measurableSet_Ioi hright, setIntegral_congr_fun measurableSet_Ioi hleft,
    hpv, hmv, hsum]
  linear_combination (-abelTransform G φ) * h2

/-!

## C. The equation for the trapped particles

-/

/-- The density of the trapped particles that is required for the density `N φ`, divided by
`√2`. -/
noncomputable def trappedRemainder (Fp Fm N : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (√2)⁻¹ * (N φ - (√2)⁻¹ * ∫ E in Ioi 0, (Fp E + Fm E) / √(E + φ))

/-- If the density at every point is given, it is a function of the potential. -/
lemma density_eq_of_potential_eq {Φ ρ : ℝ → ℝ}
    (h : ∀ x, ∫ v, wellDistribution Fp Fm G (Φ x) v = ρ x) {x y : ℝ} (hxy : Φ x = Φ y) :
    ρ x = ρ y := by
  rw [← h, ← h, hxy]

/-- The density has the value `N φ` if and only if the Abel transform of the distribution function
of the trapped particles is the remainder after subtraction of the passing particles. -/
lemma abelTransform_eq_iff_density (hG : Continuous G) {N : ℝ → ℝ} {φ : ℝ} (hφ : 0 ≤ φ)
    (hp : IntegrableOn (fun E => Fp E / √(E + φ)) (Ioi 0))
    (hm : IntegrableOn (fun E => Fm E / √(E + φ)) (Ioi 0)) :
    ∫ v, wellDistribution Fp Fm G φ v = N φ ↔ abelTransform G φ = trappedRemainder Fp Fm N φ := by
  have h2 : √2 ≠ 0 := by positivity
  rw [(integral_wellDistribution hG hφ hp hm).2, trappedRemainder, eq_inv_mul_iff_mul_eq₀ h2,
    eq_sub_iff_add_eq, add_comm]

/-- The inversion formula. The distribution function of the trapped particles is the derivative of
the Abel transform of the remainder, divided by `π`. -/
lemma trappedDistribution_eq (hG : Continuous G) {N : ℝ → ℝ} {ψ : ℝ}
    (hp : ∀ φ, 0 ≤ φ → IntegrableOn (fun E => Fp E / √(E + φ)) (Ioi 0))
    (hm : ∀ φ, 0 ≤ φ → IntegrableOn (fun E => Fm E / √(E + φ)) (Ioi 0))
    (h : ∀ φ ∈ Icc 0 ψ, ∫ v, wellDistribution Fp Fm G φ v = N φ) {y : ℝ} (hy : y ∈ Ioo 0 ψ) :
    HasDerivAt (abelTransform (trappedRemainder Fp Fm N)) (Real.pi * G y) y := by
  refine (hasDerivAt_abelTransform_abelTransform hG hy.1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact abelTransform_congr hz.1.le fun t ht =>
    ((abelTransform_eq_iff_density hG ht.1.le (hp t ht.1.le) (hm t ht.1.le)).mp
      (h t ⟨ht.1.le, ht.2.trans hz.2.le⟩)).symm

/-- The density and the distribution functions of the passing particles determine the distribution
function of the trapped particles. -/
lemma trappedDistribution_unique {G₁ G₂ : ℝ → ℝ} (h₁ : Continuous G₁) (h₂ : Continuous G₂) {ψ : ℝ}
    (hp : ∀ φ, 0 ≤ φ → IntegrableOn (fun E => Fp E / √(E + φ)) (Ioi 0))
    (hm : ∀ φ, 0 ≤ φ → IntegrableOn (fun E => Fm E / √(E + φ)) (Ioi 0))
    (h : ∀ φ ∈ Icc 0 ψ, ∫ v, wellDistribution Fp Fm G₁ φ v = ∫ v, wellDistribution Fp Fm G₂ φ v)
    {y : ℝ} (hy : y ∈ Ioo 0 ψ) : G₁ y = G₂ y := by
  refine eq_of_abelTransform_eq h₁ h₂ (fun φ hφ => ?_) hy
  have h' := h φ ⟨hφ.1.le, hφ.2.le⟩
  rw [(integral_wellDistribution h₁ hφ.1.le (hp φ hφ.1.le) (hm φ hφ.1.le)).2,
    (integral_wellDistribution h₂ hφ.1.le (hp φ hφ.1.le) (hm φ hφ.1.le)).2] at h'
  exact mul_left_cancel₀ (by positivity : √2 ≠ 0) (add_left_cancel h')

end Plasma
