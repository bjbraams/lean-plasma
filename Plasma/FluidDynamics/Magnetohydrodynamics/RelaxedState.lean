/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.FluidDynamics.Magnetohydrodynamics.MagneticHelicity
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
/-!

# Relaxed states

Fields of least energy at fixed helicity are force-free.

## i. Overview

A magnetic field `B = ∇ ⨯ A` in a box has the energy `∫ B² / (2 μ₀)` and the helicity `∫ A ⬝ B`.
For a variation `v` of the vector potential that is zero outside of the interior of the box the
first variations are

`δW = (1 / μ₀) ∫ v ⬝ (∇ ⨯ B)` and `δH = 2 ∫ v ⬝ B`.

The field is a critical point of the energy at fixed helicity if `δW = 0` for every variation with
`δH = 0`. This is the case if and only if `∇ ⨯ B = λ B` with the same constant `λ` everywhere in the
box. Such a field has a current density parallel to the field.

A field that has the lowest energy among the fields with the same helicity is a critical point. The
existence of such a field is not shown here. That a plasma relaxes to it, with the helicity as the
only constraint, is Taylor's hypothesis.

## ii. Key results

- `FluidDynamics.magneticEnergy_add`, `FluidDynamics.magneticHelicity_add` : The expansions of the
  energy and the helicity.
- `FluidDynamics.IsRelaxationCritical` : The critical points of the energy at fixed helicity.
- `FluidDynamics.isRelaxationCritical_iff` : The critical points satisfy `∇ ⨯ B = λ B`.
- `FluidDynamics.isRelaxationCritical_of_minimal` : Fields with the lowest energy are critical
  points.

## iii. Table of contents

- A. Variations of the vector potential
- B. The first variations of the energy and the helicity
- C. Critical points
- D. Fields with the lowest energy

## iv. References

* L. Woltjer, A theorem on force-free magnetic fields. [ref: woltjer_1958]
* J. B. Taylor, Relaxation of toroidal plasma and generation of reverse magnetic fields.
  [ref: taylor_1974]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open Time Space Electromagnetism MeasureTheory Matrix InnerProductSpace

/-!

## A. Variations of the vector potential

-/

/-- A position is in the interior of the box with the corners `a` and `b`. -/
def IsInsideBox (a b : Fin 3 → ℝ) (x : Space) : Prop := ∀ i, a i < x i ∧ x i < b i

/-- A variation of the vector potential is a twice continuously differentiable vector field that is
zero outside of the interior of the box. -/
structure IsBoxVariation (a b : Fin 3 → ℝ) (v : Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The variation is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 v
  /-- The variation is zero outside the interior of the box. -/
  eq_zero : ∀ x, ¬IsInsideBox a b x → v x = 0

variable {a b : Fin 3 → ℝ} {A v w : Space → EuclideanSpace ℝ (Fin 3)}

/-- The sum of two variations with coefficients. -/
lemma IsBoxVariation.add_smul (hv : IsBoxVariation a b v) (hw : IsBoxVariation a b w) (s t : ℝ) :
    IsBoxVariation a b fun x => s • v x + t • w x where
  contDiff := (hv.contDiff.const_smul s).add (hw.contDiff.const_smul t)
  eq_zero x hx := by rw [hv.eq_zero x hx, hw.eq_zero x hx, smul_zero, smul_zero, add_zero]

/-- A curl can be moved from a variation to the other factor. -/
lemma IsBoxVariation.integral_inner_curl (hv : IsBoxVariation a b v) (hA : ContDiff ℝ 1 A)
    (hab : a ≤ b) : ∫ y in Set.Icc a b, ⟪(∇ ⨯ v) (pointOfCoord y), A (pointOfCoord y)⟫_ℝ =
      ∫ y in Set.Icc a b, ⟪v (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ := by
  have hzero (y : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) (hc : c = a i ∨ c = b i) :
      (v (pointOfCoord (Function.update y i c)) ⨯ₑ₃ A (pointOfCoord (Function.update y i c))) i =
        0 := by
    rw [hv.eq_zero _ fun h => ?_]
    · simp
    · have h1 := h i
      rw [pointOfCoord_apply, Function.update_self] at h1
      rcases hc with rfl | rfl
      · exact lt_irrefl _ h1.1
      · exact lt_irrefl _ h1.2
  have h1 := integral_box_div_eq_zero (v := fun x => v x ⨯ₑ₃ A x) (contDiff_euclidean.mp
    (contDiff_fun_cross (hv.contDiff.of_le one_le_two) hA)) hab fun i y _ =>
      (hzero y i _ (.inl rfl)).trans (hzero y i _ (.inr rfl)).symm
  simp only [div_cross _ _ (hv.contDiff.differentiable two_ne_zero)
    (hA.differentiable one_ne_zero)] at h1
  have c1 := (contDiff_space_curl (n := 1) hv.contDiff).continuous
  have c2 : Continuous (∇ ⨯ A) := (contDiff_space_curl (n := 0) hA).continuous
  have h2 := integral_sub (integrableOn_box (hA.continuous.inner c1) a b)
    (integrableOn_box (hv.contDiff.continuous.inner c2) a b)
  rw [← sub_eq_zero, ← h1, h2]
  simp only [real_inner_comm]

/-!

## B. The first variations of the energy and the helicity

-/

/-- The energy `∫ B² / (2 μ₀)` of the magnetic field with the vector potential `A`. -/
noncomputable def magneticEnergy (𝓕 : FreeSpace) (A : Space → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) : ℝ :=
  (2 * 𝓕.μ₀)⁻¹ * ∫ y in Set.Icc a b, ⟪(∇ ⨯ A) (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ

/-- The first variation `(1 / μ₀) ∫ v ⬝ (∇ ⨯ B)` of the energy. -/
noncomputable def energyVariation (𝓕 : FreeSpace) (A v : Space → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) : ℝ :=
  𝓕.μ₀⁻¹ * ∫ y in Set.Icc a b, ⟪v (pointOfCoord y), (∇ ⨯ (∇ ⨯ A)) (pointOfCoord y)⟫_ℝ

/-- The first variation `2 ∫ v ⬝ B` of the helicity. -/
noncomputable def helicityVariation (A v : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) :
    ℝ := 2 * ∫ y in Set.Icc a b, ⟪v (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ

/-- The curl of `A + s v` is the curl of `A` plus `s` times the curl of `v`. -/
private lemma curl_add_smul (hA : Differentiable ℝ A) (hv : Differentiable ℝ v) (s : ℝ) :
    (∇ ⨯ fun x => A x + s • v x) = fun x => (∇ ⨯ A) x + s • (∇ ⨯ v) x := by
  have h1 := curl_add A (s • v) hA (hv.const_smul s)
  rw [curl_smul _ _ hv] at h1
  exact h1

/-- An integral of a quadratic expression. -/
private lemma integral_quadratic {f g h : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (a b : Fin 3 → ℝ) (s t : ℝ) :
    ∫ y in Set.Icc a b, (f (pointOfCoord y) + s * g (pointOfCoord y) + t * h (pointOfCoord y)) =
      (∫ y in Set.Icc a b, f (pointOfCoord y)) + s * (∫ y in Set.Icc a b, g (pointOfCoord y)) +
        t * ∫ y in Set.Icc a b, h (pointOfCoord y) := by
  have i1 := integrableOn_box hf a b
  have i2 := (integrableOn_box hg a b).const_mul s
  have i3 := (integrableOn_box hh a b).const_mul t
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_add (i1.add i2) i3

/-- The energy of a field with a variation. -/
lemma magneticEnergy_add (𝓕 : FreeSpace) (hA : ContDiff ℝ 2 A) (hv : IsBoxVariation a b v)
    (hab : a ≤ b) (s : ℝ) :
    magneticEnergy 𝓕 (fun x => A x + s • v x) a b =
      magneticEnergy 𝓕 A a b + s * energyVariation 𝓕 A v a b + s ^ 2 * magneticEnergy 𝓕 v a b := by
  have hB := contDiff_space_curl (n := 1) hA
  have c1 := hB.continuous
  have c2 := (contDiff_space_curl (n := 1) hv.contDiff).continuous
  have h1 := integral_quadratic (c1.inner c1) (c2.inner c1) (c2.inner c2) a b (2 * s) (s ^ 2)
  rw [hv.integral_inner_curl hB hab] at h1
  rw [magneticEnergy]
  refine (congrArg ((2 * 𝓕.μ₀)⁻¹ * ·) (Eq.trans ?_ h1)).trans ?_
  · congr 1
    funext y
    rw [curl_add_smul (hA.differentiable two_ne_zero)
      (hv.contDiff.differentiable two_ne_zero) s]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm ((∇ ⨯ v) (pointOfCoord y))]
    ring
  · have hμ := 𝓕.μ₀_ne_zero
    simp only [magneticEnergy, energyVariation]
    field_simp

/-- The helicity of a field with a variation. -/
lemma magneticHelicity_add (hA : ContDiff ℝ 2 A) (hv : IsBoxVariation a b v) (hab : a ≤ b)
    (s : ℝ) :
    magneticHelicity (fun x => A x + s • v x) a b =
      magneticHelicity A a b + s * helicityVariation A v a b + s ^ 2 * magneticHelicity v a b := by
  have c1 := (contDiff_space_curl (n := 1) hA).continuous
  have c2 := (contDiff_space_curl (n := 1) hv.contDiff).continuous
  have cA := hA.continuous
  have cv := hv.contDiff.continuous
  have h1 := integral_quadratic (cA.inner c1) ((cv.inner c1).add (c2.inner cA)) (cv.inner c2)
    a b s (s ^ 2)
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrableOn_box (cv.inner c1) a b) (integrableOn_box (c2.inner cA) a b),
    hv.integral_inner_curl (hA.of_le one_le_two) hab, ← two_mul] at h1
  refine Eq.trans ?_ h1
  rw [magneticHelicity]
  congr 1
  funext y
  rw [curl_add_smul (hA.differentiable two_ne_zero)
    (hv.contDiff.differentiable two_ne_zero) s]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (A (pointOfCoord y)) ((∇ ⨯ v) (pointOfCoord y))]
  ring

/-!

## C. Critical points

-/

/-- The field is a critical point of the energy at fixed helicity. The first variation of the energy
is zero for every variation that does not change the helicity to first order. -/
def IsRelaxationCritical (𝓕 : FreeSpace) (A : Space → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) : Prop :=
  ∀ v, IsBoxVariation a b v → helicityVariation A v a b = 0 → energyVariation 𝓕 A v a b = 0

/-- The integral of the product with a combination of two variations. -/
private lemma integral_inner_add_smul {F : Space → EuclideanSpace ℝ (Fin 3)} (hF : Continuous F)
    (hv : Continuous v) (hw : Continuous w) (a b : Fin 3 → ℝ) (s t : ℝ) :
    ∫ y in Set.Icc a b, ⟪s • v (pointOfCoord y) + t • w (pointOfCoord y), F (pointOfCoord y)⟫_ℝ =
      s * (∫ y in Set.Icc a b, ⟪v (pointOfCoord y), F (pointOfCoord y)⟫_ℝ) +
        t * ∫ y in Set.Icc a b, ⟪w (pointOfCoord y), F (pointOfCoord y)⟫_ℝ := by
  have h1 := (integrableOn_box (hv.inner hF) a b).const_mul s
  have h2 := (integrableOn_box (hw.inner hF) a b).const_mul t
  simp only [inner_add_left, real_inner_smul_left]
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_add h1 h2

/-- A continuous vector field is zero in the interior of the box if its product with every variation
has the integral zero. -/
lemma eq_zero_of_integral_inner_eq_zero {F : Space → EuclideanSpace ℝ (Fin 3)} (hF : Continuous F)
    (h : ∀ v, IsBoxVariation a b v →
      ∫ y in Set.Icc a b, ⟪v (pointOfCoord y), F (pointOfCoord y)⟫_ℝ = 0) (x : Space)
    (hx : IsInsideBox a b x) : F x = 0 := by
  ext i
  set U : Set (Fin 3 → ℝ) := Set.univ.pi fun i => Set.Ioo (a i) (b i) with hU
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have hUI : U ⊆ Set.Icc a b := fun y hy =>
    ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  have hf : Continuous fun y => F (pointOfCoord y) i :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      (hF.comp (contDiff_pointOfCoord (k := 0)).continuous))
  have h1 := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrable.locallyIntegrableOn U) fun g hg _ hgU => ?_
  · have h2 := Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => (0 : ℝ))
      ((ae_restrict_iff' hUo.measurableSet).mpr h1) hUo hf.continuousOn continuousOn_const
    have h3 : pointOfCoord (fun i => x i) = x := by
      ext j
      exact pointOfCoord_apply _ j
    have h4 := h2 (x := fun i => x i) fun i _ => hx i
    dsimp only at h4
    rwa [h3] at h4
  · have hzero (y : Fin 3 → ℝ) (hy : y ∉ U) : g y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (hgU h)
    have hv : IsBoxVariation a b fun x => g (fun i => x i) • EuclideanSpace.single i (1 : ℝ) := by
      refine ⟨?_, fun x hx => ?_⟩
      · refine ContDiff.smul (ContDiff.comp (contDiff_infty.mp hg 2) ?_) contDiff_const
        exact contDiff_pi.mpr fun i => by fun_prop
      · rw [hzero _ fun h => hx fun i => h i trivial, zero_smul]
    have h2 := h _ hv
    rw [← h2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b) fun y hy => by
      rw [hzero y fun h => hy (hUI h), zero_smul]]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    simp [real_inner_smul_left, EuclideanSpace.inner_single_left, pointOfCoord_apply]

/-- At a critical point the first variation of the energy is a constant multiple of the first
variation of the helicity. The constant is the Lagrange multiplier of the constraint. -/
private lemma IsRelaxationCritical.exists_multiplier {𝓕 : FreeSpace}
    (h : IsRelaxationCritical 𝓕 A a b) (hA : ContDiff ℝ 2 A) :
    ∃ r : ℝ, ∀ v, IsBoxVariation a b v →
      energyVariation 𝓕 A v a b = r * helicityVariation A v a b := by
  have hB := contDiff_space_curl (n := 1) hA
  have c1 : Continuous (∇ ⨯ A) := hB.continuous
  have c2 : Continuous (∇ ⨯ (∇ ⨯ A)) := (contDiff_space_curl (n := 0) hB).continuous
  by_cases h0 : ∀ v, IsBoxVariation a b v → helicityVariation A v a b = 0
  · exact ⟨0, fun v hv => by rw [h v hv (h0 v hv), zero_mul]⟩
  push Not at h0
  obtain ⟨w, hw, hw0⟩ := h0
  refine ⟨energyVariation 𝓕 A w a b / helicityVariation A w a b, fun v hv => ?_⟩
  have h1 (s : ℝ) : helicityVariation A (fun x => (1 : ℝ) • v x + s • w x) a b =
      helicityVariation A v a b + s * helicityVariation A w a b := by
    simp only [helicityVariation]
    rw [integral_inner_add_smul c1 hv.contDiff.continuous hw.contDiff.continuous]
    ring
  have h2 (s : ℝ) : energyVariation 𝓕 A (fun x => (1 : ℝ) • v x + s • w x) a b =
      energyVariation 𝓕 A v a b + s * energyVariation 𝓕 A w a b := by
    simp only [energyVariation]
    rw [integral_inner_add_smul c2 hv.contDiff.continuous hw.contDiff.continuous]
    ring
  have h3 := h _ (hv.add_smul hw 1 (-(helicityVariation A v a b / helicityVariation A w a b)))
    (by rw [h1]; field_simp; ring)
  rw [h2] at h3
  field_simp
  field_simp at h3
  linear_combination h3

/-- A magnetic field is a critical point of the energy at fixed helicity if and only if its curl is
a constant multiple of the field in the interior of the box. -/
lemma isRelaxationCritical_iff (𝓕 : FreeSpace) (hA : ContDiff ℝ 2 A) :
    IsRelaxationCritical 𝓕 A a b ↔
      ∃ l : ℝ, ∀ x, IsInsideBox a b x → (∇ ⨯ (∇ ⨯ A)) x = l • (∇ ⨯ A) x := by
  have hB := contDiff_space_curl (n := 1) hA
  have c1 : Continuous (∇ ⨯ A) := hB.continuous
  have c2 : Continuous (∇ ⨯ (∇ ⨯ A)) := (contDiff_space_curl (n := 0) hB).continuous
  have hμ := 𝓕.μ₀_ne_zero
  constructor
  · intro h
    obtain ⟨r, key⟩ := h.exists_multiplier hA
    refine ⟨2 * 𝓕.μ₀ * r, fun x hx => ?_⟩
    have h4 := eq_zero_of_integral_inner_eq_zero (a := a) (b := b)
      (F := fun x => (∇ ⨯ (∇ ⨯ A)) x - (2 * 𝓕.μ₀ * r) • (∇ ⨯ A) x)
        (c2.sub (c1.const_smul (2 * 𝓕.μ₀ * r))) (fun v hv => ?_) x hx
    · exact sub_eq_zero.mp h4
    · have cv := hv.contDiff.continuous
      have h5 := key v hv
      rw [energyVariation, helicityVariation, inv_mul_eq_iff_eq_mul₀ hμ] at h5
      simp only [inner_sub_right, real_inner_smul_right]
      refine (integral_sub (integrableOn_box (cv.inner c2) a b)
        ((integrableOn_box (cv.inner c1) a b).const_mul _)).trans ?_
      rw [integral_const_mul, h5]
      ring
  · rintro ⟨l, hl⟩ v hv h0
    rw [helicityVariation, mul_eq_zero, or_iff_right two_ne_zero] at h0
    have h1 (y : Fin 3 → ℝ) : ⟪v (pointOfCoord y), (∇ ⨯ (∇ ⨯ A)) (pointOfCoord y)⟫_ℝ =
        l * ⟪v (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ := by
      by_cases hy : IsInsideBox a b (pointOfCoord y)
      · rw [hl _ hy, real_inner_smul_right]
      · rw [hv.eq_zero _ hy, inner_zero_left, inner_zero_left, mul_zero]
    simp only [energyVariation, h1]
    rw [integral_const_mul, h0, mul_zero, mul_zero]

/-!

## D. Fields with the lowest energy

-/

/-- The first variation of the magnetic energy is linear in the vector potential. -/
private lemma energyVariation_add_smul (𝓕 : FreeSpace) (hA : ContDiff ℝ 2 A)
    (hv : ContDiff ℝ 2 v) (hw : Continuous w) (a b : Fin 3 → ℝ) (s : ℝ) :
    energyVariation 𝓕 (fun x => A x + s • v x) w a b =
      energyVariation 𝓕 A w a b + s * energyVariation 𝓕 v w a b := by
  have hB := contDiff_space_curl (n := 1) hA
  have hB' := contDiff_space_curl (n := 1) hv
  have c1 : Continuous (∇ ⨯ (∇ ⨯ A)) := (contDiff_space_curl (n := 0) hB).continuous
  have c2 : Continuous (∇ ⨯ (∇ ⨯ v)) := (contDiff_space_curl (n := 0) hB').continuous
  simp only [energyVariation]
  rw [curl_add_smul (hA.differentiable two_ne_zero) (hv.differentiable two_ne_zero),
    curl_add_smul (hB.differentiable one_ne_zero) (hB'.differentiable one_ne_zero)]
  simp only [inner_add_right, real_inner_smul_right]
  rw [integral_add (integrableOn_box (hw.inner c1) a b)
    ((integrableOn_box (hw.inner c2) a b).const_mul s), integral_const_mul]
  ring

/-- The first variation of the helicity is linear in the vector potential. -/
private lemma helicityVariation_add_smul (hA : ContDiff ℝ 2 A) (hv : ContDiff ℝ 2 v)
    (hw : Continuous w) (a b : Fin 3 → ℝ) (s : ℝ) :
    helicityVariation (fun x => A x + s • v x) w a b =
      helicityVariation A w a b + s * helicityVariation v w a b := by
  have c1 := (contDiff_space_curl (n := 1) hA).continuous
  have c2 := (contDiff_space_curl (n := 1) hv).continuous
  simp only [helicityVariation]
  rw [curl_add_smul (hA.differentiable two_ne_zero) (hv.differentiable two_ne_zero)]
  simp only [inner_add_right, real_inner_smul_right]
  rw [integral_add (integrableOn_box (hw.inner c1) a b)
    ((integrableOn_box (hw.inner c2) a b).const_mul s), integral_const_mul]
  ring

/-- The derivative of a polynomial of degree two in two variables. -/
private lemma hasStrictFDerivAt_quadratic (c₀ c₁ c₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => c₀ + q.1 * c₁ + q.1 ^ 2 * c₁₁ + q.2 * (c₂ + q.1 * c₁₂) +
      q.2 ^ 2 * c₂₂) (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0 : ℝ × ℝ) := by
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0 : ℝ × ℝ) :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) :=
    hasStrictFDerivAt_snd
  simp only [sq]
  refine HasStrictFDerivAt.congr_fderiv ((((h1.mul_const c₁).const_add c₀).fun_add
    ((h1.fun_mul h1).mul_const c₁₁)).fun_add (h2.fun_mul ((h1.mul_const c₁₂).const_add c₂))
      |>.fun_add ((h2.fun_mul h2).mul_const c₂₂)) ?_
  ext <;> simp

/-- The curl of a field that is zero in the interior of the box is zero there. -/
private lemma curl_eq_zero_of_eq_zero {F : Space → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ x, IsInsideBox a b x → F x = 0) (x : Space) (hx : IsInsideBox a b x) :
    (∇ ⨯ F) x = 0 := by
  have hev : ∀ᶠ z in nhds x, IsInsideBox a b z := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun z : Space => z i := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (hx i).1)).and
      (hc.continuousAt.eventually (gt_mem_nhds (hx i).2))
  have h1 (i j : Fin 3) : ∂[i] (fun x => F x j) x = 0 := by
    have h2 : (fun x => F x j) =ᶠ[nhds x] fun _ => (0 : ℝ) := hev.mono fun z hz => by
      simp only [hF z hz, PiLp.zero_apply]
    rw [Space.deriv_eq, h2.fderiv_eq, fderiv_fun_const]
    rfl
  apply ext_three <;> simp [curl, h1]

/-- A magnetic field with the lowest energy among the variations with the same helicity is a
critical point. -/
lemma isRelaxationCritical_of_minimal (𝓕 : FreeSpace) (hA : ContDiff ℝ 2 A) (hab : a ≤ b)
    (hmin : ∀ v, IsBoxVariation a b v →
      magneticHelicity (fun x => A x + v x) a b = magneticHelicity A a b →
        magneticEnergy 𝓕 A a b ≤ magneticEnergy 𝓕 (fun x => A x + v x) a b) :
    IsRelaxationCritical 𝓕 A a b := by
  have c1 := (contDiff_space_curl (n := 1) hA).continuous
  intro v hv hv0
  by_cases h0 : ∀ w, IsBoxVariation a b w → helicityVariation A w a b = 0
  · have hB (x : Space) (hx : IsInsideBox a b x) : (∇ ⨯ A) x = 0 :=
      eq_zero_of_integral_inner_eq_zero c1
        (fun w hw => (mul_eq_zero.mp (h0 w hw)).resolve_left two_ne_zero) x hx
    have h1 (y : Fin 3 → ℝ) : ⟪v (pointOfCoord y), (∇ ⨯ (∇ ⨯ A)) (pointOfCoord y)⟫_ℝ = 0 := by
      by_cases hy : IsInsideBox a b (pointOfCoord y)
      · rw [curl_eq_zero_of_eq_zero hB _ hy, inner_zero_right]
      · rw [hv.eq_zero _ hy, inner_zero_left]
    simp only [energyVariation, h1, integral_zero, mul_zero]
  push Not at h0
  obtain ⟨w, hw, hw0⟩ := h0
  have hAs (s : ℝ) : ContDiff ℝ 2 fun x => A x + s • v x := hA.add (hv.contDiff.const_smul s)
  have hE (q : ℝ × ℝ) : magneticEnergy 𝓕 (fun x => (A x + q.1 • v x) + q.2 • w x) a b =
      magneticEnergy 𝓕 A a b + q.1 * energyVariation 𝓕 A v a b +
        q.1 ^ 2 * magneticEnergy 𝓕 v a b + q.2 * (energyVariation 𝓕 A w a b +
          q.1 * energyVariation 𝓕 v w a b) + q.2 ^ 2 * magneticEnergy 𝓕 w a b := by
    rw [magneticEnergy_add 𝓕 (hAs q.1) hw hab, magneticEnergy_add 𝓕 hA hv hab,
      energyVariation_add_smul 𝓕 hA hv.contDiff hw.contDiff.continuous]
  have hH (q : ℝ × ℝ) : magneticHelicity (fun x => (A x + q.1 • v x) + q.2 • w x) a b =
      magneticHelicity A a b + q.1 * helicityVariation A v a b +
        q.1 ^ 2 * magneticHelicity v a b + q.2 * (helicityVariation A w a b +
          q.1 * helicityVariation v w a b) + q.2 ^ 2 * magneticHelicity w a b := by
    rw [magneticHelicity_add (hAs q.1) hw hab, magneticHelicity_add hA hv hab,
      helicityVariation_add_smul hA hv.contDiff hw.contDiff.continuous]
  have hmin' : IsLocalExtrOn
      (fun q : ℝ × ℝ => magneticEnergy 𝓕 (fun x => (A x + q.1 • v x) + q.2 • w x) a b)
      {q | magneticHelicity (fun x => (A x + q.1 • v x) + q.2 • w x) a b =
        magneticHelicity (fun x => (A x + (0 : ℝ × ℝ).1 • v x) + (0 : ℝ × ℝ).2 • w x) a b} 0 := by
    refine .inl (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => ?_)
    have e : (fun x => (A x + (0 : ℝ × ℝ).1 • v x) + (0 : ℝ × ℝ).2 • w x) = A := by
      funext x
      simp
    rw [Set.mem_ofPred_eq, e] at hq
    refine (congrArg (fun A => magneticEnergy 𝓕 A a b) e).trans_le ?_
    simp only [add_assoc] at hq ⊢
    exact hmin _ (hv.add_smul hw q.1 q.2) hq
  simp only [hE, hH] at hmin'
  obtain ⟨l, m, hlm, h1⟩ := hmin'.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_quadratic _ _ _ _ _ _) (hasStrictFDerivAt_quadratic _ _ _ _ _ _)
  have h2 := congrArg (fun L => L ((1 : ℝ), (0 : ℝ))) h1
  have h3 := congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) h1
  simp [hv0] at h2 h3
  refine h2.resolve_left fun hm => hlm ?_
  rw [hm, zero_mul, add_zero] at h3
  rw [(mul_eq_zero.mp h3).resolve_right hw0, hm]
  rfl

end FluidDynamics
