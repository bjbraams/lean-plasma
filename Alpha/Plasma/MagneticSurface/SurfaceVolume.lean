/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.SurfaceDivergence
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-!

# The volume between magnetic surfaces

The volume enclosed by a toroidal surface and its derivative.

## i. Overview

A family of nested toroidal surfaces is described by the position `X(Φ, θ, ζ)` with the Jacobian
`J = X_Φ ⬝ (X_θ ⨯ X_ζ)`. The volume of the shell between the surfaces `Φ₀` and `Φ₁` is the integral
of `|J|` over the labels. If `J` is not negative then the derivative of the volume `V(Φ)` enclosed
by a surface is `V' = ∫ J dθ dζ`, the weight in the definition of the surface average.

## ii. Key results

- `Plasma.volume_image_eq` : The volume of the image of a set of labels.
- `Plasma.volume_shell_eq` : The volume of a shell.
- `Plasma.hasDerivAt_enclosedVolume` : The derivative of the enclosed volume.

## iii. Table of contents

- A. Change of variables
- B. The volume of a shell

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
-/

@[expose] public section

namespace Plasma

open Space MeasureTheory InnerProductSpace Matrix

/-!

## A. Change of variables

-/

/-- The three labels as a vector of coordinates. -/
private noncomputable def labelEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

/-- The components of a point as a pair of the label and the two angles. -/
private lemma labelEquiv_apply (y : Fin 3 → ℝ) : labelEquiv y = (y 0, y 1, y 2) := rfl

/-- The identification of the coordinate spaces preserves the volume. -/
private lemma measurePreserving_labelEquiv : MeasurePreserving labelEquiv volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

/-- The coordinates of a point of space preserve the volume. -/
private lemma measurePreserving_coord :
    MeasurePreserving (fun x : Space => fun i : Fin 3 => x i) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp Space.basis.measurePreserving_repr

/-- The image of a set under `f` is the preimage under injective coordinates `c` of the image under
`f` in coordinates. -/
private lemma preimage_image_coord {α β γ δ : Type*} (e : α ≃ β) (f : β → γ) {c : γ → δ}
    (hc : Function.Injective c) (s : Set β) :
    c ⁻¹' ((fun y => c (f (e y))) '' (e ⁻¹' s)) = f '' s := by
  rw [← Set.image_image (fun z => c (f z)) e, e.image_preimage, ← Set.image_image c f,
    Set.preimage_image_eq _ hc]

/-- The volume of the image of a set of labels is the integral of the absolute value of the
Jacobian. -/
lemma volume_image_eq {X : ℝ × ℝ × ℝ → Space} (hX : Differentiable ℝ X) {s : Set (ℝ × ℝ × ℝ)}
    (hs : MeasurableSet s) (hinj : Set.InjOn X s) :
    volume (X '' s) = ∫⁻ z in s, ENNReal.ofReal |surfaceJacobian X 1 z| := by
  set c : Space → Fin 3 → ℝ := fun x i => x i with hc
  set Y : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => c (X (labelEquiv y)) with hY
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.proj 0).prod
    ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2))
  have hcinj : Function.Injective c := fun x y h => Space.eq_of_apply fun i => congrFun h i
  -- The derivative in coordinates.
  set K : Space →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi fun i => Space.coordCLM i
  set D : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := fun y =>
    K.comp ((fderiv ℝ X (labelEquiv y)).comp ℓ)
  have hDY (y : Fin 3 → ℝ) : HasFDerivAt Y (D y) y := by
    have h1 : HasFDerivAt (fun y => X (labelEquiv y)) ((fderiv ℝ X (labelEquiv y)).comp ℓ) y :=
      (hX (labelEquiv y)).hasFDerivAt.comp y ℓ.hasFDerivAt
    have h2 := (K.hasFDerivAt (x := X (labelEquiv y))).comp y h1
    refine h2.congr_of_eventuallyEq (.of_forall fun y => funext fun i => ?_)
    simp [hY, hc, K, Space.coordCLM_apply, Space.coord_apply]
  have hdet (y : Fin 3 → ℝ) : |(D y).det| = |surfaceJacobian X 1 (labelEquiv y)| := by
    have h1 : (D y).det = Matrix.det (LinearMap.toMatrix' (D y : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) :=
      (LinearMap.det_toMatrix' _).symm
    have h2 (i j : Fin 3) : LinearMap.toMatrix' (D y : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) i j =
        tangentVector X (labelEquiv y) (ℓ (Pi.single j 1)) i := by
      rw [LinearMap.toMatrix'_apply]
      simp [D, K, tangentVector, Space.coordCLM_apply, Space.coord_apply]
    have e0 : ℓ (Pi.single 0 1) = (1, 0, 0) := by simp [ℓ]
    have e1 : ℓ (Pi.single 1 1) = (0, 1, 0) := by simp [ℓ]
    have e2 : ℓ (Pi.single 2 1) = (0, 0, 1) := by simp [ℓ]
    rw [h1, Matrix.det_fin_three]
    simp only [h2, e0, e1, e2, surfaceJacobian, coordinateJacobian, inner_eq_three,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    congr 1
    ring
  have hsm : MeasurableSet (labelEquiv ⁻¹' s) := labelEquiv.measurable hs
  have hYinj : Set.InjOn Y (labelEquiv ⁻¹' s) := fun y hy y' hy' h =>
    labelEquiv.injective (hinj hy hy' (hcinj h))
  have hXs : MeasurableSet (X '' s) :=
    hs.image_of_continuousOn_injOn hX.continuous.continuousOn hinj
  have himage : c ⁻¹' (Y '' (labelEquiv ⁻¹' s)) = X '' s :=
    preimage_image_coord labelEquiv.toEquiv X hcinj s
  have hYs : MeasurableSet (Y '' (labelEquiv ⁻¹' s)) :=
    hsm.image_of_continuousOn_injOn
      (fun y _ => (hDY y).continuousAt.continuousWithinAt) hYinj
  rw [← himage, measurePreserving_coord.measure_preimage hYs.nullMeasurableSet,
    ← lintegral_abs_det_fderiv_eq_addHaar_image volume hsm (fun y _ => (hDY y).hasFDerivWithinAt)
      hYinj]
  simp only [hdet]
  exact measurePreserving_labelEquiv.setLIntegral_comp_preimage_emb labelEquiv.measurableEmbedding
    (fun z => ENNReal.ofReal |surfaceJacobian X 1 z|) s

/-!

## B. The volume of a shell

-/

/-- A triple product of continuous vector fields is continuous. -/
private lemma continuous_triple {V : Type*} [TopologicalSpace V]
    {p q r : V → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) : Continuous fun z => ⟪p z, q z ⨯ₑ₃ r z⟫_ℝ := by
  have hc {p : V → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) (i : Fin 3) :
      Continuous fun z => p z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hp
  have h1 := hc hp
  have h2 := hc hq
  have h3 := hc hr
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  fun_prop

/-- The Jacobian is continuous. -/
private lemma continuous_surfaceJacobian {X : ℝ × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X) :
    Continuous (surfaceJacobian X 1) :=
  continuous_triple (contDiff_tangentVector hX _).continuous
    (contDiff_tangentVector hX _).continuous (contDiff_tangentVector hX _).continuous

/-- The points between the surfaces `s₀` and `s₁`, up to a set of measure zero. -/
noncomputable def shell (X : ℝ × ℝ × ℝ → Space) (s₀ s₁ : ℝ) : Set Space :=
  X '' (Set.Ioc s₀ s₁ ×ˢ Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))

/-- The volume of the shell between two surfaces is the integral of `V' = ∫ J dθ dζ` over the
label. -/
lemma volume_shell_eq {X : ℝ × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hinj : Set.InjOn X (Set.Ioc s₀ s₁ ×ˢ Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)))
    (hJ : ∀ z, 0 ≤ surfaceJacobian X 1 z) :
    volume.real (shell X s₀ s₁) =
      ∫ s in s₀..s₁, angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ) := by
  set Q := Set.Ioc s₀ s₁ ×ˢ Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hcJ := continuous_surfaceJacobian hX
  have hsub : Q ⊆ Set.Icc s₀ s₁ ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) :=
    Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint : IntegrableOn (surfaceJacobian X 1) Q :=
    (hcJ.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
  rw [shell, measureReal_def, volume_image_eq (hX.differentiable two_ne_zero) hQ hinj]
  simp only [abs_of_nonneg (hJ _)]
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall hJ) hint.1, Measure.volume_eq_prod,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  have h2 : IntegrableOn (fun y : ℝ × ℝ => surfaceJacobian X 1 (s, y))
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) (volume.prod volume) :=
    ((hcJ.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (s, y))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  change ∫ y in _, surfaceJacobian X 1 (s, y) = _
  rw [Measure.volume_eq_prod, setIntegral_prod _ h2, angleIntegral]
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Let the volume enclosed by the surface `s` be `V(s)`, so that the differences of `V` are the
volumes of the shells. Then the derivative of `V` is `∫ J dθ dζ`. -/
lemma hasDerivAt_enclosedVolume {X : ℝ × ℝ × ℝ → Space} (hX : ContDiff ℝ 2 X) {a b : ℝ}
    (hinj : Set.InjOn X (Set.Ioc a b ×ˢ Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)))
    (hJ : ∀ z, 0 ≤ surfaceJacobian X 1 z) {V₀ : ℝ} {V : ℝ → ℝ}
    (hV : ∀ s ∈ Set.Ioo a b, V s = V₀ + volume.real (shell X a s)) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt V (angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ)) s := by
  have hcJ := continuous_surfaceJacobian hX
  have hcV : Continuous fun s => angleIntegral fun θ ζ => surfaceJacobian X 1 (s, θ, ζ) := by
    unfold angleIntegral
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact hcJ.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
  refine ((hcV.integral_hasStrictDerivAt a s).hasDerivAt.const_add V₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [hV r hr, volume_shell_eq hX hr.1.le (hinj.mono (Set.prod_mono
    (Set.Ioc_subset_Ioc_right hr.2.le) subset_rfl)) hJ]

end Plasma
