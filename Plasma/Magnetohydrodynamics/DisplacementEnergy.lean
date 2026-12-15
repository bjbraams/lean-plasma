/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Magnetohydrodynamics.ForceOperator
public import Plasma.VectorCalculus.BoxIntegral
public import Plasma.VectorCalculus.CrossProduct
/-!

# The potential energy of a displacement

## i. Overview

Let `F` be the force operator of ideal magnetohydrodynamics at a static equilibrium. The change of
the potential energy by a displacement `ξ` is `δW = -1/2 ∫ ξ ⬝ F ξ`.

The difference `η ⬝ F ξ - ξ ⬝ F η` is a divergence. The flux has no component normal to a wall to
which `ξ`, `η` and the magnetic field `B` are tangent. The operator is therefore symmetric for
displacements that are tangent to a rigid wall. This is proved here for a box.

With `Q = ∇ × (ξ × B)` the energy is

`δW = 1/2 ∫ (Q² / μ₀ - ξ ⬝ (J × Q) + (ξ ⬝ ∇p) ∇ ⬝ ξ + γ p (∇ ⬝ ξ)²)`.

A component of `ξ` along the field changes only the last term. For a displacement perpendicular to
the field the integrand is the sum of five terms:

* `Q_⊥² / μ₀`, the bending of field lines;
* `B² (∇ ⬝ ξ + 2 ξ ⬝ κ)² / μ₀`, the compression of the magnetic field, where `κ` is the curvature of
  the field lines;
* `γ p (∇ ⬝ ξ)²`, the compression of the plasma;
* `-2 (ξ ⬝ ∇p) (ξ ⬝ κ)`, the drive by the pressure gradient;
* `-(J ⬝ B / B²) ξ ⬝ (B × Q_⊥)`, the drive by the parallel current.

The first three terms are nonnegative.

## ii. Key results

- `Plasma.IsStaticEquilibrium.inner_forceOperator_sub` : The difference is a divergence.
- `Plasma.IsStaticEquilibrium.integral_box_forceOperator_symm` : Symmetry of the force operator.
- `Plasma.IsStaticEquilibrium.integral_box_inner_forceOperator_self` : The energy integral.
- `Plasma.IsStaticEquilibrium.fluidEnergyDensity_add_parallel` : A displacement along the field.
- `Plasma.IsStaticEquilibrium.fluidEnergyDensity_eq` : The resolution of the energy.

## iii. Table of contents

- A. The symmetry of the force operator
- B. The energy integral
- C. The curvature of the field lines
- D. The resolution of the energy

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* I. B. Bernstein, E. A. Frieman, M. D. Kruskal and R. M. Kulsrud, An energy principle for
  hydromagnetic stability problems. [ref: bernstein_etal_1958]
-/

@[expose] public section

namespace Plasma

open Electromagnetism InnerProductSpace Matrix MeasureTheory Space

variable {𝓕 : FreeSpace} {B J ξ η : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} {γ : ℝ}

/-!

## A. The symmetry of the force operator

-/

/-- The gradient of a twice continuously differentiable function is continuously differentiable. -/
private lemma contDiff_grad {f : Space → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (∇ f) := by
  refine contDiff_euclidean.mpr fun i => ?_
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- The derivative of a component of a twice continuously differentiable field. -/
private lemma contDiff_deriv_component {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) : ContDiff ℝ 1 fun x => ∂[i] (fun x => f x j) x := by
  simp only [Space.deriv_eq]
  exact ((contDiff_euclidean.mp hf j).fderiv_right (by norm_num)).clm_apply contDiff_const

/-- The curl of a twice continuously differentiable field is continuously differentiable. -/
private lemma contDiff_curl {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ ⨯ f) := by
  have h := contDiff_deriv_component hf
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

/-- The divergence of a twice continuously differentiable field is continuously differentiable. -/
private lemma contDiff_div {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ ⬝ f) := by
  have h := contDiff_deriv_component hf
  exact ContDiff.sum (f := fun i x => ∂[i] (fun x => f x i) x) fun i _ => h i i

/-- The cross product of two continuously differentiable fields. -/
private lemma contDiff_cross {k : WithTop ℕ∞} {f g : Space → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) : ContDiff ℝ k fun x => f x ⨯ₑ₃ g x := by
  have h1 := contDiff_euclidean.mp hf
  have h2 := contDiff_euclidean.mp hg
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
  · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
  · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))

/-- The change of the magnetic field by a displacement is continuously differentiable. -/
lemma contDiff_displacementField (hB : ContDiff ℝ 2 B) (hξ : ContDiff ℝ 2 ξ) :
    ContDiff ℝ 1 (displacementField B ξ) := contDiff_curl (contDiff_cross hξ hB)

/-- The change of the pressure by a displacement is continuously differentiable. -/
lemma contDiff_displacementPressure (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) :
    ContDiff ℝ 1 (displacementPressure γ p ξ) := by
  have h1 : ContDiff ℝ 1 ξ := hξ.of_le one_le_two
  have h2 : ContDiff ℝ 1 p := hp.of_le one_le_two
  exact ((h1.inner ℝ (contDiff_grad hp)).neg).sub ((contDiff_const.mul h2).mul (contDiff_div hξ))

/-- The flux `-Q × (η × B) / μ₀ - p₁ η` with the changes `Q` and `p₁` of the magnetic field and the
pressure by the displacement `ξ`. Its divergence is the part of the work of the force of `ξ` on the
displacement `η` that does not contribute to the energy. -/
noncomputable def displacementFlux (𝓕 : FreeSpace) (γ : ℝ) (B : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) (ξ η : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    EuclideanSpace ℝ (Fin 3) :=
  (-𝓕.μ₀⁻¹) • (displacementField B ξ x ⨯ₑ₃ (η x ⨯ₑ₃ B x)) +
    (-displacementPressure γ p ξ x) • η x

/-- The flux is continuously differentiable. -/
lemma contDiff_displacementFlux (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ)
    (hη : ContDiff ℝ 1 η) : ContDiff ℝ 1 (displacementFlux 𝓕 γ B p ξ η) :=
  ((contDiff_cross (contDiff_displacementField hB hξ)
    (contDiff_cross hη (hB.of_le one_le_two))).const_smul (-𝓕.μ₀⁻¹)).add
      ((contDiff_displacementPressure hp hξ).neg.smul hη)

/-- The work of the force of the displacement `ξ` on the displacement `η` is a divergence minus
`Q(ξ) ⬝ Q(η) / μ₀ - η ⬝ (J × Q(ξ)) - p₁(ξ) ∇ ⬝ η`. -/
theorem inner_forceOperator (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ)
    (hη : ContDiff ℝ 1 η) (x : Space) :
    ⟪η x, forceOperator 𝓕 γ B J p ξ x⟫_ℝ =
      (∇ ⬝ displacementFlux 𝓕 γ B p ξ η) x -
        (𝓕.μ₀⁻¹ * ⟪displacementField B ξ x, displacementField B η x⟫_ℝ -
          ⟪η x, J x ⨯ₑ₃ displacementField B ξ x⟫_ℝ -
            displacementPressure γ p ξ x * (∇ ⬝ η) x) := by
  have hQ := (contDiff_displacementField hB hξ).differentiable one_ne_zero
  have hP := (contDiff_displacementPressure (γ := γ) hp hξ).differentiable one_ne_zero
  have hη' := hη.differentiable one_ne_zero
  have hηB := differentiable_fun_cross hη' (hB.differentiable two_ne_zero)
  have h1 := div_cross hQ hηB x
  have h2 := div_fun_smul hP.neg hη' x
  have h3 : (∇ ⬝ displacementFlux 𝓕 γ B p ξ η) x =
      -𝓕.μ₀⁻¹ * (∇ ⬝ fun y => displacementField B ξ y ⨯ₑ₃ (η y ⨯ₑ₃ B y)) x +
        (∇ ⬝ fun y => (-displacementPressure γ p ξ) y • η y) x := by
    have h4 := congrFun (div_add (fun y => (-𝓕.μ₀⁻¹) • (displacementField B ξ y ⨯ₑ₃ (η y ⨯ₑ₃ B y)))
      (fun y => (-displacementPressure γ p ξ) y • η y)
      ((differentiable_fun_cross hQ hηB).fun_const_smul _) (hP.neg.fun_smul hη')) x
    refine h4.trans ?_
    rw [Pi.add_apply]
    congr 1
    have h5 := div_fun_smul (a := fun _ => -𝓕.μ₀⁻¹) (differentiable_const _)
      (differentiable_fun_cross hQ hηB) x
    rw [h5]
    have h6 : ∇ (fun _ : Space => -𝓕.μ₀⁻¹) x = 0 := by
      ext i
      simp
    rw [h6, inner_zero_left, add_zero]
  have h7 : ∇ (-displacementPressure γ p ξ) x = -∇ (displacementPressure γ p ξ) x := by
    ext i
    simp only [grad_apply, PiLp.neg_apply, Space.deriv_eq]
    rw [fderiv_neg]
    rfl
  have h8 : (∇ ⨯ fun y => η y ⨯ₑ₃ B y) x = displacementField B η x := rfl
  rw [h3, h1, h2, h7, h8, forceOperator, linearizedForce]
  simp only [inner_eq_three, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    Pi.neg_apply, smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- A vector field is tangent to the faces of the box with the corners `a` and `b`. The points of
the faces are obtained from the points `y` of the box by a change of one coordinate. -/
def IsTangentToBox (v : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Set.Icc a b, v (pointOfCoord (Function.update y i (a i))) i = 0 ∧
    v (pointOfCoord (Function.update y i (b i))) i = 0

namespace IsStaticEquilibrium

/-- The current density of an equilibrium is continuously differentiable. -/
private lemma contDiff_currentDensity (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) :
    ContDiff ℝ 1 J := by
  have h1 : J = fun x => 𝓕.μ₀⁻¹ • (∇ ⨯ B) x := by
    funext x
    rw [h.ampere, inv_smul_smul₀ 𝓕.μ₀_ne_zero]
  rw [h1]
  exact (contDiff_curl hB).const_smul 𝓕.μ₀⁻¹

/-- The current density of an equilibrium has no divergence. -/
lemma div_currentDensity (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) (x : Space) :
    (∇ ⬝ J) x = 0 := by
  have h1 := div_fun_smul (a := fun _ => 𝓕.μ₀) (differentiable_const _)
    ((contDiff_currentDensity h hB).differentiable one_ne_zero) x
  have h2 : ∇ (fun _ : Space => 𝓕.μ₀) x = 0 := by
    ext i
    simp
  rw [h2, inner_zero_left, add_zero, ← funext h.ampere, div_of_curl_eq_zero _ hB] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left 𝓕.μ₀_ne_zero

/-- The force operator takes twice continuously differentiable displacements to continuous
fields. -/
lemma continuous_forceOperator (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) : Continuous (forceOperator 𝓕 γ B J p ξ) := by
  have hQ := contDiff_displacementField hB hξ
  have hd {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) (i j : Fin 3) :
      Continuous fun x => ∂[i] (fun x => f x j) x := by
    simp only [Space.deriv_eq]
    exact ((contDiff_euclidean.mp hf j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcurl : ContDiff ℝ 0 (∇ ⨯ displacementField B ξ) := by
    refine contDiff_euclidean.mpr fun i => contDiff_zero.mpr ?_
    fin_cases i
    · exact (hd hQ 1 2).sub (hd hQ 2 1)
    · exact (hd hQ 2 0).sub (hd hQ 0 2)
    · exact (hd hQ 0 1).sub (hd hQ 1 0)
  have h1 := (contDiff_cross hcurl (hB.of_le zero_le_two)).continuous
  have h2 := (contDiff_cross (contDiff_currentDensity h hB) hQ).continuous
  have h3 : Continuous (∇ (displacementPressure γ p ξ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Space.deriv_eq]
    exact ((contDiff_displacementPressure hp hξ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  exact ((h1.const_smul 𝓕.μ₀⁻¹).add h2).sub h3

/-- The triple product `J ⬝ (ξ × η)` has the derivative along the field that makes the force
operator symmetric up to a divergence. -/
private lemma inner_grad_triple (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η) (x : Space) :
    ⟪η x, J x ⨯ₑ₃ displacementField B ξ x⟫_ℝ - ⟪ξ x, ∇ p x⟫_ℝ * (∇ ⬝ η) x -
      (⟪ξ x, J x ⨯ₑ₃ displacementField B η x⟫_ℝ - ⟪η x, ∇ p x⟫_ℝ * (∇ ⬝ ξ) x) =
        ⟪∇ (fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ) x, B x⟫_ℝ := by
  have hcurl (i : Fin 3) := curl_cross_apply (contDiff_currentDensity h hB |>.differentiable
    one_ne_zero) (hB.differentiable two_ne_zero) x i
  have hdivJ := h.div_currentDensity hB x
  have hdivB := h.div_eq_zero x
  have hJi (i : Fin 3) : DifferentiableAt ℝ (fun x => J x i) x :=
    (contDiff_euclidean.mp (contDiff_currentDensity h hB) i).differentiable one_ne_zero x
  have hξi (i : Fin 3) : DifferentiableAt ℝ (fun x => ξ x i) x :=
    (contDiff_euclidean.mp hξ i).differentiable one_ne_zero x
  have hηi (i : Fin 3) : DifferentiableAt ℝ (fun x => η x i) x :=
    (contDiff_euclidean.mp hη i).differentiable one_ne_zero x
  have hzero (i : Fin 3) : (∇ ⨯ fun y => J y ⨯ₑ₃ B y) x i = 0 := by
    rw [funext h.force_balance]
    exact congrArg (fun v : Space → EuclideanSpace ℝ (Fin 3) => v x i) (curl_of_grad_eq_zero p hp)
  have hgrad (j : Fin 3) : ∂[j] (fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ) x =
      ∂[j] (fun x => J x 0) x * (ξ x 1 * η x 2 - ξ x 2 * η x 1) +
      ∂[j] (fun x => J x 1) x * (ξ x 2 * η x 0 - ξ x 0 * η x 2) +
      ∂[j] (fun x => J x 2) x * (ξ x 0 * η x 1 - ξ x 1 * η x 0) +
      J x 0 * (∂[j] (fun x => ξ x 1) x * η x 2 + ξ x 1 * ∂[j] (fun x => η x 2) x -
        ∂[j] (fun x => ξ x 2) x * η x 1 - ξ x 2 * ∂[j] (fun x => η x 1) x) +
      J x 1 * (∂[j] (fun x => ξ x 2) x * η x 0 + ξ x 2 * ∂[j] (fun x => η x 0) x -
        ∂[j] (fun x => ξ x 0) x * η x 2 - ξ x 0 * ∂[j] (fun x => η x 2) x) +
      J x 2 * (∂[j] (fun x => ξ x 0) x * η x 1 + ξ x 0 * ∂[j] (fun x => η x 1) x -
        ∂[j] (fun x => ξ x 1) x * η x 0 - ξ x 1 * ∂[j] (fun x => η x 0) x) := by
    have hc (a b c : Fin 3) := (hJi a).hasFDerivAt.mul
      (((hξi b).hasFDerivAt.mul (hηi c).hasFDerivAt).fun_sub
        ((hξi c).hasFDerivAt.mul (hηi b).hasFDerivAt))
    have h4 := ((hc 0 1 2).fun_add (hc 1 2 0)).fun_add (hc 2 0 1)
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two, Space.deriv_eq]
    refine (congrArg (fun L => L (basis j)) h4.fderiv).trans ?_
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  have hQ (i : Fin 3) : displacementField B ξ x i = _ := curl_cross_apply
    (hξ.differentiable one_ne_zero) (hB.differentiable two_ne_zero) x i
  have hR (i : Fin 3) : displacementField B η x i = _ := curl_cross_apply
    (hη.differentiable one_ne_zero) (hB.differentiable two_ne_zero) x i
  have c0 := hcurl 0
  have c1 := hcurl 1
  have c2 := hcurl 2
  rw [hzero] at c0 c1 c2
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two] at hgrad
  simp only [inner_eq_three, ← h.force_balance, cross_apply_zero, cross_apply_one, cross_apply_two,
    grad_apply, hgrad, hQ, hR]
  simp only [Space.div, Fin.sum_univ_three] at hdivJ hdivB c0 c1 c2 ⊢
  linear_combination (ξ x 1 * η x 2 - ξ x 2 * η x 1) * c0 +
    (ξ x 2 * η x 0 - ξ x 0 * η x 2) * c1 + (ξ x 0 * η x 1 - ξ x 1 * η x 0) * c2 +
    2 * (J x 0 * (ξ x 1 * η x 2 - ξ x 2 * η x 1) + J x 1 * (ξ x 2 * η x 0 - ξ x 0 * η x 2) +
      J x 2 * (ξ x 0 * η x 1 - ξ x 1 * η x 0)) * hdivB -
    (B x 0 * (ξ x 1 * η x 2 - ξ x 2 * η x 1) + B x 1 * (ξ x 2 * η x 0 - ξ x 0 * η x 2) +
      B x 2 * (ξ x 0 * η x 1 - ξ x 1 * η x 0)) * hdivJ

/-- The divergence of a difference. -/
private lemma div_fun_sub (f g : Space → EuclideanSpace ℝ (Fin 3)) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    (∇ ⬝ fun x => f x - g x) = fun x => (∇ ⬝ f) x - (∇ ⬝ g) x := by
  funext x
  have hfi (i : Fin 3) : DifferentiableAt ℝ (fun x => f x i) x :=
    (differentiable_euclidean.mp hf i) x
  have hgi (i : Fin 3) : DifferentiableAt ℝ (fun x => g x i) x :=
    (differentiable_euclidean.mp hg i) x
  simp only [Space.div, ← Finset.sum_sub_distrib, Space.deriv_eq, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sub (hfi i) (hgi i), _root_.sub_apply]

/-- The flux in the difference of the works of two displacements on each other. -/
private lemma contDiff_symmetryFlux (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η) :
    ContDiff ℝ 1 fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ • B x + displacementFlux 𝓕 γ B p ξ η x -
      displacementFlux 𝓕 γ B p η ξ x :=
  ((((contDiff_currentDensity h hB).inner ℝ (contDiff_cross (hξ.of_le one_le_two)
    (hη.of_le one_le_two))).smul (hB.of_le one_le_two)).add
      (contDiff_displacementFlux hB hp hξ (hη.of_le one_le_two))).sub
        (contDiff_displacementFlux hB hp hη (hξ.of_le one_le_two))

/-- The difference of the works of the forces of two displacements on each other is a
divergence. -/
theorem inner_forceOperator_sub (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η) (x : Space) :
    ⟪η x, forceOperator 𝓕 γ B J p ξ x⟫_ℝ - ⟪ξ x, forceOperator 𝓕 γ B J p η x⟫_ℝ =
      (∇ ⬝ fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ • B x + displacementFlux 𝓕 γ B p ξ η x -
        displacementFlux 𝓕 γ B p η ξ x) x := by
  have hξ1 := hξ.of_le one_le_two
  have hη1 := hη.of_le one_le_two
  have hT : ContDiff ℝ 1 fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ :=
    (contDiff_currentDensity h hB).inner ℝ (contDiff_cross hξ1 hη1)
  have hTd := hT.differentiable one_ne_zero
  have hBd := hB.differentiable two_ne_zero
  have hWd := (contDiff_displacementFlux (𝓕 := 𝓕) (γ := γ) hB hp hξ hη1).differentiable one_ne_zero
  have hVd := (contDiff_displacementFlux (𝓕 := 𝓕) (γ := γ) hB hp hη hξ1).differentiable one_ne_zero
  have h1 := h.inner_grad_triple hB hp hξ1 hη1 x
  have h2 := div_fun_smul hTd hBd x
  have h3 := congrFun (div_add (fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ • B x)
    (displacementFlux 𝓕 γ B p ξ η) (hTd.fun_smul hBd) hWd) x
  have h4 := congrFun (div_fun_sub (fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ • B x +
    displacementFlux 𝓕 γ B p ξ η x) (displacementFlux 𝓕 γ B p η ξ)
      ((hTd.fun_smul hBd).fun_add hWd) hVd) x
  refine Eq.trans ?_ h4.symm
  simp only
  refine Eq.trans ?_ (congrArg (· - _) h3.symm)
  rw [Pi.add_apply, h2, h.div_eq_zero, inner_forceOperator hB hp hξ hη1,
    inner_forceOperator hB hp hη hξ1, real_inner_comm (displacementField B ξ x)]
  simp only [displacementPressure]
  linear_combination h1

/-- The flux through a wall to which the displacements and the magnetic field are tangent. -/
private lemma displacementFlux_wall {x : Space} {i : Fin 3} (hBi : B x i = 0) (hηi : η x i = 0) :
    displacementFlux 𝓕 γ B p ξ η x i = 0 := by
  have h1 (u v w : EuclideanSpace ℝ (Fin 3)) : (u ⨯ₑ₃ (v ⨯ₑ₃ w)) i =
      ⟪u, w⟫_ℝ * v i - ⟪u, v⟫_ℝ * w i := by
    rw [Space.cross_anticomm, cross_cross_eq, real_inner_comm, real_inner_comm u w]
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [displacementFlux, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h1, hBi, hηi]
  simp

/-- The force operator is symmetric for displacements of the plasma in a box that are tangent to
the walls, if the magnetic field is tangent to the walls. -/
theorem integral_box_forceOperator_symm (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η) {a b : Fin 3 → ℝ}
    (hab : a ≤ b) (hBw : IsTangentToBox B a b) (hξw : IsTangentToBox ξ a b)
    (hηw : IsTangentToBox η a b) :
    ∫ y in Set.Icc a b, ⟪η (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ =
      ∫ y in Set.Icc a b, ⟪ξ (pointOfCoord y), forceOperator 𝓕 γ B J p η (pointOfCoord y)⟫_ℝ := by
  have hflux := h.contDiff_symmetryFlux (γ := γ) hB hp hξ hη
  have hwall (c : Fin 3 → ℝ) (i : Fin 3) (y : Fin 3 → ℝ)
      (h1 : B (pointOfCoord (Function.update y i (c i))) i = 0)
      (h2 : ξ (pointOfCoord (Function.update y i (c i))) i = 0)
      (h3 : η (pointOfCoord (Function.update y i (c i))) i = 0) :
      (fun x => ⟪J x, ξ x ⨯ₑ₃ η x⟫_ℝ • B x + displacementFlux 𝓕 γ B p ξ η x -
        displacementFlux 𝓕 γ B p η ξ x) (pointOfCoord (Function.update y i (c i))) i = 0 := by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [displacementFlux_wall h1 h3, displacementFlux_wall h1 h2, h1]
    ring
  have h0 := integral_box_div_eq_zero (fun i => contDiff_euclidean.mp hflux i) hab
    fun i y hy => (hwall a i y (hBw i y hy).1 (hξw i y hy).1 (hηw i y hy).1).trans
      (hwall b i y (hBw i y hy).2 (hξw i y hy).2 (hηw i y hy).2).symm
  have hc := (contDiff_pointOfCoord (k := 0)).continuous
  have hint {ξ η : Space → EuclideanSpace ℝ (Fin 3)} (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η) :
      IntegrableOn (fun y => ⟪η (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ)
        (Set.Icc a b) :=
    ((hη.continuous.comp hc).inner ((h.continuous_forceOperator hB hp hξ).comp hc)).continuousOn
      |>.integrableOn_compact isCompact_Icc
  rw [← sub_eq_zero, ← integral_sub (hint hξ hη) (hint hη hξ)]
  simp only [h.inner_forceOperator_sub hB hp hξ hη]
  exact h0

/-!

## B. The energy integral

-/

/-- The part of the density of twice the potential energy of a displacement `ξ` that does not depend
on the compressibility of the plasma, `Q² / μ₀ - ξ ⬝ (J × Q) + (ξ ⬝ ∇p) ∇ ⬝ ξ`. -/
noncomputable def _root_.Plasma.fluidEnergyDensity (𝓕 : FreeSpace)
    (B J : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ)
    (ξ : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : ℝ :=
  𝓕.μ₀⁻¹ * ⟪displacementField B ξ x, displacementField B ξ x⟫_ℝ -
    ⟪ξ x, J x ⨯ₑ₃ displacementField B ξ x⟫_ℝ + ⟪ξ x, ∇ p x⟫_ℝ * (∇ ⬝ ξ) x

/-- The potential energy `δW = -1/2 ∫ ξ ⬝ F ξ` of a displacement tangent to the walls of a box. -/
theorem integral_box_inner_forceOperator_self (h : IsStaticEquilibrium 𝓕 B J p)
    (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) {a b : Fin 3 → ℝ}
    (hab : a ≤ b) (hBw : IsTangentToBox B a b) (hξw : IsTangentToBox ξ a b) :
    -(1 / 2) * ∫ y in Set.Icc a b,
        ⟪ξ (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ =
      1 / 2 * ∫ y in Set.Icc a b, (fluidEnergyDensity 𝓕 B J p ξ (pointOfCoord y) +
        γ * p (pointOfCoord y) * (∇ ⬝ ξ) (pointOfCoord y) ^ 2) := by
  have hξ1 := hξ.of_le one_le_two
  have hflux := contDiff_displacementFlux (𝓕 := 𝓕) (γ := γ) hB hp hξ hξ1
  have h0 := integral_box_div_eq_zero (fun i => contDiff_euclidean.mp hflux i) hab
    fun i y hy => (displacementFlux_wall (hBw i y hy).1 (hξw i y hy).1).trans
      (displacementFlux_wall (hBw i y hy).2 (hξw i y hy).2).symm
  have hc := (contDiff_pointOfCoord (k := 0)).continuous
  have hF : Continuous fun y =>
      ⟪ξ (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ :=
    (hξ.continuous.comp hc).inner ((h.continuous_forceOperator hB hp hξ).comp hc)
  have key (y : Fin 3 → ℝ) : (∇ ⬝ displacementFlux 𝓕 γ B p ξ ξ) (pointOfCoord y) =
      ⟪ξ (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ +
        (fluidEnergyDensity 𝓕 B J p ξ (pointOfCoord y) +
          γ * p (pointOfCoord y) * (∇ ⬝ ξ) (pointOfCoord y) ^ 2) := by
    rw [inner_forceOperator hB hp hξ hξ1, fluidEnergyDensity, displacementPressure]
    ring
  have hcdiv : Continuous fun y => (∇ ⬝ displacementFlux 𝓕 γ B p ξ ξ) (pointOfCoord y) := by
    have hi (i : Fin 3) : Continuous fun x =>
        ∂[i] (fun x => displacementFlux 𝓕 γ B p ξ ξ x i) x := by
      simp only [Space.deriv_eq]
      exact ((contDiff_euclidean.mp hflux i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    simp only [Space.div]
    exact continuous_finsetSum _ fun i _ => (hi i).comp hc
  have hE : Continuous fun y => fluidEnergyDensity 𝓕 B J p ξ (pointOfCoord y) +
      γ * p (pointOfCoord y) * (∇ ⬝ ξ) (pointOfCoord y) ^ 2 :=
    (hcdiv.sub hF).congr fun y => by simp only [Pi.sub_apply, key, add_sub_cancel_left]
  simp only [key] at h0
  rw [integral_add (hF.continuousOn.integrableOn_compact isCompact_Icc)
    (hE.continuousOn.integrableOn_compact isCompact_Icc)] at h0
  linarith

/-- A displacement `l B` along the field changes the energy density only by a divergence. Its flux
is tangent to a wall to which the magnetic field is tangent. -/
theorem fluidEnergyDensity_add_parallel (h : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B)
    (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 1 ξ) {l : Space → ℝ} (hl : ContDiff ℝ 1 l) (x : Space) :
    fluidEnergyDensity 𝓕 B J p (fun x => ξ x + l x • B x) x =
      fluidEnergyDensity 𝓕 B J p ξ x + (∇ ⬝ fun x => (l x * ⟪ξ x, ∇ p x⟫_ℝ) • B x) x := by
  have hBd := hB.differentiable two_ne_zero
  have hξd := hξ.differentiable one_ne_zero
  have hld := hl.differentiable one_ne_zero
  have hpg := contDiff_grad hp
  have hpd := hpg.differentiable one_ne_zero
  have hGd : Differentiable ℝ fun x => ⟪ξ x, ∇ p x⟫_ℝ := hξd.inner ℝ hpd
  have hQ : displacementField B (fun x => ξ x + l x • B x) = displacementField B ξ := by
    have h1 : (fun x => (ξ x + l x • B x) ⨯ₑ₃ B x) = fun x => ξ x ⨯ₑ₃ B x := by
      funext x
      rw [cross_add_left, cross_smul_left, cross_self_eq_zero, smul_zero, add_zero]
    rw [displacementField, h1, displacementField]
  have hBp (x : Space) := h.inner_magneticField_grad x
  have hG : ⟪ξ x + l x • B x, ∇ p x⟫_ℝ = ⟪ξ x, ∇ p x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, hBp, mul_zero, add_zero]
  have hdiv1 : (∇ ⬝ fun x => ξ x + l x • B x) x = (∇ ⬝ ξ) x + ⟪∇ l x, B x⟫_ℝ := by
    have h1 := congrFun (div_add ξ (fun x => l x • B x) hξd (hld.fun_smul hBd)) x
    refine h1.trans ?_
    rw [Pi.add_apply, div_fun_smul hld hBd, h.div_eq_zero, mul_zero, zero_add]
  -- The derivative of `ξ ⬝ ∇p` along the field is the product of `Q` and the pressure gradient.
  have hQp : ⟪∇ (fun x => ⟪ξ x, ∇ p x⟫_ℝ) x, B x⟫_ℝ = ⟪displacementField B ξ x, ∇ p x⟫_ℝ := by
    have h2 := div_cross (differentiable_fun_cross hξd hBd) hpd x
    have h3 : (fun y => (ξ y ⨯ₑ₃ B y) ⨯ₑ₃ ∇ p y) = fun y => ⟪ξ y, ∇ p y⟫_ℝ • B y := by
      funext y
      rw [cross_cross_eq, hBp, zero_smul, sub_zero]
    have h4 : (∇ ⨯ ∇ p) x = 0 := congrFun (curl_of_grad_eq_zero p hp) x
    rw [h3, div_fun_smul hGd hBd, h.div_eq_zero, h4, inner_zero_right, sub_zero, mul_zero,
      zero_add] at h2
    rw [h2, real_inner_comm]
    rfl
  have hJQ : ⟪B x, J x ⨯ₑ₃ displacementField B ξ x⟫_ℝ = -⟪displacementField B ξ x, ∇ p x⟫_ℝ := by
    rw [← h.force_balance]
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have hgradl : ∇ (fun x => l x * ⟪ξ x, ∇ p x⟫_ℝ) x =
      l x • ∇ (fun x => ⟪ξ x, ∇ p x⟫_ℝ) x + ⟪ξ x, ∇ p x⟫_ℝ • ∇ l x := by
    ext i
    simp only [grad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_mul (hld x) (hGd x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [div_fun_smul (hld.fun_mul hGd) hBd, h.div_eq_zero, hgradl]
  simp only [fluidEnergyDensity, hQ]
  rw [hG, hdiv1, inner_add_left (ξ x), real_inner_smul_left, hJQ, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hQp]
  ring

end IsStaticEquilibrium

/-!

## C. The curvature of the field lines

-/

/-- The curvature `κ = (b ⬝ ∇) b` of the field lines, where `b = B / |B|`. -/
noncomputable def fieldLineCurvature (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∑ j, ‖B x‖⁻¹ * B x j * ∂[j] (fun x => ‖B x‖⁻¹ * B x i) x

/-- For a vector `w` perpendicular to the field, `w ⬝ κ = w ⬝ (B ⬝ ∇) B / B²`. -/
lemma inner_fieldLineCurvature {x : Space} (hB : DifferentiableAt ℝ B x) (hB0 : B x ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ⟪w, B x⟫_ℝ = 0) :
    ⟪w, fieldLineCurvature B x⟫_ℝ * ‖B x‖ ^ 2 =
      ∑ i, w i * ∑ j, B x j * ∂[j] (fun x => B x i) x := by
  have hn : DifferentiableAt ℝ (fun x => ‖B x‖⁻¹) x := (hB.norm ℝ hB0).fun_inv (norm_ne_zero_iff.mpr
    hB0)
  have hBi (i : Fin 3) : DifferentiableAt ℝ (fun x => B x i) x := by fun_prop
  have hd (i j : Fin 3) : ∂[j] (fun x => ‖B x‖⁻¹ * B x i) x =
      ‖B x‖⁻¹ * ∂[j] (fun x => B x i) x + B x i * ∂[j] (fun x => ‖B x‖⁻¹) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul hn (hBi i)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have h0 : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr hB0
  simp only [inner_eq_three] at hw
  simp only [inner_eq_three, fieldLineCurvature, hd, Fin.sum_univ_three]
  generalize ∂[0] (fun x => ‖B x‖⁻¹) x = d₀
  generalize ∂[1] (fun x => ‖B x‖⁻¹) x = d₁
  generalize ∂[2] (fun x => ‖B x‖⁻¹) x = d₂
  generalize ‖B x‖ = β at *
  field_simp
  linear_combination β * (B x 0 * d₀ + B x 1 * d₁ + B x 2 * d₂) * hw

/-!

## D. The resolution of the energy

-/

namespace IsStaticEquilibrium

/-- The component along the field of the change `Q` of the magnetic field,
`B ⬝ Q = -B² (∇ ⬝ ξ + 2 ξ ⬝ κ) + μ₀ ξ ⬝ ∇p`, for a displacement perpendicular to the field. -/
lemma inner_displacementField (h : IsStaticEquilibrium 𝓕 B J p) (hB : Differentiable ℝ B)
    (hξ : Differentiable ℝ ξ) (hperp : ∀ x, ⟪ξ x, B x⟫_ℝ = 0) {x : Space} (hB0 : B x ≠ 0) :
    ⟪B x, displacementField B ξ x⟫_ℝ =
      -(‖B x‖ ^ 2 * ((∇ ⬝ ξ) x + 2 * ⟪ξ x, fieldLineCurvature B x⟫_ℝ)) +
        𝓕.μ₀ * ⟪ξ x, ∇ p x⟫_ℝ := by
  have hκ := inner_fieldLineCurvature (hB x) hB0 (hperp x)
  have hBi (i : Fin 3) : DifferentiableAt ℝ (fun x => B x i) x := by
    have := hB x
    fun_prop
  have hξi (i : Fin 3) : DifferentiableAt ℝ (fun x => ξ x i) x := by
    have := hξ x
    fun_prop
  -- The derivative of `ξ ⬝ B = 0` in the direction `j`.
  have hz (j : Fin 3) : ∑ i, (ξ x i * ∂[j] (fun x => B x i) x +
      B x i * ∂[j] (fun x => ξ x i) x) = 0 := by
    have h1 := (((hξi 0).hasFDerivAt.mul (hBi 0).hasFDerivAt).fun_add
      ((hξi 1).hasFDerivAt.mul (hBi 1).hasFDerivAt)).fun_add
        ((hξi 2).hasFDerivAt.mul (hBi 2).hasFDerivAt)
    have h2 : (fun x => ⟪ξ x, B x⟫_ℝ) = fun _ => 0 := funext hperp
    simp only [inner_eq_three] at h2
    have h3 : fderiv ℝ (fun x => ξ x 0 * B x 0 + ξ x 1 * B x 1 + ξ x 2 * B x 2) x (basis j) =
        0 := by
      rw [h2]
      simp
    replace h3 := (congrArg (fun L => L (basis j)) h1.fderiv).symm.trans h3
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h3
    simpa only [Fin.sum_univ_three, Space.deriv_eq] using h3
  have hf (i : Fin 3) := curl_cross_self_apply (hB x) i
  simp only [deriv_inner_self_div_two (hB x), h.curl_cross_eq, PiLp.smul_apply, smul_eq_mul] at hf
  have hQ (i : Fin 3) : displacementField B ξ x i = _ := curl_cross_apply hξ hB x i
  have hdivB := h.div_eq_zero x
  have hn : ‖B x‖ ^ 2 = B x 0 * B x 0 + B x 1 * B x 1 + B x 2 * B x 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_three]
  have e0 := hf 0
  have e1 := hf 1
  have e2 := hf 2
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have hs := hperp x
  have hexp : ⟪B x, displacementField B ξ x⟫_ℝ =
      -(‖B x‖ ^ 2 * (∇ ⬝ ξ) x) - 2 * (⟪ξ x, fieldLineCurvature B x⟫_ℝ * ‖B x‖ ^ 2) +
        𝓕.μ₀ * ⟪ξ x, ∇ p x⟫_ℝ := by
    rw [hκ, hn]
    simp only [inner_eq_three, hQ, hdivB] at hs ⊢
    simp only [Fin.sum_univ_three] at e0 e1 e2 z0 z1 z2 ⊢
    linear_combination -(ξ x 0) * e0 - ξ x 1 * e1 - ξ x 2 * e2 + B x 0 * z0 + B x 1 * z1 +
      B x 2 * z2
  rw [hexp]
  ring

/-- The energy density of a displacement perpendicular to the magnetic field. Here `Q_⊥` is the part
of the change `Q` of the magnetic field that is perpendicular to the field. -/
theorem fluidEnergyDensity_eq (h : IsStaticEquilibrium 𝓕 B J p) (hB : Differentiable ℝ B)
    (hξ : Differentiable ℝ ξ) (hperp : ∀ x, ⟪ξ x, B x⟫_ℝ = 0) {x : Space} (hB0 : B x ≠ 0)
    {Qperp : EuclideanSpace ℝ (Fin 3)} (hQ : Qperp = displacementField B ξ x -
      (⟪B x, displacementField B ξ x⟫_ℝ / ‖B x‖ ^ 2) • B x) :
    fluidEnergyDensity 𝓕 B J p ξ x = ‖Qperp‖ ^ 2 / 𝓕.μ₀ +
      ‖B x‖ ^ 2 * ((∇ ⬝ ξ) x + 2 * ⟪ξ x, fieldLineCurvature B x⟫_ℝ) ^ 2 / 𝓕.μ₀ -
        2 * ⟪ξ x, ∇ p x⟫_ℝ * ⟪ξ x, fieldLineCurvature B x⟫_ℝ -
          ⟪J x, B x⟫_ℝ / ‖B x‖ ^ 2 * ⟪ξ x, B x ⨯ₑ₃ Qperp⟫_ℝ := by
  have hpar := h.inner_displacementField hB hξ hperp hB0
  have hn : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB0)
  have hμ := 𝓕.μ₀_ne_zero
  have hs := hperp x
  set Q := displacementField B ξ x with hQdef
  have hBB : ⟪B x, B x⟫_ℝ = ‖B x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have h1 : ‖Qperp‖ ^ 2 = ⟪Q, Q⟫_ℝ - ⟪B x, Q⟫_ℝ ^ 2 / ‖B x‖ ^ 2 := by
    rw [hQ, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hBB,
      real_inner_comm Q (B x)]
    field_simp
    ring
  have h2 : ⟪ξ x, B x ⨯ₑ₃ Qperp⟫_ℝ = ⟪ξ x, B x ⨯ₑ₃ Q⟫_ℝ := by
    rw [hQ, sub_eq_add_neg, ← neg_smul]
    have h3 (v w z : EuclideanSpace ℝ (Fin 3)) : v ⨯ₑ₃ (w + z) = v ⨯ₑ₃ w + v ⨯ₑ₃ z := by
      simp [map_add]
    rw [h3, cross_smul_right, cross_self_eq_zero, smul_zero, add_zero]
  have h4 : ‖B x‖ ^ 2 * ⟪ξ x, J x ⨯ₑ₃ Q⟫_ℝ =
      ⟪J x, B x⟫_ℝ * ⟪ξ x, B x ⨯ₑ₃ Q⟫_ℝ + ⟪B x, Q⟫_ℝ * ⟪ξ x, ∇ p x⟫_ℝ := by
    rw [← hBB, ← h.force_balance]
    simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two] at hs ⊢
    linear_combination (B x 0 * (J x 1 * Q 2 - J x 2 * Q 1) + B x 1 * (J x 2 * Q 0 - J x 0 * Q 2) +
      B x 2 * (J x 0 * Q 1 - J x 1 * Q 0)) * hs
  have h5 : ⟪ξ x, J x ⨯ₑ₃ Q⟫_ℝ = (⟪J x, B x⟫_ℝ * ⟪ξ x, B x ⨯ₑ₃ Q⟫_ℝ +
      ⟪B x, Q⟫_ℝ * ⟪ξ x, ∇ p x⟫_ℝ) / ‖B x‖ ^ 2 := by
    rw [eq_div_iff hn, ← h4]
    ring
  rw [fluidEnergyDensity, h1, h2, h5, hpar]
  field_simp
  ring

end IsStaticEquilibrium

end Plasma
