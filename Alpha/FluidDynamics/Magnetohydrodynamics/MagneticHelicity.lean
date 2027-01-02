/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Alpha.SpaceAndTime.Space.Integrals.Box
public import Alpha.FluidDynamics.Magnetohydrodynamics.Resistive
public import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
public import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The magnetic helicity

The linking of field lines and its conservation in an ideal plasma.

## i. Overview

The magnetic helicity of the field `B = ∇ ⨯ A` in a volume is the integral `∫ A ⬝ B`. The volume
here is a box. The gauge transformation `A + ∇χ` changes the helicity by the flux of `χ B` through
the faces. The helicity is therefore invariant if the magnetic field is tangent to the faces.

A box in which two opposite faces are identified is a model of a torus. The function `χ` can then
increase by a constant `c` from one of these faces to the other, although its gradient is periodic.
Such a gauge transformation changes the helicity by `c` times the magnetic flux along the torus.

The fields `E = -∇φ - ∂A/∂t` and `B` satisfy the balance

`∂(A ⬝ B)/∂t + ∇ ⬝ (φ B + E ⨯ A) = -2 E ⬝ B`.

At a perfectly conducting wall the electric field is normal to the wall and the magnetic field is
tangent. The flux is then zero and the rate of change of the helicity is `-2 ∫ E ⬝ B`. In a plasma
with the resistivity `η` this is `-2 ∫ η J ⬝ B`. In an ideal plasma whose velocity is tangent to the
walls the helicity is constant.

If the magnetic field passes through the faces, the helicity depends on the gauge. The relative
helicity `∫ (A + A') ⬝ (B - B')` compares the field with a reference field `B' = ∇ ⨯ A'` that has
the same normal component on the faces. It is invariant under gauge transformations of both
potentials.

## ii. Key results

- `FluidDynamics.magneticHelicity` : The helicity.
- `FluidDynamics.magneticHelicity_add_grad` : The effect of a gauge transformation.
- `FluidDynamics.magneticHelicity_gauge_invariant` : The helicity of a tangent field is gauge
  invariant.
- `FluidDynamics.magneticHelicity_add_grad_of_increment` : Gauge functions with a period.
- `FluidDynamics.deriv_magneticHelicity` : The helicity balance with the flux through the faces.
- `FluidDynamics.MagnetohydrodynamicFlow.IsResistive.deriv_magneticHelicity` : The decay of the
  helicity due to resistivity.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting.magneticHelicity_eq` : The
  conservation of helicity.
- `FluidDynamics.relativeHelicity_gauge_invariant` : The relative helicity is gauge invariant.

## iii. Table of contents

- A. Helicity and gauge transformations
- B. The helicity balance
- C. Conducting walls
- D. The relative helicity

## iv. References

* L. Woltjer, A theorem on force-free magnetic fields. [ref: woltjer_1958]
* M. A. Berger and G. B. Field, The topological properties of magnetic helicity.
  [ref: berger_field_1984]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space Electromagnetism MeasureTheory Matrix InnerProductSpace

/-!

## A. Helicity and gauge transformations

-/

/-- The helicity `∫ A ⬝ (∇ ⨯ A)` of the magnetic field with the vector potential `A` in the box
with the corners `a` and `b`. -/
noncomputable def magneticHelicity (A : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : ℝ :=
  ∫ y in Set.Icc a b, ⟪A (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ

variable {A A' : Space → EuclideanSpace ℝ (Fin 3)} {χ χ' : Space → ℝ} {a b : Fin 3 → ℝ}

/-- A gauge transformation does not change the magnetic field. -/
lemma curl_add_grad (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ) :
    (∇ ⨯ fun x => A x + ∇ χ x) = ∇ ⨯ A := by
  have h1 := curl_add A (∇ χ) hA ((Space.contDiff_grad (n := 1) hχ).differentiable one_ne_zero)
  rw [curl_of_grad_eq_zero χ hχ, add_zero] at h1
  exact h1

/-- The product of a gradient and a curl is a divergence. -/
lemma div_smul_curl (hA : ContDiff ℝ 2 A) (hχ : Differentiable ℝ χ) (x : Space) :
    (∇ ⬝ fun x => χ x • (∇ ⨯ A) x) x = ⟪∇ χ x, (∇ ⨯ A) x⟫_ℝ := by
  rw [div_fun_smul _ _ hχ ((curl_contDiff (n := 1) _ hA).differentiable one_ne_zero),
    congrFun (div_of_curl_eq_zero A hA) x]
  simp

/-- The integral of the product of a gradient and a curl is the flux of `χ ∇ ⨯ A` through the faces
of the box. -/
lemma integral_inner_grad_curl (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ) (hab : a ≤ b) :
    ∫ y in Set.Icc a b, ⟪∇ χ (pointOfCoord y), (∇ ⨯ A) (pointOfCoord y)⟫_ℝ =
      boxFlux (fun x => χ x • (∇ ⨯ A) x) a b := by
  have hv : ContDiff ℝ 1 fun x => χ x • (∇ ⨯ A) x :=
    (hχ.of_le one_le_two).smul (curl_contDiff (n := 1) _ hA)
  rw [← integral_box_div_eq_boxFlux (contDiff_euclidean.mp hv) hab]
  simp only [div_smul_curl hA (hχ.differentiable two_ne_zero)]

/-- A gauge transformation changes the helicity by the flux of `χ B` through the faces. -/
lemma magneticHelicity_add_grad (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ) (hab : a ≤ b) :
    magneticHelicity (fun x => A x + ∇ χ x) a b =
      magneticHelicity A a b + boxFlux (fun x => χ x • (∇ ⨯ A) x) a b := by
  have hB := (curl_contDiff (n := 1) _ hA).continuous
  rw [← integral_inner_grad_curl hA hχ hab, magneticHelicity, magneticHelicity,
    ← integral_add (integrableOn_box (hA.continuous.inner hB) a b)
      (integrableOn_box ((Space.contDiff_grad (n := 1) hχ).continuous.inner hB) a b),
    curl_add_grad (hA.differentiable two_ne_zero) hχ]
  simp only [inner_add_left]

/-- The flux of a field that is tangent to the faces of the box is zero. -/
lemma boxFlux_eq_zero {v : Space → EuclideanSpace ℝ (Fin 3)} (hab : a ≤ b)
    (hv : IsTangentToBox v a b) : boxFlux v a b = 0 := by
  have key (i : Fin 3) (c : ℝ) (hc : c ∈ Set.Icc (a i) (b i)) (z : Fin 2 → ℝ)
      (hz : z ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
      (i.insertNth c z : Fin 3 → ℝ) ∈ Set.Icc a b := by
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> refine i.succAboveCases ?_ (fun k => ?_) j
    · simpa using hc.1
    · simpa using hz.1 k
    · simpa using hc.2
    · simpa using hz.2 k
  rw [boxFlux]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun z hz => ?_,
    setIntegral_congr_fun (g := fun _ => 0) (s := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
      (f := fun z => v (pointOfCoord (i.insertNth (a i) z)) i) measurableSet_Icc fun z hz => ?_]
  · simp
  · have h1 := (hv i _ (key i (a i) ⟨le_rfl, hab i⟩ z hz)).1
    rwa [Fin.update_insertNth] at h1
  · have h1 := (hv i _ (key i (a i) ⟨le_rfl, hab i⟩ z hz)).2
    rwa [Fin.update_insertNth] at h1

/-- The helicity of a magnetic field that is tangent to the faces is gauge invariant. -/
lemma magneticHelicity_gauge_invariant (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ) (hab : a ≤ b)
    (hB : IsTangentToBox (∇ ⨯ A) a b) :
    magneticHelicity (fun x => A x + ∇ χ x) a b = magneticHelicity A a b := by
  rw [magneticHelicity_add_grad hA hχ hab, boxFlux_eq_zero hab (hB.smul χ), add_zero]

/-- Two opposite faces in the direction `j` are identified and the magnetic field is tangent to the
other faces. A gauge function that increases by `c` from one of the two faces to the other changes
the helicity by `c` times the magnetic flux through the face. -/
lemma magneticHelicity_add_grad_of_increment (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ)
    (hab : a ≤ b) (j : Fin 3) (c : ℝ)
    (hB : ∀ i ≠ j, ∀ z ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (∇ ⨯ A) (pointOfCoord (i.insertNth (a i) z)) i = 0 ∧
        (∇ ⨯ A) (pointOfCoord (i.insertNth (b i) z)) i = 0)
    (hBj : ∀ z ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      (∇ ⨯ A) (pointOfCoord (j.insertNth (b j) z)) j =
        (∇ ⨯ A) (pointOfCoord (j.insertNth (a j) z)) j)
    (hχj : ∀ z ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      χ (pointOfCoord (j.insertNth (b j) z)) = χ (pointOfCoord (j.insertNth (a j) z)) + c) :
    magneticHelicity (fun x => A x + ∇ χ x) a b = magneticHelicity A a b +
      c * ∫ z in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        (∇ ⨯ A) (pointOfCoord (j.insertNth (a j) z)) j := by
  rw [magneticHelicity_add_grad hA hχ hab, boxFlux, Finset.sum_eq_single j]
  · congr 1
    have hc (f : Space → ℝ) (hf : Continuous f) : IntegrableOn
        (fun z : Fin 2 → ℝ => f (pointOfCoord (j.insertNth (a j) z)))
          (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) := by
      refine (hf.comp ((contDiff_pointOfCoord (k := 0)).continuous.comp
        ?_)).continuousOn.integrableOn_compact isCompact_Icc
      exact Continuous.finInsertNth j continuous_const continuous_id
    have hBc : Continuous fun x => (∇ ⨯ A) x j :=
      (contDiff_euclidean.mp (curl_contDiff (n := 1) _ hA) j).continuous
    have h1 : ∫ z in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        (χ (pointOfCoord (j.insertNth (b j) z)) •
          (∇ ⨯ A) (pointOfCoord (j.insertNth (b j) z))) j =
        ∫ z in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          (χ (pointOfCoord (j.insertNth (a j) z)) *
              (∇ ⨯ A) (pointOfCoord (j.insertNth (a j) z)) j +
            c * (∇ ⨯ A) (pointOfCoord (j.insertNth (a j) z)) j) :=
      setIntegral_congr_fun measurableSet_Icc fun z hz => by
        simp only [PiLp.smul_apply, smul_eq_mul, hBj z hz, hχj z hz, add_mul]
    rw [h1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [integral_add (hc (fun x => χ x * (∇ ⨯ A) x j) (hχ.continuous.mul hBc))
      ((hc _ hBc).const_mul c), add_sub_cancel_left, integral_const_mul]
  · intro i _ hij
    rw [sub_eq_zero]
    refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
    simp [(hB i hij z hz).1, (hB i hij z hz).2]
  · simp

/-!

## B. The helicity balance

-/

section

variable {φ : Time → Space → ℝ} {A : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-- The local balance of the helicity. -/
lemma deriv_inner_vectorPotential_magneticField (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => ⟪A t x, magneticFieldOfPotential A t x⟫_ℝ) t =
      (∇ ⬝ fun x => -(φ t x • magneticFieldOfPotential A t x +
        electricFieldOfPotentials φ A t x ⨯ₑ₃ A t x)) x -
          2 * ⟪electricFieldOfPotentials φ A t x, magneticFieldOfPotential A t x⟫_ℝ := by
  set B : Space → EuclideanSpace ℝ (Fin 3) := magneticFieldOfPotential A t with hB
  set E : Space → EuclideanSpace ℝ (Fin 3) := electricFieldOfPotentials φ A t with hE
  set D : Space → EuclideanSpace ℝ (Fin 3) := fun x => ∂ₜ (fun t => A t x) t with hD
  have hAt : ContDiff ℝ 2 (A t) := contDiff_fixedTime hA t
  have hφt : ContDiff ℝ 2 (φ t) := contDiff_fixedTime hφ t
  have dD : Differentiable ℝ D := time_deriv_differentiable_space hA t
  have dB : Differentiable ℝ B := (curl_contDiff (n := 1) _ hAt).differentiable one_ne_zero
  have dg : Differentiable ℝ (∇ (φ t)) :=
    (Space.contDiff_grad (n := 1) hφt).differentiable one_ne_zero
  have dE : Differentiable ℝ E := dg.neg.sub dD
  have dA : Differentiable ℝ (A t) := hAt.differentiable two_ne_zero
  have dφ : Differentiable ℝ (φ t) := hφt.differentiable two_ne_zero
  have hcurlE : (∇ ⨯ E) x = -(∇ ⨯ D) x := by
    have h1 : E = (-1 : ℝ) • ∇ (φ t) + (-1 : ℝ) • D := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, neg_one_smul, neg_one_smul, ← sub_eq_add_neg]
      rfl
    rw [h1, curl_add _ _ (dg.const_smul _) (dD.const_smul _), curl_smul _ _ dg, curl_smul _ _ dD,
      curl_of_grad_eq_zero _ hφt]
    simp
  have htime : ∂ₜ (fun t => ⟪A t x, magneticFieldOfPotential A t x⟫_ℝ) t =
      ⟪A t x, (∇ ⨯ D) x⟫_ℝ + ⟪D x, B x⟫_ℝ := by
    have h1 : DifferentiableAt ℝ (fun t => A t x) t :=
      (hA.differentiable two_ne_zero).comp (by fun_prop : Differentiable ℝ fun t : Time => (t, x)) t
    have h2 := curl_differentiable_time A hA x t
    rw [← time_deriv_curl_commute A t x hA, Time.deriv_eq, Time.deriv_eq]
    refine (congrArg (fun L => L (1 : Time)) (h1.hasFDerivAt.inner ℝ
      h2.hasFDerivAt).fderiv).trans ?_
    simp [hD, hB, Time.deriv_eq, magneticFieldOfPotential]
  have hdiv : (∇ ⬝ fun x => -(φ t x • B x + E x ⨯ₑ₃ A t x)) x =
      -(⟪∇ (φ t) x, B x⟫_ℝ + (⟪A t x, (∇ ⨯ E) x⟫_ℝ - ⟪E x, B x⟫_ℝ)) := by
    have h1 : (fun x => -(φ t x • B x + E x ⨯ₑ₃ A t x)) =
        (-1 : ℝ) • ((fun x => φ t x • B x) + fun x => E x ⨯ₑ₃ A t x) := by
      funext x
      exact (neg_one_smul ℝ _).symm
    have d1 : Differentiable ℝ fun x => φ t x • B x := dφ.smul dB
    have d2 : Differentiable ℝ fun x => E x ⨯ₑ₃ A t x := differentiable_fun_cross dE dA
    rw [h1, div_smul _ _ (d1.add d2), div_add _ _ d1 d2]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, neg_one_mul]
    rw [div_cross _ _ dE dA]
    exact congrArg (fun r => -(r + _)) (div_smul_curl hAt dφ x)
  rw [htime, hdiv, hcurlE, inner_neg_right]
  have hEx : E x = -(∇ (φ t) x) - D x := rfl
  rw [hEx, inner_sub_left, inner_neg_left]
  ring

/-- The rate of change of the helicity is the flux of `-(φ B + E ⨯ A)` through the faces of the box
minus twice the integral of `E ⬝ B`. -/
lemma deriv_magneticHelicity (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A) (hab : a ≤ b)
    (t : Time) :
    ∂ₜ (fun t => magneticHelicity (A t) a b) t =
      boxFlux (fun x => -(φ t x • magneticFieldOfPotential A t x +
        electricFieldOfPotentials φ A t x ⨯ₑ₃ A t x)) a b -
          2 * ∫ y in Set.Icc a b, ⟪electricFieldOfPotentials φ A t (pointOfCoord y),
            magneticFieldOfPotential A t (pointOfCoord y)⟫_ℝ := by
  have hAt : ContDiff ℝ 2 (A t) := contDiff_fixedTime hA t
  have hφt : ContDiff ℝ 2 (φ t) := contDiff_fixedTime hφ t
  have cB : ContDiff ℝ 1 (magneticFieldOfPotential A t) := curl_contDiff (n := 1) _ hAt
  have cE : ContDiff ℝ 1 (electricFieldOfPotentials φ A t) :=
    (Space.contDiff_grad (n := 1) hφt).neg.sub
      (contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 1) hA) t)
  have hv : ContDiff ℝ 1 fun x => -(φ t x • magneticFieldOfPotential A t x +
      electricFieldOfPotentials φ A t x ⨯ₑ₃ A t x) :=
    (((hφt.of_le one_le_two).smul cB).add
      (contDiff_fun_cross cE (hAt.of_le one_le_two))).neg
  have hw : ContDiff ℝ 1 ↿(fun t x => ⟪A t x, magneticFieldOfPotential A t x⟫_ℝ) :=
    (hA.of_le one_le_two).inner ℝ (contDiff_uncurry_space_curl (n := 1) hA)
  have h1 := deriv_integral_box_of_balance hw (contDiff_euclidean.mp hv)
    (s := fun x => -(2 * ⟪electricFieldOfPotentials φ A t x, magneticFieldOfPotential A t x⟫_ℝ))
    (continuous_const.mul (cE.continuous.inner cB.continuous)).neg
    (fun x => by rw [deriv_inner_vectorPotential_magneticField hφ hA t x, sub_eq_add_neg]) hab
  rw [integral_neg, integral_const_mul, ← sub_eq_add_neg] at h1
  exact h1

/-!

## C. Conducting walls

-/

/-- The vector field is normal to the faces of the box. The electric field has this property at
perfectly conducting walls. -/
def IsNormalToBox (v : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Set.Icc a b, ∀ j ≠ i, v (pointOfCoord (Function.update y i (a i))) j = 0 ∧
    v (pointOfCoord (Function.update y i (b i))) j = 0

/-- The cross product of a vector along the axis `i` with another vector has no component along that
axis. -/
private lemma cross_apply_eq_zero_of_normal {v w : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (hv : ∀ j ≠ i, v j = 0) : (v ⨯ₑ₃ w) i = 0 := by
  fin_cases i
  · exact (cross_apply_zero _ _).trans (by rw [hv 1 (by decide), hv 2 (by decide)]; ring)
  · exact (cross_apply_one _ _).trans (by rw [hv 0 (by decide), hv 2 (by decide)]; ring)
  · exact (cross_apply_two _ _).trans (by rw [hv 0 (by decide), hv 1 (by decide)]; ring)

/-- The cross product of two vectors that are perpendicular to the axis `i` has only a component
along that axis. -/
private lemma cross_apply_eq_zero_of_tangent {v w : EuclideanSpace ℝ (Fin 3)} {i j : Fin 3}
    (hv : v i = 0) (hw : w i = 0) (hj : j ≠ i) : (v ⨯ₑ₃ w) j = 0 := by
  have h0 : (v ⨯ₑ₃ w) 0 = v 1 * w 2 - v 2 * w 1 := cross_apply_zero v w
  have h1 : (v ⨯ₑ₃ w) 1 = v 2 * w 0 - v 0 * w 2 := cross_apply_one v w
  have h2 : (v ⨯ₑ₃ w) 2 = v 0 * w 1 - v 1 * w 0 := cross_apply_two v w
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hj
    | exact h0.trans (by simp_all)
    | exact h1.trans (by simp_all)
    | exact h2.trans (by simp_all)

/-- The cross product with a vector field normal to the faces is tangent. -/
lemma IsNormalToBox.cross {v : Space → EuclideanSpace ℝ (Fin 3)} (hv : IsNormalToBox v a b)
    (w : Space → EuclideanSpace ℝ (Fin 3)) : IsTangentToBox (fun x => v x ⨯ₑ₃ w x) a b :=
  fun i y hy => ⟨cross_apply_eq_zero_of_normal fun j hj => (hv i y hy j hj).1,
    cross_apply_eq_zero_of_normal fun j hj => (hv i y hy j hj).2⟩

/-- The cross product of two fields tangent to the faces is normal. -/
lemma isNormalToBox_cross {v w : Space → EuclideanSpace ℝ (Fin 3)} (hv : IsTangentToBox v a b)
    (hw : IsTangentToBox w a b) : IsNormalToBox (fun x => v x ⨯ₑ₃ w x) a b :=
  fun i y hy _ hj => ⟨cross_apply_eq_zero_of_tangent (hv i y hy).1 (hw i y hy).1 hj,
    cross_apply_eq_zero_of_tangent (hv i y hy).2 (hw i y hy).2 hj⟩

/-- The helicity balance in a box with perfectly conducting walls. -/
lemma deriv_magneticHelicity_of_conducting_walls (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hab : a ≤ b) (t : Time) (hE : IsNormalToBox (electricFieldOfPotentials φ A t) a b)
    (hB : IsTangentToBox (magneticFieldOfPotential A t) a b) :
    ∂ₜ (fun t => magneticHelicity (A t) a b) t =
      -2 * ∫ y in Set.Icc a b, ⟪electricFieldOfPotentials φ A t (pointOfCoord y),
        magneticFieldOfPotential A t (pointOfCoord y)⟫_ℝ := by
  have h1 : IsTangentToBox (fun x => -(φ t x • magneticFieldOfPotential A t x +
      electricFieldOfPotentials φ A t x ⨯ₑ₃ A t x)) a b := fun i y hy => by
    have h2 := (hB.smul (φ t)) i y hy
    have h3 := (hE.cross (A t)) i y hy
    simp only [PiLp.neg_apply, PiLp.add_apply, h2.1, h2.2, h3.1, h3.2, add_zero, neg_zero,
      and_self]
  rw [deriv_magneticHelicity hφ hA hab t, boxFlux_eq_zero hab h1, zero_sub, neg_mul]

variable {𝓕 : FreeSpace} {γ η : ℝ} {M : MagnetohydrodynamicFlow}

/-- The helicity of a resistive plasma with perfectly conducting walls changes at the rate
`-2 ∫ η J ⬝ B`. -/
lemma MagnetohydrodynamicFlow.IsResistive.deriv_magneticHelicity (h : M.IsResistive 𝓕 γ η)
    (hME : M.electricField = electricFieldOfPotentials φ A)
    (hMB : M.magneticField = magneticFieldOfPotential A)
    (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A) (hab : a ≤ b) (t : Time)
    (hE : IsNormalToBox (electricFieldOfPotentials φ A t) a b)
    (hB : IsTangentToBox (magneticFieldOfPotential A t) a b) :
    ∂ₜ (fun t => magneticHelicity (A t) a b) t =
      -2 * ∫ y in Set.Icc a b,
        η * ⟪M.currentDensity 𝓕 t (pointOfCoord y), magneticFieldOfPotential A t
          (pointOfCoord y)⟫_ℝ := by
  rw [deriv_magneticHelicity_of_conducting_walls hφ hA hab t hE hB]
  congr 2
  funext y
  rw [← hME, ← hMB, eq_sub_of_add_eq (h.ohm t (pointOfCoord y)), inner_sub_left,
      inner_cross_right_self,
    sub_zero, real_inner_smul_left]

/-- The helicity of a perfectly conducting fluid is constant if the velocity and the magnetic field
are tangent to the walls. The fluid fills all of space, and no fluid and no field line crosses the
faces of the box. -/
theorem MagnetohydrodynamicFlow.IsPerfectlyConducting.magneticHelicity_eq
    (h : M.IsPerfectlyConducting) (hME : M.electricField = electricFieldOfPotentials φ A)
    (hMB : M.magneticField = magneticFieldOfPotential A)
    (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A) (hab : a ≤ b)
    (hu : ∀ t, IsTangentToBox (M.velocity t) a b)
    (hB : ∀ t, IsTangentToBox (magneticFieldOfPotential A t) a b) (t t' : Time) :
    magneticHelicity (A t) a b = magneticHelicity (A t') a b := by
  have hw : ContDiff ℝ 1 ↿(fun t x => ⟪A t x, magneticFieldOfPotential A t x⟫_ℝ) :=
    (hA.of_le one_le_two).inner ℝ (contDiff_uncurry_space_curl (n := 1) hA)
  refine Time.eq_of_deriv_eq_zero (deriv_integral_box hw a b).1 (fun t => ?_) t t'
  have hohm (x : Space) : electricFieldOfPotentials φ A t x =
      -(M.velocity t x ⨯ₑ₃ magneticFieldOfPotential A t x) := by
    rw [← hME, ← hMB]
    exact eq_neg_of_add_eq_zero_left (h.ohm t x)
  have hE : IsNormalToBox (electricFieldOfPotentials φ A t) a b := fun i y hy j hj => by
    have h1 := isNormalToBox_cross (hu t) (hB t) i y hy j hj
    rw [hohm, hohm, PiLp.neg_apply, PiLp.neg_apply, h1.1, h1.2]
    simp
  refine (deriv_magneticHelicity_of_conducting_walls hφ hA hab t hE (hB t)).trans ?_
  simp only [hohm, inner_neg_left, inner_cross_right_self, neg_zero, integral_zero, mul_zero]

end

/-!

## D. The relative helicity

-/

/-- The relative helicity `∫ (A + A') ⬝ (∇ ⨯ A - ∇ ⨯ A')` of the fields with the vector potentials
`A` and `A'`. -/
noncomputable def relativeHelicity (A A' : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) :
    ℝ := ∫ y in Set.Icc a b, ⟪A (pointOfCoord y) + A' (pointOfCoord y),
      (∇ ⨯ A) (pointOfCoord y) - (∇ ⨯ A') (pointOfCoord y)⟫_ℝ

/-- The relative helicity is the difference of the helicities plus the flux of `A ⨯ A'` through the
faces. -/
lemma relativeHelicity_eq (hA : ContDiff ℝ 2 A) (hA' : ContDiff ℝ 2 A') (hab : a ≤ b) :
    relativeHelicity A A' a b = magneticHelicity A a b - magneticHelicity A' a b +
      boxFlux (fun x => A x ⨯ₑ₃ A' x) a b := by
  have hB := (curl_contDiff (n := 1) _ hA).continuous
  have hB' := (curl_contDiff (n := 1) _ hA').continuous
  rw [← integral_box_div_eq_boxFlux (contDiff_euclidean.mp
    ((contDiff_fun_cross hA hA').of_le one_le_two)) hab, magneticHelicity, magneticHelicity,
    ← integral_sub (integrableOn_box (hA.continuous.inner hB) a b)
      (integrableOn_box (hA'.continuous.inner hB') a b), relativeHelicity]
  simp only [div_cross _ _ (hA.differentiable two_ne_zero) (hA'.differentiable two_ne_zero)]
  refine Eq.trans ?_ (integral_add ((integrableOn_box (hA.continuous.inner hB) a b).sub
    (integrableOn_box (hA'.continuous.inner hB') a b))
      (integrableOn_box ((hA'.continuous.inner hB).sub (hA.continuous.inner hB')) a b))
  congr 1
  funext y
  rw [inner_sub_right, inner_add_left, inner_add_left]
  ring

/-- If the two magnetic fields have the same normal component on the faces, the relative helicity is
invariant under gauge transformations of both potentials. -/
lemma relativeHelicity_gauge_invariant (hA : ContDiff ℝ 2 A) (hA' : ContDiff ℝ 2 A')
    (hχ : ContDiff ℝ 2 χ) (hχ' : ContDiff ℝ 2 χ') (hab : a ≤ b)
    (hB : IsTangentToBox (fun x => (∇ ⨯ A) x - (∇ ⨯ A') x) a b) :
    relativeHelicity (fun x => A x + ∇ χ x) (fun x => A' x + ∇ χ' x) a b =
      relativeHelicity A A' a b := by
  have dA := hA.differentiable two_ne_zero
  have dA' := hA'.differentiable two_ne_zero
  have hB0 := (curl_contDiff (n := 1) _ hA).continuous
  have hB0' := (curl_contDiff (n := 1) _ hA').continuous
  have hcurl : (∇ ⨯ fun x => A x - A' x) = fun x => (∇ ⨯ A) x - (∇ ⨯ A') x := curl_sub A A' dA dA'
  have hgrad (x : Space) : ∇ (fun x => χ x + χ' x) x = ∇ χ x + ∇ χ' x :=
    congrFun (grad_add χ χ' (hχ.differentiable two_ne_zero) (hχ'.differentiable two_ne_zero)) x
  have h1 := integral_inner_grad_curl (hA.sub hA') (hχ.add hχ') hab
  rw [hcurl, boxFlux_eq_zero hab (hB.smul _)] at h1
  rw [← add_zero (relativeHelicity A A' a b), ← h1, relativeHelicity, relativeHelicity,
    curl_add_grad dA hχ, curl_add_grad dA' hχ']
  refine Eq.trans ?_ (integral_add
    (integrableOn_box ((hA.continuous.add hA'.continuous).inner (hB0.sub hB0')) a b)
      (integrableOn_box ((Space.contDiff_grad (n := 1) (hχ.add hχ')).continuous.inner
        (hB0.sub hB0')) a b))
  congr 1
  funext y
  rw [hgrad, ← inner_add_left]
  congr 1
  abel

end FluidDynamics
