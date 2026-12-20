/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# The viscosity coefficients of a magnetized plasma

The magnetic field reduces the linear viscous stress to a few coefficients.

## i. Overview

The viscous stress in a magnetized plasma is a linear function of the rate of strain. Both are
symmetric matrices with trace zero. If the magnetic field, which has the direction of the third
axis, is the only preferred direction, then this function commutes with the rotations about the
field.

A symmetric matrix `W` with trace zero is described by the real number `W₂₂` and the complex numbers
`W₀₂ + i W₁₂` and `(W₀₀ - W₁₁) / 2 + i W₀₁`. A rotation by the angle `θ` multiplies them by `1`,
`exp(iθ)` and `exp(2iθ)`. These parts have the real dimensions 1, 2 and 2. A linear function that
commutes with all rotations multiplies the three parts by a real number `η₀` and by two complex
numbers `η₁ + i η₃` and `η₂ + i η₄`. There are therefore five real viscosity coefficients.

The power per unit volume that is transferred to heat is the trace of the product of the stress and
the rate of strain. It contains only `η₀`, `η₁` and `η₂`. The coefficients `η₃` and `η₄` are those
of the gyroviscous stress, which transfers no power. The numbering of the coefficients and their
signs differ between authors.

## ii. Key results

- `Plasma.strainEquiv` : The three parts of a symmetric matrix with trace zero.
- `Plasma.strainEquiv_rotateStrain` : The action of a rotation on the parts.
- `Plasma.viscousStress` : The stress with five given coefficients.
- `Plasma.commute_rotateStrain_iff` : The classification of the linear functions.
- `Plasma.viscousStress_injective` : The five coefficients are determined by the function.
- `Plasma.trace_viscousStress_mul` : The power of the viscous stress.

## iii. Table of contents

- A. The parts of the rate of strain
- B. Rotations about the magnetic field
- C. The viscous stress
- D. The power

## iv. References

* S. I. Braginskii, Transport processes in a plasma. [ref: braginskii_1965]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 37, for the stress
  tensor with five viscosity coefficients. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Complex Matrix

/-!

## A. The parts of the rate of strain

-/

/-- The space of symmetric real matrices with trace zero. -/
def strainSpace : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {W | Wᵀ = W ∧ W.trace = 0}
  add_mem' ha hb := ⟨by rw [transpose_add, ha.1, hb.1], by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨transpose_zero, trace_zero _ _⟩
  smul_mem' c W hW := ⟨by rw [transpose_smul, hW.1], by rw [trace_smul, hW.2, smul_zero]⟩

/-- The parts of a matrix of the space `strainSpace` with the angular weights zero, one and two. -/
noncomputable def strainEquiv : strainSpace ≃ₗ[ℝ] ℝ × ℂ × ℂ where
  toFun W := (W.1 2 2, ⟨W.1 0 2, W.1 1 2⟩, ⟨(W.1 0 0 - W.1 1 1) / 2, W.1 0 1⟩)
  map_add' W V := by
    refine Prod.ext rfl (Prod.ext rfl (Complex.ext ?_ rfl))
    simp only [Submodule.coe_add, Matrix.add_apply, Prod.snd_add, Complex.add_re]
    ring
  map_smul' c W := by
    refine Prod.ext rfl (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)) <;> simp
    ring
  invFun x := ⟨!![x.2.2.re - x.1 / 2, x.2.2.im, x.2.1.re; x.2.2.im, -x.2.2.re - x.1 / 2, x.2.1.im;
    x.2.1.re, x.2.1.im, x.1], by
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · simp [trace_fin_three]
        ring⟩
  left_inv W := by
    have hs (i j : Fin 3) : W.1 j i = W.1 i j := congrFun (congrFun W.2.1 i) j
    have ht : W.1 0 0 + W.1 1 1 + W.1 2 2 = 0 := by
      rw [← trace_fin_three]
      exact W.2.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hs 0 1, hs 0 2, hs 1 2] <;> linarith
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl (Complex.ext ?_ rfl))
    simp

/-!

## B. Rotations about the magnetic field

-/

/-- The rotation by the angle `θ` about the third axis. -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The rate of strain in a frame that is rotated by the angle `θ` about the magnetic field. -/
noncomputable def rotateStrain (θ : ℝ) (W : strainSpace) : strainSpace :=
  ⟨rotationMatrix θ * W.1 * (rotationMatrix θ)ᵀ, by
    constructor
    · rw [transpose_mul, transpose_mul, transpose_transpose, W.2.1, Matrix.mul_assoc]
    · have h : (rotationMatrix θ)ᵀ * rotationMatrix θ = 1 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationMatrix, Matrix.mul_apply,
          Fin.sum_univ_three] <;> nlinarith
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]
      exact W.2.2⟩

/-- A rotation multiplies the parts of the rate of strain by the factors `1`, `exp(iθ)` and
`exp(2iθ)`. -/
lemma strainEquiv_rotateStrain (θ : ℝ) (W : strainSpace) :
    strainEquiv (rotateStrain θ W) = ((strainEquiv W).1, exp (θ * I) * (strainEquiv W).2.1,
      exp (2 * θ * I) * (strainEquiv W).2.2) := by
  have hs (i j : Fin 3) : W.1 j i = W.1 i j := congrFun (congrFun W.2.1 i) j
  have h2 : exp (2 * θ * I) = exp ((2 * θ : ℝ) * I) := by
    push_cast
    rfl
  have entry (i j : Fin 3) : (rotateStrain θ W).1 i j =
      ∑ l, (∑ k, rotationMatrix θ i k * W.1 k l) * rotationMatrix θ j l := rfl
  have h00 : (rotateStrain θ W).1 0 0 = Real.cos θ ^ 2 * W.1 0 0 -
      2 * Real.cos θ * Real.sin θ * W.1 0 1 + Real.sin θ ^ 2 * W.1 1 1 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three, hs 0 1]
    ring
  have h11 : (rotateStrain θ W).1 1 1 = Real.sin θ ^ 2 * W.1 0 0 +
      2 * Real.cos θ * Real.sin θ * W.1 0 1 + Real.cos θ ^ 2 * W.1 1 1 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three, hs 0 1]
    ring
  have h01 : (rotateStrain θ W).1 0 1 = Real.cos θ * Real.sin θ * (W.1 0 0 - W.1 1 1) +
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) * W.1 0 1 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three, hs 0 1]
    ring
  have h02 : (rotateStrain θ W).1 0 2 = Real.cos θ * W.1 0 2 - Real.sin θ * W.1 1 2 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three]
    ring
  have h12 : (rotateStrain θ W).1 1 2 = Real.sin θ * W.1 0 2 + Real.cos θ * W.1 1 2 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three]
  have h22 : (rotateStrain θ W).1 2 2 = W.1 2 2 := by
    rw [entry]
    simp [rotationMatrix, Fin.sum_univ_three]
  rw [h2]
  simp only [strainEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, h00, h11, h01, h02,
    h12, h22]
  refine Prod.ext rfl (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)) <;>
    simp only [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_two_mul',
      Real.sin_two_mul] <;> ring

/-!

## C. The viscous stress

-/

/-- The viscous stress for given viscosity coefficients. The parts of the rate of strain are
multiplied by `η 0`, `η 1 + i η 3` and `η 2 + i η 4`. -/
noncomputable def viscousStress (η : Fin 5 → ℝ) : strainSpace →ₗ[ℝ] strainSpace :=
  strainEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.prodMap (η 0 • LinearMap.id) (LinearMap.prodMap
      (LinearMap.mulLeft ℝ (⟨η 1, η 3⟩ : ℂ)) (LinearMap.mulLeft ℝ (⟨η 2, η 4⟩ : ℂ)))) ∘ₗ
      strainEquiv.toLinearMap

/-- The parts of the viscous stress. -/
lemma strainEquiv_viscousStress (η : Fin 5 → ℝ) (W : strainSpace) :
    strainEquiv (viscousStress η W) = (η 0 * (strainEquiv W).1,
      ⟨η 1, η 3⟩ * (strainEquiv W).2.1, ⟨η 2, η 4⟩ * (strainEquiv W).2.2) := by
  simp [viscousStress]

/-- The viscosity coefficients are determined by the viscous stress. -/
lemma viscousStress_injective : Function.Injective viscousStress := by
  intro η η' h
  have h1 (x : ℝ × ℂ × ℂ) := congrArg strainEquiv (LinearMap.congr_fun h (strainEquiv.symm x))
  have h2 := h1 (1, 1, 1)
  simp only [strainEquiv_viscousStress, LinearEquiv.apply_symm_apply, mul_one, Prod.mk.injEq,
    Complex.mk.injEq] at h2
  obtain ⟨h0, ⟨h1, h3⟩, h2, h4⟩ := h2
  funext i
  fin_cases i <;> assumption

/-- A real linear map of the complex plane that commutes with multiplication by `i` is the
multiplication by a complex number. -/
private lemma eq_mul_of_comm_I (f : ℂ →ₗ[ℝ] ℂ) (hf : ∀ z, f (I * z) = I * f z) (z : ℂ) :
    f z = f 1 * z := by
  have h1 : z = z.re • (1 : ℂ) + z.im • (I * 1) := by
    apply Complex.ext <;> simp
  nth_rw 1 [h1]
  rw [map_add, map_smul, map_smul, hf]
  nth_rw 3 [← re_add_im z]
  simp only [real_smul]
  ring

/-- A linear map of the three parts that commutes with the rotations does not mix the parts. The
rotations by the angles `π` and `π / 2` are sufficient for this. -/
private lemma offDiagonal_eq_zero (T : ℝ × ℂ × ℂ →ₗ[ℝ] ℝ × ℂ × ℂ)
    (hT : ∀ (θ : ℝ) (x : ℝ × ℂ × ℂ), T (x.1, exp (θ * I) * x.2.1, exp (2 * θ * I) * x.2.2) =
      ((T x).1, exp (θ * I) * (T x).2.1, exp (2 * θ * I) * (T x).2.2)) :
    (∀ z, (T (0, z, 0)).1 = 0 ∧ (T (0, z, 0)).2.2 = 0) ∧
      (∀ w, (T (0, 0, w)).1 = 0 ∧ (T (0, 0, w)).2.1 = 0) ∧
        ∀ a, (T (a, 0, 0)).2.1 = 0 ∧ (T (a, 0, 0)).2.2 = 0 := by
  have e1 : exp ((Real.pi : ℝ) * I) = -1 := exp_pi_mul_I
  have e2 : exp (2 * (Real.pi : ℝ) * I) = 1 := exp_two_pi_mul_I
  have e3 : exp ((Real.pi / 2 : ℝ) * I) = I := by
    push_cast
    exact exp_pi_div_two_mul_I
  have e4 : exp (2 * (Real.pi / 2 : ℝ) * I) = -1 := by
    rw [← exp_pi_mul_I]
    push_cast
    ring_nf
  have hself {z : ℂ} (h : z = -z) : z = 0 := self_eq_neg.mp h
  -- The part of weight one.
  have hz (z : ℂ) : (T (0, z, 0)).1 = 0 ∧ (T (0, z, 0)).2.2 = 0 := by
    have h := hT Real.pi (0, z, 0)
    have hn : ((0 : ℝ), exp ((Real.pi : ℝ) * I) * z, exp (2 * (Real.pi : ℝ) * I) * 0) =
        -((0 : ℝ), z, (0 : ℂ)) := by
      rw [e1, e2]
      simp
    rw [hn, map_neg, e1, e2] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.2) h
    simp only [Prod.fst_neg, Prod.snd_neg, one_mul] at h1 h2
    exact ⟨by linarith, hself h2.symm⟩
  -- The part of weight two.
  have hw (w : ℂ) : (T (0, 0, w)).1 = 0 ∧ (T (0, 0, w)).2.1 = 0 := by
    have h := hT Real.pi (0, 0, w)
    have h' := hT (Real.pi / 2) (0, 0, w)
    rw [e1, e2] at h
    rw [e3, e4] at h'
    have hn : ((0 : ℝ), I * (0 : ℂ), -1 * w) = -((0 : ℝ), (0 : ℂ), w) := by simp
    simp only [mul_zero, one_mul] at h
    simp only at h'
    rw [hn, map_neg] at h'
    have h1 := congrArg (fun x => x.2.1) h
    have h2 := congrArg Prod.fst h'
    simp only [neg_mul, one_mul, Prod.fst_neg] at h1 h2
    exact ⟨by linarith, hself h1⟩
  -- The part of weight zero.
  have ha (a : ℝ) : (T (a, 0, 0)).2.1 = 0 ∧ (T (a, 0, 0)).2.2 = 0 := by
    have h := hT Real.pi (a, 0, 0)
    have h' := hT (Real.pi / 2) (a, 0, 0)
    simp only [mul_zero, e1, e2, e3, e4] at h h'
    have h1 := congrArg (fun x => x.2.1) h
    have h2 := congrArg (fun x => x.2.2) h'
    simp only [neg_mul, one_mul] at h1 h2
    exact ⟨hself h1, hself h2⟩
  exact ⟨hz, hw, ha⟩

/-- A linear map of the three parts that commutes with the rotations acts on each part
separately. -/
private lemma exists_coefficients (T : ℝ × ℂ × ℂ →ₗ[ℝ] ℝ × ℂ × ℂ)
    (hT : ∀ (θ : ℝ) (x : ℝ × ℂ × ℂ), T (x.1, exp (θ * I) * x.2.1, exp (2 * θ * I) * x.2.2) =
      ((T x).1, exp (θ * I) * (T x).2.1, exp (2 * θ * I) * (T x).2.2)) :
    ∃ (c₀ : ℝ) (c₁ c₂ : ℂ), ∀ x, T x = (c₀ * x.1, c₁ * x.2.1, c₂ * x.2.2) := by
  have e3 : exp ((Real.pi / 2 : ℝ) * I) = I := by
    push_cast
    exact exp_pi_div_two_mul_I
  have e5 : exp (2 * (Real.pi / 4 : ℝ) * I) = I := by
    refine Eq.trans ?_ e3
    push_cast
    ring_nf
  obtain ⟨hz, hw, ha⟩ := offDiagonal_eq_zero T hT
  set f : ℂ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ ℂ ∘ₗ LinearMap.snd ℝ ℝ (ℂ × ℂ)) ∘ₗ T ∘ₗ
    (LinearMap.inr ℝ ℝ (ℂ × ℂ) ∘ₗ LinearMap.inl ℝ ℂ ℂ) with hf
  set g : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℂ ℂ ∘ₗ LinearMap.snd ℝ ℝ (ℂ × ℂ)) ∘ₗ T ∘ₗ
    (LinearMap.inr ℝ ℝ (ℂ × ℂ) ∘ₗ LinearMap.inr ℝ ℂ ℂ) with hg
  have hf' (z : ℂ) : f z = (T (0, z, 0)).2.1 := rfl
  have hg' (w : ℂ) : g w = (T (0, 0, w)).2.2 := rfl
  have hfI (z : ℂ) : f (I * z) = I * f z := by
    have h := congrArg (fun x => x.2.1) (hT (Real.pi / 2) (0, z, 0))
    simp only [e3, mul_zero] at h
    exact h
  have hgI (w : ℂ) : g (I * w) = I * g w := by
    have h := congrArg (fun x => x.2.2) (hT (Real.pi / 4) (0, 0, w))
    simp only [e5, mul_zero] at h
    exact h
  refine ⟨(T (1, 0, 0)).1, f 1, g 1, fun x => ?_⟩
  have hx : x = x.1 • ((1 : ℝ), (0 : ℂ), (0 : ℂ)) + ((0 : ℝ), x.2.1, (0 : ℂ)) +
      ((0 : ℝ), (0 : ℂ), x.2.2) := by
    ext <;> simp
  nth_rw 1 [hx]
  rw [map_add, map_add, map_smul, ← eq_mul_of_comm_I f hfI, ← eq_mul_of_comm_I g hgI]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [(hz _).1, (hw _).1, mul_comm]
  · simp [(hw _).2, (ha _).1, hf']
  · simp [(hz _).2, (ha _).2, hg']

/-- The linear functions of the rate of strain that commute with the rotations about the magnetic
field are those with five viscosity coefficients. -/
lemma commute_rotateStrain_iff (L : strainSpace →ₗ[ℝ] strainSpace) :
    (∀ θ W, L (rotateStrain θ W) = rotateStrain θ (L W)) ↔ ∃ η, L = viscousStress η := by
  constructor
  · intro h
    obtain ⟨c₀, c₁, c₂, hc⟩ := exists_coefficients
      (strainEquiv.toLinearMap ∘ₗ L ∘ₗ strainEquiv.symm.toLinearMap) fun θ x => by
        have h1 : strainEquiv.symm (x.1, exp (θ * I) * x.2.1, exp (2 * θ * I) * x.2.2) =
            rotateStrain θ (strainEquiv.symm x) := by
          rw [LinearEquiv.symm_apply_eq, strainEquiv_rotateStrain, LinearEquiv.apply_symm_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [h1, h, strainEquiv_rotateStrain]
    refine ⟨![c₀, c₁.re, c₂.re, c₁.im, c₂.im], LinearMap.ext fun W => strainEquiv.injective ?_⟩
    have h2 := hc (strainEquiv W)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h2
    rw [h2, strainEquiv_viscousStress]
    rfl
  · rintro ⟨η, rfl⟩ θ W
    refine strainEquiv.injective ?_
    rw [strainEquiv_viscousStress, strainEquiv_rotateStrain, strainEquiv_rotateStrain,
      strainEquiv_viscousStress]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨mul_left_comm _ _ _, mul_left_comm _ _ _⟩

/-!

## D. The power

-/

/-- The trace of the product of two rates of strain in terms of their parts. -/
lemma trace_mul_eq (V W : strainSpace) : (V.1 * W.1).trace =
    3 / 2 * ((strainEquiv V).1 * (strainEquiv W).1) +
      2 * ((starRingEnd ℂ (strainEquiv V).2.1 * (strainEquiv W).2.1).re +
        (starRingEnd ℂ (strainEquiv V).2.2 * (strainEquiv W).2.2).re) := by
  have hV (i j : Fin 3) : V.1 j i = V.1 i j := congrFun (congrFun V.2.1 i) j
  have hW (i j : Fin 3) : W.1 j i = W.1 i j := congrFun (congrFun W.2.1 i) j
  have hV0 : V.1 2 2 = -(V.1 0 0 + V.1 1 1) := by
    have h := V.2.2
    rw [trace_fin_three] at h
    linarith
  have hW0 : W.1 2 2 = -(W.1 0 0 + W.1 1 1) := by
    have h := W.2.2
    rw [trace_fin_three] at h
    linarith
  rw [trace_fin_three]
  simp [strainEquiv, Matrix.mul_apply, Fin.sum_univ_three, hV 0 1, hV 0 2, hV 1 2, hW 0 1, hW 0 2,
    hW 1 2, hV0, hW0]
  ring

/-- The power of the viscous stress is a sum of squares with the coefficients `η 0`, `η 1` and
`η 2`. The coefficients `η 3` and `η 4` of the gyroviscous stress do not contribute. -/
lemma trace_viscousStress_mul (η : Fin 5 → ℝ) (W : strainSpace) :
    ((viscousStress η W).1 * W.1).trace = 3 / 2 * η 0 * (strainEquiv W).1 ^ 2 +
      2 * η 1 * normSq (strainEquiv W).2.1 + 2 * η 2 * normSq (strainEquiv W).2.2 := by
  rw [trace_mul_eq, strainEquiv_viscousStress]
  simp [normSq_apply]
  ring

end Plasma
