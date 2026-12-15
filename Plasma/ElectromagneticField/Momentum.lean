/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.ElectromagneticField.Energy
/-!

# The momentum of the electromagnetic field

## i. Overview

The electromagnetic field has the momentum density `ε₀ E ⨯ B`. The Lorentz force
`ρ E + J ⨯ B` on the charges per unit volume is the divergence of the Maxwell stress tensor
`ε₀ (E E - |E|² / 2) + (B B - |B|² / 2) / μ₀` minus the rate of change of the momentum density. The
sum of the momentum of the particles and the field is therefore conserved.

Conservation of charge also follows from Maxwell's equations alone, as the divergence of Ampère's
law with the displacement current.

## ii. Key results

- `Plasma.IsMaxwellEvolution.charge_conservation` : The conservation of charge from Ampère's law and
  Gauss's law.
- `Plasma.maxwellStress` : The Maxwell stress tensor.
- `Plasma.IsMaxwellEvolution.momentum_balance` : The balance of momentum of the field.

## iii. Table of contents

- A. Conservation of charge
- B. The Maxwell stress tensor
- C. The balance of momentum

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on conservation laws. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity}
  {ρ : Time → Space → ℝ}

/-!

## A. Conservation of charge

-/

/-- Ampère's law with the displacement current and Gauss's law imply the conservation of charge. -/
lemma IsMaxwellEvolution.charge_conservation (h : IsMaxwellEvolution 𝓕 E B J)
    (hE : ContDiff ℝ 2 ↿E) (hB : ContDiff ℝ 2 ↿B) (hJ : ∀ t, Differentiable ℝ (J t))
    (hG : ∀ t x, (∇ ⬝ E t) x = ρ t x / 𝓕.ε₀) (t : Time) (x : Space) :
    ∂ₜ (fun t => ρ t x) t + (∇ ⬝ J t) x = 0 := by
  have hμ := 𝓕.μ₀_ne_zero
  have hε := 𝓕.ε₀_ne_zero
  have hBx : ContDiff ℝ 2 (B t) := hB.comp (contDiff_const.prodMk contDiff_id)
  have hcB := (curl_contDiff (n := 1) (B t) hBx).differentiable one_ne_zero
  have hfield : (fun x => ∂ₜ (fun t => E t x) t) =
      (𝓕.μ₀ * 𝓕.ε₀)⁻¹ • (∇ ⨯ B t) + (-𝓕.ε₀⁻¹) • J t := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h.ampere, smul_add, smul_smul, smul_smul,
      smul_smul]
    have h1 : (𝓕.μ₀ * 𝓕.ε₀)⁻¹ * 𝓕.μ₀ = 𝓕.ε₀⁻¹ := by field_simp
    rw [h1, inv_mul_cancel₀ hε, one_smul, neg_smul]
    abel
  have hρ : (fun t => ρ t x) = fun t => 𝓕.ε₀ * (∇ ⬝ E t) x := by
    funext t
    rw [hG, mul_div_cancel₀ _ hε]
  have hd : ∂ₜ (fun t => (∇ ⬝ E t) x) t = -𝓕.ε₀⁻¹ * (∇ ⬝ J t) x := by
    rw [time_deriv_div_commute E hE, hfield, div_add _ _ (hcB.const_smul _)
      ((hJ t).const_smul _), div_smul _ _ hcB, div_smul _ _ (hJ t), div_of_curl_eq_zero _ hBx]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  rw [hρ, Time.deriv_eq, fderiv_const_mul (div_differentiable_time E hE x t), _root_.smul_apply,
    ← Time.deriv_eq, hd, smul_eq_mul]
  field_simp
  ring

/-!

## B. The Maxwell stress tensor

-/

/-- The tensor `v v - |v|² / 2` formed with a vector `v`. -/
noncomputable def tensionTensor (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v i * v j - if i = j then ⟪v, v⟫_ℝ / 2 else 0

/-- The Maxwell stress tensor `ε₀ (E E - |E|² / 2) + (B B - |B|² / 2) / μ₀`. -/
noncomputable def maxwellStress (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField) (t : Time)
    (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  𝓕.ε₀ • tensionTensor (E t x) + 𝓕.μ₀⁻¹ • tensionTensor (B t x)

/-- The Maxwell stress tensor is symmetric. -/
lemma maxwellStress_transpose (t : Time) (x : Space) :
    (maxwellStress 𝓕 E B t x).transpose = maxwellStress 𝓕 E B t x := by
  ext i j
  simp only [maxwellStress, tensionTensor, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, eq_comm (a := j), mul_comm (E t x j), mul_comm (B t x j)]

/-- The trace of the Maxwell stress tensor is minus the energy density of the field. -/
lemma trace_maxwellStress (t : Time) (x : Space) :
    (maxwellStress 𝓕 E B t x).trace = -fieldEnergyDensity 𝓕 E B t x := by
  simp only [maxwellStress, tensionTensor, Matrix.trace_fin_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, ite_true, smul_eq_mul, fieldEnergyDensity, inner_eq_three,
    mul_inv]
  ring

/-- The divergence of the tensor `v v - |v|² / 2` of a vector field is
`v (∇ ⬝ v) + (∇ ⨯ v) ⨯ v`. -/
lemma sum_deriv_tensionTensor {v : Space → EuclideanSpace ℝ (Fin 3)} (hv : Differentiable ℝ v)
    (x : Space) (i : Fin 3) : ∑ j, ∂[j] (fun x => tensionTensor (v x) i j) x =
      v x i * (∇ ⬝ v) x + ((∇ ⨯ v) x ⨯ₑ₃ v x) i := by
  have hvi (i : Fin 3) : DifferentiableAt ℝ (fun x => v x i) x := by fun_prop
  have hoff (i j k : Fin 3) : ∂[k] (fun x => v x i * v x j) x =
      v x i * ∂[k] (fun x => v x j) x + v x j * ∂[k] (fun x => v x i) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul (hvi i) (hvi j)]
    rfl
  have hdiag (i k : Fin 3) : ∂[k] (fun x => v x i * v x i - ⟪v x, v x⟫_ℝ / 2) x =
      2 * v x i * ∂[k] (fun x => v x i) x - (v x 0 * ∂[k] (fun x => v x 0) x +
        v x 1 * ∂[k] (fun x => v x 1) x + v x 2 * ∂[k] (fun x => v x 2) x) := by
    have h := ((hvi i).hasFDerivAt.mul (hvi i).hasFDerivAt).sub
      (((((hvi 0).hasFDerivAt.mul (hvi 0).hasFDerivAt).add
        ((hvi 1).hasFDerivAt.mul (hvi 1).hasFDerivAt)).add
          ((hvi 2).hasFDerivAt.mul (hvi 2).hasFDerivAt)).mul_const 2⁻¹)
    simp only [inner_eq_three, div_eq_mul_inv, Space.deriv_eq]
    refine (congrArg (fun L => L (basis k)) h.fderiv).trans ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, tensionTensor,
    Matrix.of_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, sub_zero, hoff, hdiag, div,
    curl, cross_apply_zero, cross_apply_one, cross_apply_two, Fin.reduceAdd] <;>
  ring

/-!

## C. The balance of momentum

-/

/-- The balance of momentum of the electromagnetic field. The momentum density `ε₀ E ⨯ B` changes by
the divergence of the Maxwell stress and loses the momentum transferred to the charges by the
Lorentz force. -/
lemma IsMaxwellEvolution.momentum_balance (h : IsMaxwellEvolution 𝓕 E B J)
    (hE : Differentiable ℝ ↿E) (hB : Differentiable ℝ ↿B) {t : Time} {x : Space}
    (hG : (∇ ⬝ E t) x = ρ t x / 𝓕.ε₀) (hdB : (∇ ⬝ B t) x = 0) (i : Fin 3) :
    ∂ₜ (fun t => 𝓕.ε₀ * (E t x ⨯ₑ₃ B t x) i) t =
      ∑ j, ∂[j] (fun x => maxwellStress 𝓕 E B t x i j) x -
        (ρ t x * E t x i + (J t x ⨯ₑ₃ B t x) i) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hε := 𝓕.ε₀_ne_zero
  have hEt : Differentiable ℝ fun t => E t x :=
    hE.comp (differentiable_id.prodMk (differentiable_const x))
  have hBt : Differentiable ℝ fun t => B t x :=
    hB.comp (differentiable_id.prodMk (differentiable_const x))
  have hEx : Differentiable ℝ (E t) := hE.comp ((differentiable_const t).prodMk differentiable_id)
  have hBx : Differentiable ℝ (B t) := hB.comp ((differentiable_const t).prodMk differentiable_id)
  have hEi (i : Fin 3) : DifferentiableAt ℝ (fun t => E t x i) t := by fun_prop
  have hBi (i : Fin 3) : DifferentiableAt ℝ (fun t => B t x i) t := by fun_prop
  have hcross (a b : Fin 3) : ∂ₜ (fun t => 𝓕.ε₀ * (E t x a * B t x b - E t x b * B t x a)) t =
      𝓕.ε₀ * (E t x a * ∂ₜ (fun t => B t x) t b + B t x b * ∂ₜ (fun t => E t x) t a -
        (E t x b * ∂ₜ (fun t => B t x) t a + B t x a * ∂ₜ (fun t => E t x) t b)) := by
    have hd := ((((hEi a).hasFDerivAt.mul (hBi b).hasFDerivAt).sub
      ((hEi b).hasFDerivAt.mul (hBi a).hasFDerivAt)).const_mul 𝓕.ε₀).fderiv
    rw [Time.deriv_eq]
    refine (congrArg (fun L => L 1) hd).trans ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      ← Time.deriv_eq, Time.deriv_euclid hEt, Time.deriv_euclid hBt]
  have hT (j : Fin 3) : ∂[j] (fun x => maxwellStress 𝓕 E B t x i j) x =
      𝓕.ε₀ * ∂[j] (fun x => tensionTensor (E t x) i j) x +
        𝓕.μ₀⁻¹ * ∂[j] (fun x => tensionTensor (B t x) i j) x := by
    have hten {v : Space → EuclideanSpace ℝ (Fin 3)} (hv : Differentiable ℝ v) :
        DifferentiableAt ℝ (fun x => tensionTensor (v x) i j) x := by
      simp only [tensionTensor, Matrix.of_apply, inner_eq_three]
      split_ifs <;> fun_prop
    simp only [maxwellStress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_add ((hten hEx).const_mul _) ((hten hBx).const_mul _),
      fderiv_const_mul (hten hEx), fderiv_const_mul (hten hBx)]
    rfl
  have hFar (i : Fin 3) : ∂ₜ (fun t => B t x) t i = -(∇ ⨯ E t) x i := by rw [h.faraday]; rfl
  have hAmp (i : Fin 3) : 𝓕.ε₀ * ∂ₜ (fun t => E t x) t i =
      𝓕.μ₀⁻¹ * (∇ ⨯ B t) x i - J t x i := by
    rw [h.ampere]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp only [hT, Finset.sum_add_distrib, ← Finset.mul_sum, sum_deriv_tensionTensor hEx,
    sum_deriv_tensionTensor hBx, hG, hdB]
  have hA0 := hAmp 0
  have hA1 := hAmp 1
  have hA2 := hAmp 2
  have hρ : 𝓕.ε₀ * (ρ t x / 𝓕.ε₀) = ρ t x := mul_div_cancel₀ _ hε
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two, hcross, hFar]
  · linear_combination B t x 2 * hA1 - B t x 1 * hA2 - E t x 0 * hρ
  · linear_combination B t x 0 * hA2 - B t x 2 * hA0 - E t x 1 * hρ
  · linear_combination B t x 1 * hA0 - B t x 0 * hA1 - E t x 2 * hρ

end Plasma
