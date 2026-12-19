/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
/-!

# Stability of a burning plasma with two temperatures and ash

The response of the temperatures and the helium content to small perturbations.

## i. Overview

A burning plasma with the constant electron density `n` contains the density `a` of helium ash and
equal densities `(n - 2 a) / 2` of deuterium and tritium, so that the plasma is neutral and the
density of all ions is `n - a`. The electron temperature `T` and the ion temperature `U`, in units
of energy, and the density of the ash obey

`(3/2) n dT/dt = f E R + n ν(T) (U - T) - P(T, a) - (3/2) n T / τ_e`,

`(3/2) d((n - a) U)/dt = (1 - f) E R - n ν(T) (U - T) - (3/2) (n - a) U / τ_i`,

`da/dt = R - a / τ_a`, with the reaction rate `R = (n - 2 a)² S(U) / 4`.

Here `E` is the energy that the alpha particle of one reaction deposits, with the fraction `f` in
the electrons, `S` is the reactivity, `P` the net power density that the electrons lose by
radiation after subtraction of external heating, and `ν` the rate of exchange of energy between
electrons and ions. The ash has its own residence time `τ_a`.

Small perturbations of an equilibrium obey the linear equations with the matrix of partial
derivatives of the rates of change. By the criterion of Routh and Hurwitz all roots of the
characteristic polynomial `z³ + c₂ z² + c₁ z + c₀` have negative real parts exactly if `c₂ > 0`,
`c₀ > 0` and `c₂ c₁ > c₀`.

## ii. Key results

- `Plasma.BurnModel` : The parameters of the model.
- `Plasma.BurnModel.hasDerivAt_rates` : The linear equations at an equilibrium.
- `Plasma.cubic_roots_neg_iff` : The criterion of Routh and Hurwitz for degree three.
- `Plasma.BurnModel.stable_iff` : The criterion for the matrix of the burn.

## iii. Table of contents

- A. The model
- B. The linear equations
- C. The criterion of Routh and Hurwitz

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

/-!

## A. The model

-/

/-- The parameters of a burning plasma with two temperatures and helium ash. -/
structure BurnModel where
  /-- The electron density. -/
  density : ℝ
  /-- The energy that the charged product of one reaction deposits. -/
  energy : ℝ
  /-- The fraction of this energy that the electrons receive. -/
  fraction : ℝ
  /-- The reactivity as a function of the ion temperature. -/
  reactivity : ℝ → ℝ
  /-- The rate of the exchange of energy as a function of the electron temperature. -/
  exchange : ℝ → ℝ
  /-- The net loss of power from the electrons by radiation, less the external heating, as a
  function of the electron temperature and the density of the ash. -/
  loss : ℝ → ℝ → ℝ
  /-- The energy confinement time of the electrons. -/
  electronTime : ℝ
  /-- The energy confinement time of the ions. -/
  ionTime : ℝ
  /-- The residence time of the ash. -/
  ashTime : ℝ

namespace BurnModel

variable (M : BurnModel)

/-- The number `(n - 2 a)² S(U) / 4` of reactions per unit volume and time. -/
noncomputable def reactionRate (U a : ℝ) : ℝ := (M.density - 2 * a) ^ 2 / 4 * M.reactivity U

/-- The rate of change of the density of the ash. -/
noncomputable def ashRate (U a : ℝ) : ℝ := M.reactionRate U a - a / M.ashTime

/-- The rate of change of the electron temperature. -/
noncomputable def electronRate (T U a : ℝ) : ℝ :=
  2 / (3 * M.density) * (M.fraction * M.energy * M.reactionRate U a +
    M.density * M.exchange T * (U - T) - M.loss T a) - T / M.electronTime

/-- The heating power density of the ions by the fusion products and by the electrons. -/
noncomputable def ionHeating (T U a : ℝ) : ℝ :=
  (1 - M.fraction) * M.energy * M.reactionRate U a - M.density * M.exchange T * (U - T)

/-- The rate of change of the ion temperature. The last term is due to the change of the ion
density `n - a`. -/
noncomputable def ionRate (T U a : ℝ) : ℝ :=
  2 / (3 * (M.density - a)) * M.ionHeating T U a - U / M.ionTime +
    U / (M.density - a) * M.ashRate U a

/-- The rates of change of the temperatures describe the balance of the energy content of the
ions `(3/2) (n - a) U`. -/
lemma hasDerivAt_ion_energy {T U a : ℝ → ℝ} {t : ℝ} (hn : M.density - a t ≠ 0)
    (hU : HasDerivAt U (M.ionRate (T t) (U t) (a t)) t)
    (ha : HasDerivAt a (M.ashRate (U t) (a t)) t) :
    HasDerivAt (fun t => 3 / 2 * ((M.density - a t) * U t))
      (M.ionHeating (T t) (U t) (a t) - 3 / 2 * ((M.density - a t) * U t) / M.ionTime) t := by
  refine (((ha.const_sub M.density).fun_mul hU).const_mul (3 / 2 : ℝ)).congr_deriv ?_
  rw [ionRate]
  field_simp
  ring

/-!

## B. The linear equations

-/

/-- The matrix of the partial derivatives of the rates of change of the electron temperature, the
ion temperature and the density of the ash at an equilibrium, where `S'` and `ν'` are the
derivatives of the reactivity and the exchange rate, and `P₁` and `P₂` are the partial derivatives
of the power loss. -/
noncomputable def matrix (T U a S' ν' P₁ P₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let n := M.density
  let rU := (n - 2 * a) ^ 2 / 4 * S'
  let ra := -((n - 2 * a) * M.reactivity U)
  let h := (1 - M.fraction) * M.energy
  !![2 / (3 * n) * (n * ν' * (U - T) - n * M.exchange T - P₁) - 1 / M.electronTime,
      2 / (3 * n) * (M.fraction * M.energy * rU + n * M.exchange T),
      2 / (3 * n) * (M.fraction * M.energy * ra - P₂);
    2 / (3 * (n - a)) * (n * M.exchange T - n * ν' * (U - T)),
      2 / (3 * (n - a)) * (h * rU - n * M.exchange T) - 1 / M.ionTime + U / (n - a) * rU,
      2 / (3 * (n - a)) * (h * ra + M.ionHeating T U a / (n - a)) +
        U / (n - a) * (ra - 1 / M.ashTime);
    0, rU, ra - 1 / M.ashTime]

variable {M} {T U a : ℝ → ℝ} {s T' U' a' S' ν' : ℝ} {P' : ℝ × ℝ →L[ℝ] ℝ}

/-- The derivative of the reaction rate along a curve. -/
private lemma hasDerivAt_reactionRate (hS : HasDerivAt M.reactivity S' (U s))
    (hU : HasDerivAt U U' s) (ha : HasDerivAt a a' s) :
    HasDerivAt (fun s => M.reactionRate (U s) (a s)) ((M.density - 2 * a s) ^ 2 / 4 * S' * U' +
      -((M.density - 2 * a s) * M.reactivity (U s)) * a') s := by
  refine ((((ha.const_mul 2).const_sub M.density).fun_pow 2 |>.div_const 4).fun_mul
    (hS.comp s hU)).congr_deriv ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The derivatives of the rates of change along a curve through an equilibrium are given by the
matrix of partial derivatives. -/
lemma hasDerivAt_rates (hna : M.density - a s ≠ 0)
    (hS : HasDerivAt M.reactivity S' (U s)) (hν : HasDerivAt M.exchange ν' (T s))
    (hP : HasFDerivAt (fun p : ℝ × ℝ => M.loss p.1 p.2) P' (T s, a s))
    (hT : HasDerivAt T T' s) (hU : HasDerivAt U U' s) (ha : HasDerivAt a a' s)
    (heq : M.ashRate (U s) (a s) = 0) (i : Fin 3) :
    HasDerivAt (fun s => ![M.electronRate (T s) (U s) (a s), M.ionRate (T s) (U s) (a s),
      M.ashRate (U s) (a s)] i)
      ((M.matrix (T s) (U s) (a s) S' ν' (P' (1, 0)) (P' (0, 1))).mulVec ![T', U', a'] i) s := by
  have hR := hasDerivAt_reactionRate hS hU ha
  have hash := hR.fun_sub (ha.div_const M.ashTime)
  have hx := ((hν.comp s hT).const_mul M.density).fun_mul (hU.fun_sub hT)
  have hloss : HasDerivAt (fun s => M.loss (T s) (a s)) (P' (1, 0) * T' + P' (0, 1) * a') s := by
    refine (hP.comp_hasDerivAt (f := fun s => (T s, a s)) s (hT.prodMk ha)).congr_deriv ?_
    have h1 : ((T', a') : ℝ × ℝ) = T' • (1, 0) + a' • (0, 1) := by simp
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  fin_cases i
  · refine ((((hR.const_mul (M.fraction * M.energy)).fun_add hx).fun_sub hloss).const_mul
      (2 / (3 * M.density)) |>.fun_sub (hT.div_const M.electronTime)).congr_deriv ?_
    simp only [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val, Function.comp_apply, Fin.zero_eta]
    ring
  · have hion := (hR.const_mul ((1 - M.fraction) * M.energy)).fun_sub hx
    have hinv := ((hasDerivAt_const s (2 : ℝ)).fun_div ((ha.const_sub M.density).const_mul 3)
      (mul_ne_zero three_ne_zero hna))
    refine (((hinv.fun_mul hion).fun_sub (hU.div_const M.ionTime)).fun_add
      ((hU.fun_div (ha.const_sub M.density) hna).fun_mul hash)).congr_deriv ?_
    have heq' : M.reactionRate (U s) (a s) - a s / M.ashTime = 0 := heq
    simp only [heq', matrix, ionHeating, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val, Function.comp_apply, Fin.mk_one]
    field_simp
    ring
  · refine hash.congr_deriv ?_
    simp only [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val, Fin.reduceFinMk]
    ring

end BurnModel

/-!

## C. The criterion of Routh and Hurwitz

-/

/-- Both roots of `z² + p z + q` have negative real parts exactly if `p` and `q` are positive. -/
lemma quadratic_roots_neg_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + p * z + q = 0 → z.re < 0) ↔ 0 < p ∧ 0 < q := by
  have hparts (z : ℂ) : z ^ 2 + p * z + q = 0 ↔
      z.re ^ 2 - z.im ^ 2 + p * z.re + q = 0 ∧ z.im * (2 * z.re + p) = 0 := by
    rw [Complex.ext_iff]
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 + p * z + q = 0 := by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ) ^ 2 / 4 - q) two_pos
      exact ⟨r - p / 2, by linear_combination hr⟩
    have hz' : (-p - z) ^ 2 + p * (-p - z) + q = 0 := by linear_combination hz
    have h1 := h z hz
    have h2 := h _ hz'
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at h2
    obtain ⟨h3, h4⟩ := (hparts z).mp hz
    refine ⟨by linarith, ?_⟩
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rw [h5] at h3
      nlinarith
    · nlinarith [sq_nonneg z.im, mul_pos_of_neg_of_neg h1 h1]
  · rintro ⟨hp, hq⟩ z hz
    obtain ⟨h3, h4⟩ := (hparts z).mp hz
    by_contra h1
    rw [not_lt] at h1
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rw [h5] at h3
      nlinarith [mul_nonneg hp.le h1, sq_nonneg z.re]
    · linarith

/-- A monic cubic polynomial with real coefficients has a real root. -/
private lemma exists_real_root_cubic (c₂ c₁ c₀ : ℝ) :
    ∃ r : ℝ, r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0 := by
  set K := 1 + |c₂| + |c₁| + |c₀|
  have h2 := abs_le.mp (le_refl |c₂|)
  have h1 := abs_le.mp (le_refl |c₁|)
  have h0 := abs_le.mp (le_refl |c₀|)
  have hK : 1 ≤ K := by simp only [K]; linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀]
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hbound : |c₂| * K ^ 2 + |c₁| * K + |c₀| ≤ K ^ 3 := by
    have h3 : K ^ 3 = K ^ 2 + |c₂| * K ^ 2 + |c₁| * K ^ 2 + |c₀| * K ^ 2 := by
      simp only [K]
      ring
    nlinarith [mul_le_mul_of_nonneg_left hK2 (abs_nonneg c₁),
      mul_le_mul_of_nonneg_left (hK.trans hK2) (abs_nonneg c₀), sq_nonneg K]
  have hcont : ContinuousOn (fun r : ℝ => r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀) (Set.Icc (-K) K) := by
    fun_prop
  have hsign := intermediate_value_Icc (by linarith : -K ≤ K) hcont
  obtain ⟨r, -, hr⟩ := hsign (show (0 : ℝ) ∈ _ from ⟨by
    nlinarith [mul_le_mul_of_nonneg_right h2.2 (sq_nonneg K),
      mul_le_mul_of_nonneg_right h1.1 (zero_le_one.trans hK)], by
    nlinarith [mul_le_mul_of_nonneg_right h2.1 (sq_nonneg K),
      mul_le_mul_of_nonneg_right h1.1 (zero_le_one.trans hK)]⟩)
  exact ⟨r, hr⟩

/-- The criterion of Routh and Hurwitz. All roots of `z³ + c₂ z² + c₁ z + c₀` with real coefficients
have negative real parts exactly if `c₂ > 0`, `c₀ > 0` and `c₂ c₁ > c₀`. -/
lemma cubic_roots_neg_iff (c₂ c₁ c₀ : ℝ) :
    (∀ z : ℂ, z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = 0 → z.re < 0) ↔
      0 < c₂ ∧ 0 < c₀ ∧ c₀ < c₂ * c₁ := by
  obtain ⟨r, hr⟩ := exists_real_root_cubic c₂ c₁ c₀
  set p := c₂ + r with hp
  set q := c₁ + r * p with hq
  have hc₀ : c₀ = -(r * q) := by rw [hq, hp]; linarith
  have hfactor (z : ℂ) : z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = (z - r) * (z ^ 2 + p * z + q) := by
    rw [hc₀, hq, hp]
    push_cast
    ring
  have hroots : (∀ z : ℂ, z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = 0 → z.re < 0) ↔
      r < 0 ∧ 0 < p ∧ 0 < q := by
    rw [← quadratic_roots_neg_iff]
    constructor
    · intro h
      refine ⟨by simpa using h r (by rw [hfactor]; simp), fun z hz => h z ?_⟩
      rw [hfactor, hz, mul_zero]
    · rintro ⟨h1, h2⟩ z hz
      rw [hfactor] at hz
      rcases mul_eq_zero.mp hz with h3 | h3
      · rw [sub_eq_zero.mp h3]
        simpa using h1
      · exact h2 z h3
  have hdet : c₂ * c₁ - c₀ = p * (c₁ + r ^ 2) := by
    rw [hc₀, hq, hp]
    ring
  rw [hroots]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : 0 < c₁ := by nlinarith
    refine ⟨by linarith, by rw [hc₀]; nlinarith, ?_⟩
    have := mul_pos h2 (by positivity : 0 < c₁ + r ^ 2)
    linarith
  · rintro ⟨h1, h2, h3⟩
    have h4 : 0 < c₁ := by
      by_contra h
      nlinarith [not_lt.mp h]
    have h5 : r < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [pow_nonneg h 3, mul_nonneg h1.le (sq_nonneg r), mul_nonneg h4.le h]
    have h6 : 0 < p := by
      by_contra h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity : 0 ≤ c₁ + r ^ 2)]
    exact ⟨h5, h6, by nlinarith⟩

/-- All eigenvalues of a real matrix with three rows have negative real parts exactly if its trace
and its determinant are negative and the sum `c` of its principal minors of order two satisfies
`-tr(A) c > -det(A)`. -/
lemma eigenvalues_neg_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A.map Complex.ofReal).det = 0 → z.re < 0) ↔
      A 0 0 + A 1 1 + A 2 2 < 0 ∧ A.det < 0 ∧
        -A.det < -(A 0 0 + A 1 1 + A 2 2) * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
          (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1)) := by
  have h := cubic_roots_neg_iff (-(A 0 0 + A 1 1 + A 2 2)) ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
          (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1)) (-A.det)
  rw [Left.neg_pos_iff, Left.neg_pos_iff] at h
  rw [← h]
  refine forall_congr' fun z => ?_
  have h1 : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A.map Complex.ofReal).det =
      z ^ 3 + (-(A 0 0 + A 1 1 + A 2 2) : ℝ) * z ^ 2 + ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
          (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) : ℝ) * z +
            (-A.det : ℝ) := by
    simp [Matrix.det_fin_three]
    ring
  rw [h1]

/-- The three eigenvalues of the matrix `J` of the model have negative real parts exactly if `J`
satisfies `tr J < 0`, `det J < 0` and the inequality of Routh and Hurwitz
between its trace, its principal minors of order two and its determinant. The statement holds for
all values of the arguments. It is the criterion for linear stability if `(T, U, a)` is an
equilibrium and `S'`, `ν'`, `P₁` and `P₂` are the derivatives of the functions of the model there,
because `J` is then the matrix of partial derivatives by `Plasma.BurnModel.hasDerivAt_rates`. -/
lemma BurnModel.stable_iff (M : BurnModel) (T U a S' ν' P₁ P₂ : ℝ) :
    let J := M.matrix T U a S' ν' P₁ P₂
    (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = 0 → z.re < 0) ↔
      J 0 0 + J 1 1 + J 2 2 < 0 ∧ J.det < 0 ∧
        -J.det < -(J 0 0 + J 1 1 + J 2 2) * ((J 0 0 * J 1 1 - J 0 1 * J 1 0) + J 0 0 * J 2 2 +
          (J 1 1 * J 2 2 - J 1 2 * J 2 1)) := by
  intro J
  have h : J 2 0 = 0 := rfl
  rw [eigenvalues_neg_iff, h, mul_zero, sub_zero]

end Plasma
