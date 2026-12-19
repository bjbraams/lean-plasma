/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!

# The equation `(∂_ζ + ι ∂_θ) f = g` on the torus

Solutions in trigonometric polynomials and the resonance condition.

## i. Overview

For trigonometric polynomials in the angles `θ` and `ζ` the operator `∂_ζ + ι ∂_θ` multiplies the
coefficient of `exp (i (m θ + n ζ))` by `i (n + ι m)`. The equation `(∂_ζ + ι ∂_θ) f = g` has a
trigonometric polynomial as a solution if and only if the coefficients of `g` vanish for
`n + ι m = 0`.

If `ι` is irrational, then two continuous solutions differ by a constant.

## ii. Key results

- `torusCharacter` : The function `exp (i (m θ + n ζ))`.
- `trigPolynomial` : The trigonometric polynomial with given coefficients.
- `trigPolynomial_injective` : The polynomial determines its coefficients.
- `exists_trigPolynomial_transport_iff` : The condition for the existence of a solution.
- `trigPolynomial_transport_eq_zero_iff` : The solutions of the homogeneous equation.
- `sub_eq_const_of_transport_eq` : Uniqueness up to a constant for irrational `ι`.

## iii. Table of contents

- A. The equation

## iv. References

* None.
-/

@[expose] public section

open Complex

/-!

## A. The equation

-/

/-- The function `exp (i (m θ + n ζ))` on the plane. -/
noncomputable def torusCharacter (k : ℤ × ℤ) (θ ζ : ℝ) : ℂ :=
  exp (((k.1 * θ + k.2 * ζ : ℝ) : ℂ) * I)

/-- The trigonometric polynomial with the coefficients `c`. -/
noncomputable def trigPolynomial (c : ℤ × ℤ →₀ ℂ) (θ ζ : ℝ) : ℂ :=
  c.sum fun k a => a * torusCharacter k θ ζ

/-- The character as a homomorphism from the plane. -/
private noncomputable def characterHom (k : ℤ × ℤ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun p := torusCharacter k p.toAdd.1 p.toAdd.2
  map_one' := by simp [torusCharacter]
  map_mul' p q := by
    simp only [torusCharacter, toAdd_mul, Prod.fst_add, Prod.snd_add, ← exp_add]
    congr 1
    push_cast
    ring

/-- Different pairs of integers give different characters of the torus. -/
private lemma characterHom_injective : Function.Injective characterHom := by
  intro k l h
  have hd (p : ℝ × ℝ) : HasDerivAt (fun t : ℝ => torusCharacter k (t * p.1) (t * p.2))
      ((k.1 * p.1 + k.2 * p.2 : ℝ) * I) 0 ∧
      HasDerivAt (fun t : ℝ => torusCharacter k (t * p.1) (t * p.2))
      ((l.1 * p.1 + l.2 * p.2 : ℝ) * I) 0 := by
    have key (k : ℤ × ℤ) : HasDerivAt (fun t : ℝ => torusCharacter k (t * p.1) (t * p.2))
        ((k.1 * p.1 + k.2 * p.2 : ℝ) * I) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => k.1 * (t * p.1) + k.2 * (t * p.2))
          (k.1 * p.1 + k.2 * p.2) 0 := by
        have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const p.1).const_mul (k.1 : ℝ)).fun_add
          (((hasDerivAt_id (0 : ℝ)).mul_const p.2).const_mul (k.2 : ℝ))
        simpa using h2
      refine (h1.ofReal_comp.mul_const I).cexp.congr_deriv ?_
      simp
    refine ⟨key k, ?_⟩
    have h3 : (fun t : ℝ => torusCharacter k (t * p.1) (t * p.2)) =
        fun t : ℝ => torusCharacter l (t * p.1) (t * p.2) :=
      funext fun t => DFunLike.congr_fun h (Multiplicative.ofAdd (t * p.1, t * p.2))
    rw [h3]
    exact key l
  have he (p : ℝ × ℝ) : (k.1 * p.1 + k.2 * p.2 : ℝ) = l.1 * p.1 + l.2 * p.2 := by
    have h4 := (hd p).1.unique (hd p).2
    exact_mod_cast mul_right_cancel₀ I_ne_zero h4
  have h5 := he (1, 0)
  have h6 := he (0, 1)
  simp only [mul_one, mul_zero, add_zero, zero_add, Int.cast_inj] at h5 h6
  exact Prod.ext h5 h6

/-- A trigonometric polynomial that is zero everywhere has zero coefficients. -/
lemma eq_zero_of_trigPolynomial_eq_zero {c : ℤ × ℤ →₀ ℂ}
    (h : ∀ θ ζ, trigPolynomial c θ ζ = 0) : c = 0 := by
  have h1 := (linearIndependent_monoidHom (Multiplicative (ℝ × ℝ)) ℂ).comp characterHom
    characterHom_injective
  refine linearIndependent_iff.mp h1 c ?_
  funext p
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, trigPolynomial, characterHom] using
    h p.toAdd.1 p.toAdd.2

/-- The difference of two trigonometric polynomials. -/
lemma trigPolynomial_sub (c d : ℤ × ℤ →₀ ℂ) (θ ζ : ℝ) :
    trigPolynomial (c - d) θ ζ = trigPolynomial c θ ζ - trigPolynomial d θ ζ :=
  Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _

/-- A trigonometric polynomial determines its coefficients. -/
lemma trigPolynomial_injective : Function.Injective trigPolynomial := by
  intro c d h
  refine sub_eq_zero.mp (eq_zero_of_trigPolynomial_eq_zero fun θ ζ => ?_)
  rw [trigPolynomial_sub, h, sub_self]

/-- The coefficients of `(∂_ζ + ι ∂_θ) f` for the polynomial `f` with the coefficients `c`. -/
noncomputable def transportCoeff (ι : ℝ) (c : ℤ × ℤ →₀ ℂ) : ℤ × ℤ →₀ ℂ :=
  Finsupp.onFinset c.support (fun k => ((k.2 + ι * k.1 : ℝ) * I) * c k) fun _ h =>
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)

/-- The values of the coefficients of the derivative along the field lines. -/
lemma transportCoeff_apply (ι : ℝ) (c : ℤ × ℤ →₀ ℂ) (k : ℤ × ℤ) :
    transportCoeff ι c k = ((k.2 + ι * k.1 : ℝ) * I) * c k := rfl

/-- The operator `∂_ζ + ι ∂_θ` multiplies the coefficients by `i (n + ι m)`. -/
lemma hasDerivAt_trigPolynomial (ι : ℝ) (c : ℤ × ℤ →₀ ℂ) (θ ζ : ℝ) :
    HasDerivAt (fun t : ℝ => trigPolynomial c (θ + ι * t) (ζ + t))
      (trigPolynomial (transportCoeff ι c) θ ζ) 0 := by
  have key (k : ℤ × ℤ) : HasDerivAt (fun t : ℝ => torusCharacter k (θ + ι * t) (ζ + t))
      (torusCharacter k θ ζ * ((k.2 + ι * k.1 : ℝ) * I)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => k.1 * (θ + ι * t) + k.2 * (ζ + t)) (k.2 + ι * k.1) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul ι).const_add θ).const_mul (k.1 : ℝ)).fun_add
        (((hasDerivAt_id (0 : ℝ)).const_add ζ).const_mul (k.2 : ℝ)) |>.congr_deriv ?_
      ring
    refine (h1.ofReal_comp.mul_const I).cexp.congr_deriv ?_
    simp [torusCharacter]
  have h2 : trigPolynomial (transportCoeff ι c) θ ζ =
      ∑ k ∈ c.support, c k * (torusCharacter k θ ζ * ((k.2 + ι * k.1 : ℝ) * I)) := by
    rw [trigPolynomial, transportCoeff, Finsupp.onFinset_sum _ fun _ => zero_mul _]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]
  exact HasDerivAt.fun_sum fun k _ => (key k).const_mul (c k)

/-- The equation `(∂_ζ + ι ∂_θ) f = g` for a trigonometric polynomial `g` has a trigonometric
polynomial as a solution if and only if the coefficients of `g` vanish for `n + ι m = 0`. -/
lemma exists_trigPolynomial_transport_iff (ι : ℝ) (g : ℤ × ℤ →₀ ℂ) :
    (∃ c, ∀ θ ζ, HasDerivAt (fun t : ℝ => trigPolynomial c (θ + ι * t) (ζ + t))
      (trigPolynomial g θ ζ) 0) ↔ ∀ k : ℤ × ℤ, (k.2 + ι * k.1 : ℝ) = 0 → g k = 0 := by
  constructor
  · rintro ⟨c, hc⟩ k hk
    have h1 : transportCoeff ι c = g := trigPolynomial_injective
      (funext₂ fun θ ζ => (hasDerivAt_trigPolynomial ι c θ ζ).unique (hc θ ζ))
    rw [← h1, transportCoeff_apply, hk, ofReal_zero, zero_mul, zero_mul]
  · intro h
    refine ⟨Finsupp.onFinset g.support (fun k => g k / ((k.2 + ι * k.1 : ℝ) * I)) fun _ hk =>
      Finsupp.mem_support_iff.mpr fun h0 => hk (by rw [h0, zero_div]), fun θ ζ => ?_⟩
    refine (hasDerivAt_trigPolynomial ι _ θ ζ).congr_deriv ?_
    congr 1
    ext k
    rw [transportCoeff_apply, Finsupp.onFinset_apply]
    by_cases hk : (k.2 + ι * k.1 : ℝ) = 0
    · rw [hk, h k hk, ofReal_zero, zero_mul, zero_mul]
    · exact mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero)

/-- The trigonometric polynomials with `(∂_ζ + ι ∂_θ) f = 0` are those with zero coefficients for
`n + ι m ≠ 0`. -/
lemma trigPolynomial_transport_eq_zero_iff (ι : ℝ) (c : ℤ × ℤ →₀ ℂ) :
    (∀ θ ζ, HasDerivAt (fun t : ℝ => trigPolynomial c (θ + ι * t) (ζ + t)) 0 0) ↔
      ∀ k : ℤ × ℤ, (k.2 + ι * k.1 : ℝ) ≠ 0 → c k = 0 := by
  constructor
  · intro h k hk
    have h1 : transportCoeff ι c = 0 := eq_zero_of_trigPolynomial_eq_zero
      fun θ ζ => (hasDerivAt_trigPolynomial ι c θ ζ).unique (h θ ζ)
    have h2 := DFunLike.congr_fun h1 k
    rw [transportCoeff_apply, Finsupp.zero_apply] at h2
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero)
  · intro h θ ζ
    have h1 : transportCoeff ι c = 0 := by
      ext k
      rw [transportCoeff_apply, Finsupp.zero_apply]
      by_cases hk : (k.2 + ι * k.1 : ℝ) = 0
      · rw [hk, ofReal_zero, zero_mul, zero_mul]
      · rw [h k hk, mul_zero]
    have h2 := hasDerivAt_trigPolynomial ι c θ ζ
    rwa [h1, trigPolynomial, Finsupp.sum_zero_index] at h2

/-- A continuous function on the torus that is constant on the lines `θ = θ₀ + ι ζ` with irrational
`ι` is constant. -/
lemma eq_const_of_transport_eq_zero {ι : ℝ} (hι : Irrational ι) {h : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry h)) (hθ : ∀ θ ζ, h (θ + 2 * Real.pi) ζ = h θ ζ)
    (hζ : ∀ θ ζ, h θ (ζ + 2 * Real.pi) = h θ ζ)
    (hd : ∀ θ ζ, HasDerivAt (fun t => h (θ + ι * t) (ζ + t)) 0 0) (θ ζ : ℝ) : h θ ζ = h 0 0 := by
  have hline (θ ζ t : ℝ) : h (θ + ι * t) (ζ + t) = h θ ζ := by
    have h1 (t : ℝ) : HasDerivAt (fun t => h (θ + ι * t) (ζ + t)) 0 t := by
      have h2 := hd (θ + ι * t) (ζ + t)
      have h3 : HasDerivAt (fun s => h (θ + ι * t + ι * s) (ζ + t + s)) 0 (t - t) := by
        rwa [sub_self]
      refine (h3.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
      change h (θ + ι * s) (ζ + s) = h (θ + ι * t + ι * (s - t)) (ζ + t + (s - t))
      congr 1 <;> ring
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa using h3
  let P : AddSubgroup ℝ :=
    { carrier := {p | ∀ θ, h (θ + p) 0 = h θ 0}
      zero_mem' := fun θ => by rw [add_zero]
      add_mem' := fun {p q} hp hq θ => by rw [← add_assoc, hq, hp]
      neg_mem' := fun {p} hp θ => by
        have := hp (θ + -p)
        rwa [neg_add_cancel_right, eq_comm] at this }
  have hclosed : IsClosed (P : Set ℝ) := by
    have : (P : Set ℝ) = ⋂ θ, {p | h (θ + p) 0 = h θ 0} := by
      ext p
      simp [P]
    rw [this]
    exact isClosed_iInter fun θ => isClosed_eq
      (hc.comp (by fun_prop : Continuous fun p : ℝ => (θ + p, (0 : ℝ)))) continuous_const
  have hle : AddSubgroup.closure {2 * Real.pi * ι, 2 * Real.pi} ≤ P := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro p (rfl | rfl) θ
    · have h4 := hline θ 0 (2 * Real.pi)
      rw [hζ, mul_comm] at h4
      exact h4
    · exact hθ θ 0
  have hdense : Dense (AddSubgroup.closure {2 * Real.pi * ι, 2 * Real.pi} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact hι
  have huniv (p : ℝ) : p ∈ P := by
    have h5 := (hdense.mono hle).closure_eq
    rw [hclosed.closure_eq] at h5
    have h8 : p ∈ (P : Set ℝ) := by rw [h5]; exact Set.mem_univ p
    exact h8
  have h6 := hline θ ζ (-ζ)
  have h7 := huniv (θ + ι * -ζ) 0
  rw [zero_add] at h7
  rw [← h6, add_neg_cancel, h7]

/-- If `ι` is irrational, two continuous functions on the torus with the same derivative
`∂_ζ + ι ∂_θ` differ by a constant. -/
lemma sub_eq_const_of_transport_eq {ι : ℝ} (hι : Irrational ι) {f₁ f₂ g : ℝ → ℝ → ℝ}
    (hc₁ : Continuous (Function.uncurry f₁)) (hc₂ : Continuous (Function.uncurry f₂))
    (hθ₁ : ∀ θ ζ, f₁ (θ + 2 * Real.pi) ζ = f₁ θ ζ) (hθ₂ : ∀ θ ζ, f₂ (θ + 2 * Real.pi) ζ = f₂ θ ζ)
    (hζ₁ : ∀ θ ζ, f₁ θ (ζ + 2 * Real.pi) = f₁ θ ζ) (hζ₂ : ∀ θ ζ, f₂ θ (ζ + 2 * Real.pi) = f₂ θ ζ)
    (hd₁ : ∀ θ ζ, HasDerivAt (fun t => f₁ (θ + ι * t) (ζ + t)) (g θ ζ) 0)
    (hd₂ : ∀ θ ζ, HasDerivAt (fun t => f₂ (θ + ι * t) (ζ + t)) (g θ ζ) 0) (θ ζ : ℝ) :
    f₁ θ ζ - f₂ θ ζ = f₁ 0 0 - f₂ 0 0 :=
  eq_const_of_transport_eq_zero hι (h := fun θ ζ => f₁ θ ζ - f₂ θ ζ) (hc₁.sub hc₂)
    (fun θ ζ => by rw [hθ₁, hθ₂]) (fun θ ζ => by rw [hζ₁, hζ₂])
    (fun θ ζ => ((hd₁ θ ζ).fun_sub (hd₂ θ ζ)).congr_deriv (sub_self _)) θ ζ

end
