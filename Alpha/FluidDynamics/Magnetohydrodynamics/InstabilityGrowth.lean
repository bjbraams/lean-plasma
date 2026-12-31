/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!

# Growth of unstable displacements

A displacement of negative potential energy leads to exponential growth.

## i. Overview

A displacement `ξ` of a static equilibrium satisfies `ρ ∂²ξ/∂t² = F ξ`. In the weak form this is
`M(ξ'', η) = -W(ξ, η)` for all `η`, where `M` is the inertia form and `W(ξ, ξ) / 2` is the change of
the potential energy. Both forms are symmetric and `M` is nonnegative.

The virial `M(ξ, ξ)` has the second derivative `2 M(ξ', ξ') - 2 W(ξ, ξ)`. Together with the
conservation of energy this shows that a displacement with negative total energy grows without
bound. A trial displacement `ξ₀` with `W(ξ₀, ξ₀) < 0` that starts at rest has negative energy. If it
starts with the velocity `λ ξ₀`, where `λ² = -W(ξ₀, ξ₀) / M(ξ₀, ξ₀)`, then it grows at least as
fast as `exp (λ t)`. The existence of the solutions is an assumption.

## ii. Key results

- `FluidDynamics.quadratic_growth_of_energy_neg` : Growth of a solution with negative energy.
- `FluidDynamics.tendsto_inertia_of_energy_neg` : Such a solution is unbounded.
- `FluidDynamics.exponential_growth_of_trial` : Exponential growth for a trial displacement with
  negative potential energy.

## iii. Table of contents

- A. The virial
- B. Solutions with negative energy
- C. Exponential growth

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* G. Laval, C. Mercier and R. Pellat, Necessity of the energy principles for magnetostatic
  stability. [ref: laval_mercier_pellat_1965]
-/

@[expose] public section

namespace FluidDynamics

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M W : V →L[ℝ] V →L[ℝ] ℝ}
  {ξ ξ' ξ'' : ℝ → V}

/-!

## A. The virial

-/

/-- The conservation of energy for a displacement in a normed space `V`. The bilinear forms `M` and
`W` are symmetric and continuous. They stand for `∫ ρ ξ ⬝ η` and `-∫ η ⬝ F ξ`. The equation of
motion is tested with all displacements in `V`. -/
lemma hasDerivAt_displacementEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M W : V →L[ℝ] V →L[ℝ] ℝ} (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    {ξ ξ' ξ'' : ℝ → V} {t : ℝ} (h₁ : HasDerivAt ξ (ξ' t) t) (h₂ : HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ η, M (ξ'' t) η = -W (ξ t) η) :
    HasDerivAt (fun t => M (ξ' t) (ξ' t) / 2 + W (ξ t) (ξ t) / 2) 0 t := by
  have h3 := ((M.hasFDerivAt.comp_hasDerivAt t h₂).clm_apply h₂).div_const 2
  have h4 := ((W.hasFDerivAt.comp_hasDerivAt t h₁).clm_apply h₁).div_const 2
  refine (h3.fun_add h4).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [hM (ξ' t) (ξ'' t), heq, hW (ξ' t) (ξ t)]
  ring

/-- The derivative of `M(ξ, ξ)` is `2 M(ξ, ξ')`. -/
lemma hasDerivAt_inertia (hM : ∀ ξ η, M ξ η = M η ξ) {t : ℝ} (h₁ : HasDerivAt ξ (ξ' t) t) :
    HasDerivAt (fun t => M (ξ t) (ξ t)) (2 * M (ξ t) (ξ' t)) t := by
  have h := (M.hasFDerivAt.comp_hasDerivAt t h₁).clm_apply h₁
  refine h.congr_deriv ?_
  rw [hM (ξ' t)]
  exact (two_mul _).symm

/-- The derivative of `M(ξ, ξ')` along a solution is `M(ξ', ξ') - W(ξ, ξ)`. -/
lemma hasDerivAt_virial (hM : ∀ ξ η, M ξ η = M η ξ) {t : ℝ} (h₁ : HasDerivAt ξ (ξ' t) t)
    (h₂ : HasDerivAt ξ' (ξ'' t) t) (heq : ∀ η, M (ξ'' t) η = -W (ξ t) η) :
    HasDerivAt (fun t => M (ξ t) (ξ' t)) (M (ξ' t) (ξ' t) - W (ξ t) (ξ t)) t := by
  have h := (M.hasFDerivAt.comp_hasDerivAt t h₁).clm_apply h₂
  refine h.congr_deriv ?_
  rw [Function.comp_apply, hM (ξ t) (ξ'' t), heq, ← sub_eq_add_neg]

/-- A function with a nonnegative derivative for positive times does not fall below its initial
value. -/
private lemma initial_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : f 0 ≤ f t := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t h => ?_) Set.self_mem_Ici ht
    ht
  rw [interior_Ici, Set.mem_Ioi] at h
  rw [(hf t).deriv]
  exact h0 t h.le

/-- Conservation of energy between the times `0` and `t`. -/
private lemma energy_eq (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    (h₁ : ∀ t, HasDerivAt ξ (ξ' t) t) (h₂ : ∀ t, HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ t η, M (ξ'' t) η = -W (ξ t) η) (t : ℝ) :
    M (ξ' t) (ξ' t) / 2 + W (ξ t) (ξ t) / 2 = M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2 := by
  have h (t : ℝ) := hasDerivAt_displacementEnergy hM hW (h₁ t) (h₂ t) (heq t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-!

## B. Solutions with negative energy

-/

/-- The virial of a solution with the total energy `E` is at least
`M(ξ₀, ξ₀) + 2 M(ξ₀, ξ₀') t - 2 E t²`. -/
lemma quadratic_growth_of_energy_neg (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    (hpos : ∀ ξ, 0 ≤ M ξ ξ) (h₁ : ∀ t, HasDerivAt ξ (ξ' t) t) (h₂ : ∀ t, HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ t η, M (ξ'' t) η = -W (ξ t) η) {t : ℝ} (ht : 0 ≤ t) :
    M (ξ 0) (ξ 0) + 2 * M (ξ 0) (ξ' 0) * t -
        2 * (M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2) * t ^ 2 ≤ M (ξ t) (ξ t) := by
  set E := M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2 with hE
  have hvir (t : ℝ) (ht : 0 ≤ t) : M (ξ 0) (ξ' 0) - 2 * E * t ≤ M (ξ t) (ξ' t) := by
    have h := initial_le (f := fun t => M (ξ t) (ξ' t) + 2 * E * t)
      (fun t => (hasDerivAt_virial hM (h₁ t) (h₂ t) (heq t)).fun_add
        ((hasDerivAt_id t).const_mul (2 * E))) (fun t _ => by
          have h1 := energy_eq hM hW h₁ h₂ heq t
          have h2 := hpos (ξ' t)
          linarith) ht
    simp only [mul_zero, add_zero] at h
    linarith
  have h := initial_le (f := fun t => M (ξ t) (ξ t) - 2 * M (ξ 0) (ξ' 0) * t + 2 * E * t ^ 2)
    (fun t => ((hasDerivAt_inertia hM (h₁ t)).fun_sub
      ((hasDerivAt_id t).const_mul (2 * M (ξ 0) (ξ' 0)))).fun_add
        ((hasDerivAt_pow 2 t).const_mul (2 * E))) (fun t ht => by
          have h1 := hvir t ht
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          linarith) ht
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h
  linarith

/-- A solution with negative total energy is unbounded. This holds in particular if it starts at
rest from a displacement with negative potential energy. -/
lemma tendsto_inertia_of_energy_neg (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    (hpos : ∀ ξ, 0 ≤ M ξ ξ) (h₁ : ∀ t, HasDerivAt ξ (ξ' t) t) (h₂ : ∀ t, HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ t η, M (ξ'' t) η = -W (ξ t) η)
    (hE : M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2 < 0) :
    Tendsto (fun t => M (ξ t) (ξ t)) atTop atTop := by
  set E := M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2
  refine tendsto_atTop_mono' atTop (f₁ := fun t => t * (2 * M (ξ 0) (ξ' 0) + -(2 * E) * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have h := quadratic_growth_of_energy_neg hM hW hpos h₁ h₂ heq ht
    have h0 := hpos (ξ 0)
    have h3 : 2 * (M (ξ' 0) (ξ' 0) / 2 + W (ξ 0) (ξ 0) / 2) * t ^ 2 = 2 * E * t ^ 2 := rfl
    linarith
  · exact tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by linarith)))

/-!

## C. Exponential growth

-/

/-- A solution that starts from a trial displacement `ξ₀` with the velocity `λ ξ₀`, where
`λ² M(ξ₀, ξ₀) = -W(ξ₀, ξ₀)`, grows at least as fast as `exp (λ t)`. -/
lemma exponential_growth_of_trial (hM : ∀ ξ η, M ξ η = M η ξ) (hW : ∀ ξ η, W ξ η = W η ξ)
    (hpos : ∀ ξ, 0 ≤ M ξ ξ) (h₁ : ∀ t, HasDerivAt ξ (ξ' t) t) (h₂ : ∀ t, HasDerivAt ξ' (ξ'' t) t)
    (heq : ∀ t η, M (ξ'' t) η = -W (ξ t) η) {rate : ℝ} (h0 : ξ' 0 = rate • ξ 0)
    (hrate : rate ^ 2 * M (ξ 0) (ξ 0) = -W (ξ 0) (ξ 0)) {t : ℝ} (ht : 0 ≤ t) :
    M (ξ 0) (ξ 0) * Real.exp (2 * rate * t) ≤ M (ξ t) (ξ t) := by
  have hexp (t : ℝ) : HasDerivAt (fun t => Real.exp (-(2 * rate) * t))
      (Real.exp (-(2 * rate) * t) * -(2 * rate)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(2 * rate))).exp
  have hE (t : ℝ) : W (ξ t) (ξ t) = -M (ξ' t) (ξ' t) := by
    have h := energy_eq hM hW h₁ h₂ heq t
    rw [h0] at h
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    linarith
  have hsq (t : ℝ) : 2 * rate * M (ξ t) (ξ' t) - rate ^ 2 * M (ξ t) (ξ t) ≤ M (ξ' t) (ξ' t) := by
    have h := hpos (ξ' t - rate • ξ t)
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hM (ξ' t) (ξ t)] at h
    linarith
  have hD (t : ℝ) (ht : 0 ≤ t) : rate * M (ξ t) (ξ t) ≤ M (ξ t) (ξ' t) := by
    have h := initial_le (f := fun t => (M (ξ t) (ξ' t) - rate * M (ξ t) (ξ t)) *
      Real.exp (-(2 * rate) * t))
      (fun t => ((hasDerivAt_virial hM (h₁ t) (h₂ t) (heq t)).fun_sub
        ((hasDerivAt_inertia hM (h₁ t)).const_mul rate)).fun_mul (hexp t)) (fun t _ => by
          have h1 := mul_nonneg (Real.exp_pos (-(2 * rate) * t)).le
            (sub_nonneg.mpr (hsq t))
          rw [hE]
          linarith) ht
    simp only [h0, map_smul, smul_eq_mul, sub_self, zero_mul] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (Real.exp_pos _))
  have h := initial_le (f := fun t => M (ξ t) (ξ t) * Real.exp (-(2 * rate) * t))
    (fun t => (hasDerivAt_inertia hM (h₁ t)).fun_mul (hexp t)) (fun t ht => by
      have h1 := mul_nonneg (Real.exp_pos (-(2 * rate) * t)).le (sub_nonneg.mpr (hD t ht))
      linarith) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  calc M (ξ 0) (ξ 0) * Real.exp (2 * rate * t)
      ≤ M (ξ t) (ξ t) * Real.exp (-(2 * rate) * t) * Real.exp (2 * rate * t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = M (ξ t) (ξ t) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

end FluidDynamics
