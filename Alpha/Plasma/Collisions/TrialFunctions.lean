/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.LinearizedLandau
public import Mathlib.LinearAlgebra.BilinearMap
import Alpha.Plasma.Collisions.SpeciesExchange
/-!

# Trial functions for the linearized collision operator

Polynomials in the velocity are admissible in the weak form of the collision operator.

## i. Overview

The transport coefficients of a plasma are calculated with trial functions for the perturbations
`h_a` in the distribution functions `f_a = M_a (1 + h_a)`. Typical trial functions are products of
a component of the velocity and a polynomial in the squared speed. Here a trial function is a
continuously differentiable function of the velocity that has, like its gradient, at most
polynomial growth.

For these functions all integrals in the weak form of the linearized Landau operator converge. The
form `Q` of this operator and the pairing `⟨h, k⟩ = ∑ ∫ M_a h_a k_a dv` are therefore bilinear maps
on a vector space. The pairing is positive definite. The form `-Q` is nonnegative, and it vanishes
only for the collision invariants if all species interact. The collision invariants are trial
functions, and `Q(h, k) = 0` if one of the arguments is a collision invariant.

## ii. Key results

- `Plasma.IsTrialFunction`, `Plasma.trialSpace` : The trial functions.
- `Plasma.integrable_maxwellian_mul_kernel` : The convergence of the collision integrals.
- `Plasma.velocityPairing` : The pairing with the Maxwellian weight.
- `Plasma.collisionForm` : The bilinear form of the linearized operator.
- `Plasma.velocityPairing_self_pos` : The pairing is positive definite.
- `Plasma.collisionForm_self_eq_zero_iff` : The kernel consists of the collision invariants.

## iii. Table of contents

- A. Functions of polynomial growth
- B. Trial functions
- C. Convergence of the integrals
- D. The bilinear forms
- E. Positivity and the collision invariants

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Filter

/-!

## A. Functions of polynomial growth

-/

/-- A function, for instance of one or two velocities, whose norm is bounded by a polynomial in the
norm of the argument. -/
def HasPolynomialGrowth {V F : Type*} [Norm V] [Norm F] (f : V → F) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v, ‖f v‖ ≤ C * (1 + ‖v‖) ^ k

namespace HasPolynomialGrowth

variable {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F]

/-- A constant function has polynomial growth. -/
lemma const (c : F) : HasPolynomialGrowth fun _ : V => c :=
  ⟨0, ‖c‖, norm_nonneg _, fun v => by simp⟩

/-- The identity has polynomial growth. -/
lemma id : HasPolynomialGrowth fun v : V => v :=
  ⟨1, 1, zero_le_one, fun v => by simp⟩

/-- A sum of functions of polynomial growth has polynomial growth. -/
lemma add {f g : V → F} (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth fun v => f v + g v := by
  obtain ⟨k, C, hC, h1⟩ := hf
  obtain ⟨l, D, hD, h2⟩ := hg
  refine ⟨k + l, C + D, by positivity, fun v => (norm_add_le _ _).trans ?_⟩
  have hone : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [add_mul]
  exact add_le_add
    ((h1 v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (Nat.le_add_right _ _)) hC))
    ((h2 v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (Nat.le_add_left _ _)) hD))

/-- A product with a scalar function of polynomial growth has polynomial growth. -/
lemma smul [NormedSpace ℝ F] {φ : V → ℝ} {f : V → F} (hφ : HasPolynomialGrowth φ)
    (hf : HasPolynomialGrowth f) : HasPolynomialGrowth fun v => φ v • f v := by
  obtain ⟨k, C, hC, h1⟩ := hφ
  obtain ⟨l, D, hD, h2⟩ := hf
  refine ⟨k + l, C * D, by positivity, fun v => ?_⟩
  rw [norm_smul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 v) (h2 v) (norm_nonneg _) (by positivity)

/-- The inner product of two functions of polynomial growth has polynomial growth. -/
lemma inner [InnerProductSpace ℝ F] {f g : V → F} (hf : HasPolynomialGrowth f)
    (hg : HasPolynomialGrowth g) : HasPolynomialGrowth fun v => ⟪f v, g v⟫_ℝ := by
  obtain ⟨k, C, hC, h1⟩ := hf
  obtain ⟨l, D, hD, h2⟩ := hg
  refine ⟨k + l, C * D, by positivity, fun v => (norm_inner_le_norm _ _).trans ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 v) (h2 v) (norm_nonneg _) (by positivity)

/-- A function of polynomial growth of the first of two velocities. -/
lemma comp_fst {f : V → F} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth fun p : V × V => f p.1 := by
  obtain ⟨k, C, hC, h1⟩ := hf
  exact ⟨k, C, hC, fun p => (h1 _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [norm_fst_le p]) _) hC)⟩

/-- A function of polynomial growth of the second of two velocities. -/
lemma comp_snd {f : V → F} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth fun p : V × V => f p.2 := by
  obtain ⟨k, C, hC, h1⟩ := hf
  exact ⟨k, C, hC, fun p => (h1 _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [norm_snd_le p]) _) hC)⟩

end HasPolynomialGrowth

/-!

## B. Trial functions

-/

/-- A continuously differentiable function of the velocity that has, like its gradient, at most
polynomial growth. -/
structure IsTrialFunction (h : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 h
  /-- The function has at most polynomial growth. -/
  growth : HasPolynomialGrowth h
  /-- The gradient has at most polynomial growth. -/
  gradient_growth : HasPolynomialGrowth (gradient h)

namespace IsTrialFunction

variable {h k : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The gradient of a trial function at a point. -/
lemma hasGradientAt (hh : IsTrialFunction h) (v : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt h (gradient h v) v :=
  (hh.contDiff.differentiable one_ne_zero v).hasGradientAt

/-- The gradient of a sum of two trial functions. -/
lemma gradient_add (hh : IsTrialFunction h) (hk : IsTrialFunction k)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v => h v + k v) v = gradient h v + gradient k v := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  rw [map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp (hh.hasGradientAt v)).add
    (hasGradientAt_iff_hasFDerivAt.mp (hk.hasGradientAt v))

/-- The gradient of a product of two trial functions. -/
lemma gradient_mul (hh : IsTrialFunction h) (hk : IsTrialFunction k)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v => h v * k v) v = h v • gradient k v + k v • gradient h v := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hh.hasGradientAt v)).mul
    (hasGradientAt_iff_hasFDerivAt.mp (hk.hasGradientAt v))).congr_fderiv ?_
  rw [map_add, map_smulₛₗ, map_smulₛₗ]
  rfl

/-- The gradient of a multiple of a trial function. -/
lemma gradient_const_mul (hh : IsTrialFunction h) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v => c * h v) v = c • gradient h v := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hh.hasGradientAt v)).const_mul c).congr_fderiv ?_
  rw [map_smulₛₗ]
  rfl

/-- A constant is a trial function. -/
lemma const (c : ℝ) : IsTrialFunction fun _ => c where
  contDiff := contDiff_const
  growth := .const c
  gradient_growth := by
    have h0 : gradient (fun _ : EuclideanSpace ℝ (Fin 3) => c) = fun _ => 0 := by
      funext v
      simp
    rw [h0]
    exact .const 0

/-- A sum of trial functions is a trial function. -/
lemma add (hh : IsTrialFunction h) (hk : IsTrialFunction k) :
    IsTrialFunction fun v => h v + k v where
  contDiff := hh.contDiff.add hk.contDiff
  growth := hh.growth.add hk.growth
  gradient_growth := by
    rw [funext (hh.gradient_add hk)]
    exact hh.gradient_growth.add hk.gradient_growth

/-- A product of trial functions is a trial function. -/
lemma mul (hh : IsTrialFunction h) (hk : IsTrialFunction k) :
    IsTrialFunction fun v => h v * k v where
  contDiff := hh.contDiff.mul hk.contDiff
  growth := hh.growth.smul hk.growth
  gradient_growth := by
    rw [funext (hh.gradient_mul hk)]
    exact (hh.growth.smul hk.gradient_growth).add (hk.growth.smul hh.gradient_growth)

/-- The gradient of a component of the velocity. -/
lemma gradient_inner_left (e v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v : EuclideanSpace ℝ (Fin 3) => ⟪e, v⟫_ℝ) v = e := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (innerSL ℝ e).hasFDerivAt.congr_fderiv ?_
  ext w
  simp

/-- The gradient of the squared speed. -/
lemma gradient_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) v = (2 : ℝ) • v := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (hasStrictFDerivAt_norm_sq v).hasFDerivAt.congr_fderiv ?_
  ext w
  simp

/-- A component of the velocity is a trial function. -/
lemma inner_left (e : EuclideanSpace ℝ (Fin 3)) : IsTrialFunction fun v => ⟪e, v⟫_ℝ where
  contDiff := contDiff_const.inner ℝ contDiff_id
  growth := .inner (.const e) .id
  gradient_growth := by
    rw [funext (gradient_inner_left e)]
    exact .const e

/-- The squared speed is a trial function. -/
lemma norm_sq : IsTrialFunction fun v => ‖v‖ ^ 2 where
  contDiff := contDiff_id.norm_sq ℝ
  growth := by
    simp only [← real_inner_self_eq_norm_sq]
    exact .inner .id .id
  gradient_growth := by
    rw [funext gradient_norm_sq]
    exact .smul (.const 2) .id

end IsTrialFunction

variable {ι : Type*}

variable (ι) in
/-- The families of trial functions, one for each species. -/
def trialSpace : Submodule ℝ (ι → EuclideanSpace ℝ (Fin 3) → ℝ) where
  carrier := {h | ∀ a, IsTrialFunction (h a)}
  add_mem' hh hk a := (hh a).add (hk a)
  zero_mem' _ := IsTrialFunction.const 0
  smul_mem' c _ hh a := (IsTrialFunction.const c).mul (hh a)

/-- The collision invariants are trial functions. -/
lemma collisionInvariant_mem_trialSpace (s : ι → ChargedParticle)
    (x : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ) : collisionInvariant s x ∈ trialSpace ι :=
  fun a => (IsTrialFunction.const (x.1 a)).add ((IsTrialFunction.const (s a).mass).mul
    ((IsTrialFunction.inner_left x.2.1).add ((IsTrialFunction.const x.2.2).mul .norm_sq)))

/-!

## C. Convergence of the integrals

-/

section Convergence

variable (a b : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature} (n n' : ℝ)
  (u : EuclideanSpace ℝ (Fin 3))

/-- The product of a Maxwellian and a power of the speed is bounded by a wider Maxwellian, which is
a Schwartz function. -/
private lemma exists_maxwellian_le (hT : 0 < (T : ℝ)) (k : ℕ) :
    ∃ (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ v, (1 + ‖v‖) ^ k * |maxwellian a.mass kB T n u v| ≤ C * ‖G v‖ := by
  set w := thermalSpeed a.mass kB T with hw
  have hw0 : 0 < w := thermalSpeed_pos a.mass_pos kB T hT
  have h2w : 0 < √2 * w := by positivity
  set G := thermalGaussian h2w 1 u with hG
  obtain ⟨C, hC, hb⟩ := G.exists_norm_comp_sub_le k
  set D := |n| / (√Real.pi * w) ^ 3 * ((√Real.pi * (√2 * w)) ^ 3) ^ 2 with hD
  refine ⟨G, D * C, by positivity, fun v => ?_⟩
  have h1 : |maxwellian a.mass kB T n u v| = D * (‖G v‖ * ‖G v‖) := by
    rw [maxwellian, ← hw, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < (√Real.pi * w) ^ 3), hG, thermalGaussian_apply,
      Real.norm_of_nonneg (by positivity), hD]
    have h3 : Real.exp (-(‖v - u‖ ^ 2 / w ^ 2)) = Real.exp (-(‖v - u‖ ^ 2 / (√2 * w) ^ 2)) *
        Real.exp (-(‖v - u‖ ^ 2 / (√2 * w) ^ 2)) := by
      rw [← Real.exp_add, mul_pow, Real.sq_sqrt zero_le_two]
      congr 1
      field_simp
      ring
    rw [h3]
    field_simp
  have h2 : (1 + ‖v‖) ^ k * ‖G v‖ ≤ C := by
    have := hb 0 (-v)
    simp only [sub_neg_eq_add, zero_add, norm_zero, add_zero, one_pow, mul_one, norm_neg] at this
    rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at this
  calc (1 + ‖v‖) ^ k * |maxwellian a.mass kB T n u v|
      = D * ((1 + ‖v‖) ^ k * ‖G v‖) * ‖G v‖ := by rw [h1]; ring
    _ ≤ D * C * ‖G v‖ := by gcongr

/-- The Maxwellian is a continuous function of the velocity. -/
private lemma continuous_maxwellian' : Continuous (maxwellian a.mass kB T n u) := by
  unfold maxwellian
  fun_prop

/-- The product of a Maxwellian and a function of polynomial growth is integrable. -/
lemma integrable_maxwellian_mul (hT : 0 < (T : ℝ)) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Measurable g) (hgb : HasPolynomialGrowth g) :
    Integrable fun v => maxwellian a.mass kB T n u v * g v := by
  obtain ⟨k, C, hC, h1⟩ := hgb
  obtain ⟨G, D, hD, h2⟩ := exists_maxwellian_le a kB n u hT k
  refine (G.integrable.norm.const_mul (C * D)).mono'
    ((continuous_maxwellian' a kB n u).measurable.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  calc |maxwellian a.mass kB T n u v| * ‖g v‖ ≤ |maxwellian a.mass kB T n u v| *
      (C * (1 + ‖v‖) ^ k) := by gcongr; exact h1 v
    _ = C * ((1 + ‖v‖) ^ k * |maxwellian a.mass kB T n u v|) := by ring
    _ ≤ C * (D * ‖G v‖) := mul_le_mul_of_nonneg_left (h2 v) hC
    _ = C * D * ‖G v‖ := by ring

/-- An integral over two velocities with two Maxwellians converges if the other factor is bounded by
the inverse of the relative speed and powers of the two speeds. -/
lemma integrable_maxwellian_mul_kernel (hT : 0 < (T : ℝ))
    {F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Measurable F) {k : ℕ}
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p, ‖F p‖ ≤ C * ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k) * ‖p.1 - p.2‖⁻¹) :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 * F p := by
  obtain ⟨G, D, hD, h2⟩ := exists_maxwellian_le a kB n u hT k
  obtain ⟨G', D', hD', h2'⟩ := exists_maxwellian_le b kB n' u hT k
  have h3 := (continuous_maxwellian' a kB n u (T := T)).measurable
  have h4 := (continuous_maxwellian' b kB n' u (T := T)).measurable
  refine ((integrable_prod_inv_norm G G').const_mul (C * D * D')).mono'
    (((h3.comp measurable_fst).mul (h4.comp measurable_snd)).mul hF).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |maxwellian a.mass kB T n u p.1| * |maxwellian b.mass kB T n' u p.2| * ‖F p‖
        ≤ |maxwellian a.mass kB T n u p.1| * |maxwellian b.mass kB T n' u p.2| *
          (C * ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k) * ‖p.1 - p.2‖⁻¹) := by gcongr; exact hb p
    _ = C * ‖p.1 - p.2‖⁻¹ * (((1 + ‖p.1‖) ^ k * |maxwellian a.mass kB T n u p.1|) *
          ((1 + ‖p.2‖) ^ k * |maxwellian b.mass kB T n' u p.2|)) := by ring
    _ ≤ C * ‖p.1 - p.2‖⁻¹ * ((D * ‖G p.1‖) * (D' * ‖G' p.2‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (h2 _) (h2' _) (by positivity) (by positivity))
          (by positivity)
    _ = C * D * D' * (‖G p.1‖ * (‖p.1 - p.2‖⁻¹ * ‖G' p.2‖)) := by ring

/-- The integral with the Landau tensor between two vectors of polynomial growth converges. -/
lemma integrable_maxwellian_mul_inner_landauTensor (hT : 0 < (T : ℝ))
    {x y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hx : Measurable x) (hy : Measurable y) (hxb : HasPolynomialGrowth x)
    (hyb : HasPolynomialGrowth y) :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
        ⟪x p, landauTensor (p.1 - p.2) (y p)⟫_ℝ := by
  obtain ⟨k, C, hC, h1⟩ := hxb
  obtain ⟨l, D, hD, h2⟩ := hyb
  refine integrable_maxwellian_mul_kernel a b kB n n' u hT (k := k + l) (C := C * D) ?_
    (by positivity) fun p => ?_
  · simp only [landauTensor_apply]
    fun_prop
  · refine (norm_inner_le_norm _ _).trans ?_
    have h3 := (landauTensor (p.1 - p.2)).le_of_opNorm_le (norm_landauTensor_le (p.1 - p.2)) (y p)
    have h4 : 1 + ‖p‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      have h5 : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        rw [Prod.norm_def]
        exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    calc ‖x p‖ * ‖landauTensor (p.1 - p.2) (y p)‖
        ≤ (C * (1 + ‖p‖) ^ k) * (‖p.1 - p.2‖⁻¹ * (D * (1 + ‖p‖) ^ l)) :=
          mul_le_mul (h1 p) (h3.trans (mul_le_mul_of_nonneg_left (h2 p) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = C * D * (1 + ‖p‖) ^ (k + l) * ‖p.1 - p.2‖⁻¹ := by rw [pow_add]; ring
      _ ≤ C * D * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ (k + l) * ‖p.1 - p.2‖⁻¹ := by gcongr
      _ = _ := by rw [mul_pow]

/-- The difference of the gradients per unit mass is a measurable function of the velocities. -/
lemma measurable_collisionDifference {h k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : IsTrialFunction h) (hk : IsTrialFunction k) :
    Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      collisionDifference a b h k p.1 p.2 := by
  have h1 := (hh.contDiff.continuous_gradient one_ne_zero).measurable
  have h2 := (hk.contDiff.continuous_gradient one_ne_zero).measurable
  simp only [collisionDifference]
  fun_prop

/-- The difference of the gradients per unit mass has at most polynomial growth. -/
lemma hasPolynomialGrowth_collisionDifference {h k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : IsTrialFunction h) (hk : IsTrialFunction k) :
    HasPolynomialGrowth fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      collisionDifference a b h k p.1 p.2 := by
  have h1 := ((HasPolynomialGrowth.const (1 / a.mass)).smul hh.gradient_growth.comp_fst).add
    ((HasPolynomialGrowth.const (-(1 / b.mass))).smul hk.gradient_growth.comp_snd)
  simp only [neg_smul, ← sub_eq_add_neg] at h1
  exact h1

/-- The integrals of the form of the linearized operator converge for trial functions. -/
lemma integrable_collision_integrand (hT : 0 < (T : ℝ))
    {h h' k k' : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : IsTrialFunction h) (hh' : IsTrialFunction h')
    (hk : IsTrialFunction k) (hk' : IsTrialFunction k') :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
        ⟪collisionDifference a b h h' p.1 p.2,
          landauTensor (p.1 - p.2) (collisionDifference a b k k' p.1 p.2)⟫_ℝ := by
  exact integrable_maxwellian_mul_inner_landauTensor a b kB n n' u hT
    (measurable_collisionDifference a b hh hh') (measurable_collisionDifference a b hk hk')
    (hasPolynomialGrowth_collisionDifference a b hh hh')
    (hasPolynomialGrowth_collisionDifference a b hk hk')

end Convergence

/-!

## D. The bilinear forms

-/

section Forms

variable [Fintype ι] (s : ι → ChargedParticle) (κ : ι → ι → ℝ) (kB : BoltzmannConstant)
  {T : Temperature} (hT : 0 < (T : ℝ)) (n : ι → ℝ) (u : EuclideanSpace ℝ (Fin 3))

/-- The pairing `∑ ∫ M_a h_a k_a dv` of two perturbations of the Maxwellians `M_a`. -/
noncomputable def velocityPairing : trialSpace ι →ₗ[ℝ] trialSpace ι →ₗ[ℝ] ℝ :=
  have hi (h k : trialSpace ι) (a : ι) : Integrable fun v =>
      maxwellian (s a).mass kB T (n a) u v * (h.1 a v * k.1 a v) :=
    integrable_maxwellian_mul _ _ _ _ hT ((h.2 a).mul (k.2 a)).contDiff.continuous.measurable
      ((h.2 a).mul (k.2 a)).growth
  LinearMap.mk₂ ℝ (fun h k => ∑ a, ∫ v, maxwellian (s a).mass kB T (n a) u v * (h.1 a v * k.1 a v))
    (fun h h' k => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_add (hi h k a) (hi h' k a)]
      congr 1
      funext v
      simp only [Submodule.coe_add, Pi.add_apply]
      ring)
    (fun c h k => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_const_mul]
      congr 1
      funext v
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun h k k' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_add (hi h k a) (hi h k' a)]
      congr 1
      funext v
      simp only [Submodule.coe_add, Pi.add_apply]
      ring)
    (fun c h k => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_const_mul]
      congr 1
      funext v
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- The value of the pairing. -/
lemma velocityPairing_apply (h k : trialSpace ι) : velocityPairing s kB hT n u h k =
    ∑ a, ∫ v, maxwellian (s a).mass kB T (n a) u v * (h.1 a v * k.1 a v) := rfl

/-- The pairing is symmetric. -/
lemma velocityPairing_comm (h k : trialSpace ι) :
    velocityPairing s kB hT n u h k = velocityPairing s kB hT n u k h := by
  simp only [velocityPairing_apply, mul_comm (h.1 _ _)]

/-- The form of the linearized operator is additive in its first argument. -/
lemma linearizedCollisionForm_add_left (hT : 0 < (T : ℝ)) (h h' k : trialSpace ι) :
    linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) (h + h').1 k.1 =
      linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) h.1 k.1 +
        linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) h'.1 k.1 := by
  have hd (a b : ι) (v v' : EuclideanSpace ℝ (Fin 3)) :
      collisionDifference (s a) (s b) ((h + h').1 a) ((h + h').1 b) v v' =
        collisionDifference (s a) (s b) (h.1 a) (h.1 b) v v' +
          collisionDifference (s a) (s b) (h'.1 a) (h'.1 b) v v' := by
    have h1 (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : gradient ((h + h').1 a) v =
        gradient (h.1 a) v + gradient (h'.1 a) v := (h.2 a).gradient_add (h'.2 a) v
    simp only [collisionDifference, h1, smul_add]
    abel
  simp only [linearizedCollisionForm, hd, inner_add_left, mul_add]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_add
    (integrable_collision_integrand _ _ _ _ _ _ hT (h.2 a) (h.2 b) (k.2 a) (k.2 b))
    (integrable_collision_integrand _ _ _ _ _ _ hT (h'.2 a) (h'.2 b) (k.2 a) (k.2 b)), mul_add]

/-- The form of the linearized operator is homogeneous in its first argument. -/
lemma linearizedCollisionForm_smul_left (c : ℝ) (h k : trialSpace ι) :
    linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) (c • h).1 k.1 =
      c • linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) h.1 k.1 := by
  have hd (a b : ι) (v v' : EuclideanSpace ℝ (Fin 3)) :
      collisionDifference (s a) (s b) ((c • h).1 a) ((c • h).1 b) v v' =
        c • collisionDifference (s a) (s b) (h.1 a) (h.1 b) v v' := by
    have h1 (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : gradient ((c • h).1 a) v =
        c • gradient (h.1 a) v := (h.2 a).gradient_const_mul c v
    simp only [collisionDifference, h1, smul_sub, smul_comm c]
  simp only [linearizedCollisionForm, hd, real_inner_smul_left, mul_left_comm _ c,
    integral_const_mul, ← Finset.mul_sum, smul_eq_mul]

/-- The bilinear form of the linearized collision operator for Maxwellians `M_a` with the common
temperature `T` and mean velocity `u`, on the space of the trial functions. -/
noncomputable def collisionForm : trialSpace ι →ₗ[ℝ] trialSpace ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun h k => linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) h.1 k.1)
    (fun h h' k => linearizedCollisionForm_add_left s κ kB n u hT h h' k)
    (fun c h k => linearizedCollisionForm_smul_left s κ kB n u c h k)
    (fun h k k' => by
      simp only [linearizedCollisionForm_comm s κ _ h.1]
      exact linearizedCollisionForm_add_left s κ kB n u hT k k' h)
    (fun c h k => by
      simp only [linearizedCollisionForm_comm s κ _ h.1]
      exact linearizedCollisionForm_smul_left s κ kB n u c k h)

/-- The value of the form of the linearized operator. -/
lemma collisionForm_apply (h k : trialSpace ι) : collisionForm s κ kB hT n u h k =
    linearizedCollisionForm s κ (fun a => maxwellian (s a).mass kB T (n a) u) h.1 k.1 := rfl

/-- The form of the linearized operator is symmetric. -/
lemma collisionForm_comm (h k : trialSpace ι) :
    collisionForm s κ kB hT n u h k = collisionForm s κ kB hT n u k h :=
  linearizedCollisionForm_comm s κ _ h.1 k.1

/-!

## E. Positivity and the collision invariants

-/

variable {n}

/-- The pairing is positive definite. -/
lemma velocityPairing_self_pos (hn : ∀ a, 0 < n a) {h : trialSpace ι} (h0 : h ≠ 0) :
    0 < velocityPairing s kB hT n u h h := by
  have hpos (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : 0 < maxwellian (s a).mass kB T (n a) u v :=
    ((s a).isAdmissibleDensity_maxwellian kB hT (hn a) u).pos v
  have hnn (a : ι) : 0 ≤ ∫ v, maxwellian (s a).mass kB T (n a) u v * (h.1 a v * h.1 a v) :=
    integral_nonneg fun v => mul_nonneg (hpos a v).le (mul_self_nonneg _)
  rw [velocityPairing_apply]
  refine (Finset.sum_nonneg fun a _ => hnn a).lt_of_ne fun h1 => h0 (Subtype.ext ?_)
  funext a v
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn a).mp h1.symm a (Finset.mem_univ a)
  have hc := (h.2 a).contDiff.continuous
  have hMc := ((s a).isAdmissibleDensity_maxwellian kB hT (hn a) u).contDiff.continuous
  rw [integral_eq_zero_iff_of_nonneg
    (fun v => mul_nonneg (hpos a v).le (mul_self_nonneg _))
    (integrable_maxwellian_mul _ _ _ _ hT (hc.mul hc).measurable
      ((h.2 a).mul (h.2 a)).growth)] at h2
  have h3 := congrFun ((hMc.mul (hc.mul hc)).ae_eq_iff_eq volume continuous_const |>.mp h2) v
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (hpos a v).ne')

variable {κ}

/-- The quadratic form of the linearized operator is not positive. -/
lemma collisionForm_self_nonpos (hn : ∀ a, 0 < n a) (hκ : ∀ a b, 0 ≤ κ a b) (h : trialSpace ι) :
    collisionForm s κ kB hT n u h h ≤ 0 :=
  linearizedCollisionForm_self_nonpos hκ
    (fun a => ((s a).isAdmissibleDensity_maxwellian kB hT (hn a) u).pos) h.1

/-- The subspace of the collision invariants. -/
noncomputable def invariantSpace : Submodule ℝ (trialSpace ι) :=
  (LinearMap.range (collisionInvariant s)).comap (trialSpace ι).subtype

/-- If the interactions connect all species, then the quadratic form of the linearized operator
vanishes exactly for the collision invariants. -/
lemma collisionForm_self_eq_zero_iff {G : SimpleGraph ι} (hG : G.Connected)
    (hn : ∀ a, 0 < n a) (hκ : ∀ a b, 0 ≤ κ a b) (hκG : ∀ a b, (a = b ∨ G.Adj a b) → 0 < κ a b)
    (h : trialSpace ι) : collisionForm s κ kB hT n u h h = 0 ↔ h ∈ invariantSpace s :=
  linearizedCollisionForm_self_eq_zero_iff hG hκ hκG
    (fun a => ((s a).isAdmissibleDensity_maxwellian kB hT (hn a) u).pos)
    (fun a => ((s a).isAdmissibleDensity_maxwellian kB hT (hn a) u).contDiff.continuous)
    (fun a => (h.2 a).contDiff)
    fun a b => integrable_collision_integrand _ _ _ _ _ _ hT (h.2 a) (h.2 b) (h.2 a) (h.2 b)

variable (n κ)

/-- The form of the linearized operator vanishes if one argument is a collision invariant. This
expresses the conservation of particles, momentum and energy. -/
lemma collisionForm_invariant {k : trialSpace ι} (hk : k ∈ invariantSpace s) (h : trialSpace ι) :
    collisionForm s κ kB hT n u h k = 0 := by
  obtain ⟨x, hx⟩ := hk
  have hx' : k.1 = collisionInvariant s x := hx.symm
  have hd (a b : ι) (v v' : EuclideanSpace ℝ (Fin 3)) : collisionDifference (s a) (s b)
      (collisionInvariant s x a) (collisionInvariant s x b) v v' = (2 * x.2.2) • (v - v') := by
    rw [collisionDifference, gradient_collisionInvariant, gradient_collisionInvariant, smul_smul,
      smul_smul, one_div_mul_cancel (s a).mass_ne_zero, one_div_mul_cancel (s b).mass_ne_zero,
      one_smul, one_smul, add_sub_add_left_eq_sub, smul_sub]
  rw [collisionForm_apply, hx']
  simp [linearizedCollisionForm, hd, landauTensor_apply_self]

end Forms

end Plasma
