/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.KineticEnergy
public import Alpha.KineticTheory.KineticEquation.BoundedVelocities
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
/-!

# Distribution functions that decay at large velocities

Conditions for finite velocity moments and for their differentiation.

## i. Overview

The moment `∫ g f dv` of a distribution function is finite if `f` decreases faster at large
velocities than `g` grows. In this file the rate of decrease is measured by a power of `1 + |v|`.
The distribution function and its first derivatives in time, position and velocity are assumed to be
bounded by `C (1 + |v|)⁻ᴺ`, with a constant `C` that may be chosen uniformly near every time and
position. This covers distribution functions that vanish above some speed, Maxwellians and
distributions with a power-law tail.

For a weight `g` that grows at most as `(1 + |v|)ᵏ`, with `k + 4 ≤ N`, the moment exists in the
three-dimensional velocity space. It is a differentiable function of time and position, and its
derivatives are the moments of the derivatives. The condition is stated with powers of `1 + |v|`,
because the degree `k` of the weight has to be compared with the rate `N` of the decay. Mathlib has
`Function.HasTemperateGrowth`, which requires smoothness of every order and does not record the
degree.

## ii. Key results

- `KineticTheory.HasLocalPolynomialGrowth` : The growth with the velocity of a function of time,
  position and velocity and of its derivative.
- `KineticTheory.HasGrowthDegree` : The growth of a weight and of its derivative.
- `KineticTheory.HasDecayingVelocities` : The decay of a distribution function and of its
  derivatives.
- `KineticTheory.HasBoundedVelocities.hasDecayingVelocities` : Distribution functions that vanish
  above a speed limit decay at every rate.
- `KineticTheory.HasDecayingVelocities.integrable_mul` : The existence of moments.
- `KineticTheory.HasDecayingVelocities.hasFDerivAt_moment` : The derivative of a moment in time and
  position.

## iii. Table of contents

- A. Functions of polynomial growth
- B. Decaying distribution functions
- C. The existence of moments
- D. Derivatives of moments

## iv. References

* None.
-/

@[expose] public section

namespace KineticTheory

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace MeasureTheory Filter Topology

/-!

## A. Functions of polynomial growth

-/

/-- The function `h` of time, position and velocity is continuously differentiable. The function
and its derivative are bounded by a multiple of `(1 + |v|)ᵏ`, uniformly in a neighbourhood of every
time and position. -/
structure HasLocalPolynomialGrowth (h : Time × Space × EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) :
    Prop where
  /-- The function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 h
  /-- Near every time and position, the function and its derivative are bounded by `C (1 + ‖v‖)ᵏ`.
  -/
  exists_bound : ∀ q : Time × Space, ∃ C, ∀ᶠ p in 𝓝 q, ∀ v : EuclideanSpace ℝ (Fin 3),
    |h (p.1, p.2, v)| ≤ C * (1 + ‖v‖) ^ k ∧ ‖fderiv ℝ h (p.1, p.2, v)‖ ≤ C * (1 + ‖v‖) ^ k

namespace HasLocalPolynomialGrowth

variable {a b h : Time × Space × EuclideanSpace ℝ (Fin 3) → ℝ} {k l : ℕ}

/-- The bounds hold near every time and position with a nonnegative constant. -/
lemma exists_nonneg_bound (ha : HasLocalPolynomialGrowth a k) (q : Time × Space) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 q, ∀ v : EuclideanSpace ℝ (Fin 3),
      |a (p.1, p.2, v)| ≤ C * (1 + ‖v‖) ^ k ∧
        ‖fderiv ℝ a (p.1, p.2, v)‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨C, hC⟩ := ha.exists_bound q
  refine ⟨C, ?_, hC⟩
  simpa using (abs_nonneg _).trans (hC.self_of_nhds 0).1

/-- A bound by a power implies the bound by a larger power. -/
lemma mono (ha : HasLocalPolynomialGrowth a k) (hkl : k ≤ l) : HasLocalPolynomialGrowth a l := by
  refine ⟨ha.contDiff, fun q => ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha.exists_nonneg_bound q
  refine ⟨C, hC.mono fun p hp v => ?_⟩
  have h1 : C * (1 + ‖v‖) ^ k ≤ C * (1 + ‖v‖) ^ l :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg v]) hkl) hC0
  exact ⟨(hp v).1.trans h1, (hp v).2.trans h1⟩

/-- A function of time and position alone is bounded in the velocity. -/
lemma of_timeSpace {c : Time × Space → ℝ} (hc : ContDiff ℝ 1 c) :
    HasLocalPolynomialGrowth (fun z => c (z.1, z.2.1)) 0 := by
  let L : Time × Space × EuclideanSpace ℝ (Fin 3) →L[ℝ] Time × Space :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hd (p : Time × Space) (v : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => c (z.1, z.2.1))
        ((fderiv ℝ c p).comp L) (p.1, p.2, v) :=
    HasFDerivAt.comp (g := c) (f := L) (p.1, p.2, v)
      (hc.differentiable one_ne_zero p).hasFDerivAt L.hasFDerivAt
  refine ⟨hc.comp L.contDiff, fun q => ⟨max (|c q| + 1) ((‖fderiv ℝ c q‖ + 1) * ‖L‖), ?_⟩⟩
  have h1 : ∀ᶠ p in 𝓝 q, |c p| < |c q| + 1 :=
    hc.continuous.abs.continuousAt.eventually_lt continuousAt_const (by linarith)
  have h2 : ∀ᶠ p in 𝓝 q, ‖fderiv ℝ c p‖ < ‖fderiv ℝ c q‖ + 1 :=
    (hc.continuous_fderiv one_ne_zero).norm.continuousAt.eventually_lt continuousAt_const
      (by linarith)
  filter_upwards [h1, h2] with p hp1 hp2 v
  rw [(hd p v).fderiv, pow_zero, mul_one]
  exact ⟨hp1.le.trans (le_max_left _ _), (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hp2.le (norm_nonneg _)).trans (le_max_right _ _))⟩

/-- The components of the velocity grow linearly. -/
lemma apply (i : Fin 3) : HasLocalPolynomialGrowth (fun z => z.2.2 i) 1 := by
  let L : Time × Space × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨L.contDiff, fun q => ⟨max 1 ‖L‖, Eventually.of_forall fun p v => ?_⟩⟩
  have hd : fderiv ℝ (fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => z.2.2 i)
      (p.1, p.2, v) = L := L.hasFDerivAt.fderiv
  have h3 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  have h4 : 1 * (1 + ‖v‖) ≤ max 1 ‖L‖ * (1 + ‖v‖) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [hd, pow_one]
  refine ⟨by linarith, (le_max_right 1 ‖L‖).trans ?_⟩
  exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (by linarith [norm_nonneg v])

/-- The sum of two functions. -/
lemma add (ha : HasLocalPolynomialGrowth a k) (hb : HasLocalPolynomialGrowth b k) :
    HasLocalPolynomialGrowth (fun z => a z + b z) k := by
  refine ⟨ha.contDiff.add hb.contDiff, fun q => ?_⟩
  obtain ⟨C, hC⟩ := ha.exists_bound q
  obtain ⟨D, hD⟩ := hb.exists_bound q
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with p hp1 hp2 v
  rw [fderiv_fun_add (ha.contDiff.differentiable one_ne_zero _)
    (hb.contDiff.differentiable one_ne_zero _), add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add (hp1 v).1 (hp2 v).1),
    (norm_add_le _ _).trans (add_le_add (hp1 v).2 (hp2 v).2)⟩

/-- The degrees of growth add in a product. -/
lemma mul (ha : HasLocalPolynomialGrowth a k) (hb : HasLocalPolynomialGrowth b l) :
    HasLocalPolynomialGrowth (fun z => a z * b z) (k + l) := by
  refine ⟨ha.contDiff.mul hb.contDiff, fun q => ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha.exists_nonneg_bound q
  obtain ⟨D, hD0, hD⟩ := hb.exists_nonneg_bound q
  refine ⟨2 * (C * D), ?_⟩
  filter_upwards [hC, hD] with p hp1 hp2 v
  have key {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : r ≤ C * (1 + ‖v‖) ^ k)
      (h2 : s ≤ D * (1 + ‖v‖) ^ l) : r * s ≤ C * D * (1 + ‖v‖) ^ (k + l) := by
    calc r * s ≤ (C * (1 + ‖v‖) ^ k) * (D * (1 + ‖v‖) ^ l) :=
          mul_le_mul h1 h2 hs (hr.trans h1)
      _ = _ := by ring
  have h0 : 0 ≤ C * D * (1 + ‖v‖) ^ (k + l) := by positivity
  constructor
  · rw [abs_mul]
    linarith [key (abs_nonneg _) (abs_nonneg _) (hp1 v).1 (hp2 v).1]
  · rw [fderiv_fun_mul (ha.contDiff.differentiable one_ne_zero _)
      (hb.contDiff.differentiable one_ne_zero _)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |b _|]
    linarith [key (abs_nonneg _) (norm_nonneg _) (hp1 v).1 (hp2 v).2,
      key (norm_nonneg _) (abs_nonneg _) (hp1 v).2 (hp2 v).1]

end HasLocalPolynomialGrowth

/-- The function `g` of the velocity is continuously differentiable and, together with its
derivative, bounded by a multiple of `(1 + |v|)ᵏ`. This is the growth of `g` as a function of time,
position and velocity that depends on the velocity only. -/
def HasGrowthDegree (g : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) : Prop :=
  HasLocalPolynomialGrowth (fun z => g z.2.2) k

namespace HasGrowthDegree

variable {g h : EuclideanSpace ℝ (Fin 3) → ℝ} {k l : ℕ}

/-- A weight of polynomial growth is continuously differentiable. -/
lemma contDiff (hg : HasGrowthDegree g k) : ContDiff ℝ 1 g :=
  (HasLocalPolynomialGrowth.contDiff hg).comp
    (f := fun v : EuclideanSpace ℝ (Fin 3) => ((0 : Time), (0 : Space), v))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The weight and its derivative are bounded by `C (1 + ‖v‖)ᵏ`. -/
lemma exists_bound (hg : HasGrowthDegree g k) :
    ∃ C, ∀ v, |g v| ≤ C * (1 + ‖v‖) ^ k ∧ ‖fderiv ℝ g v‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨C, hC⟩ := HasLocalPolynomialGrowth.exists_bound hg (0, 0)
  refine ⟨C, fun v => ⟨(hC.self_of_nhds v).1, le_trans ?_ (hC.self_of_nhds v).2⟩⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Time × Space × EuclideanSpace ℝ (Fin 3) :=
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Time).prod
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ _))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simp [L, Prod.norm_def]
  have hd : HasFDerivAt g ((fderiv ℝ (fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => g z.2.2)
      ((0 : Time), (0 : Space), v)).comp L) v :=
    HasFDerivAt.comp (g := fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => g z.2.2) (f := L) v
      ((HasLocalPolynomialGrowth.contDiff hg).differentiable one_ne_zero _).hasFDerivAt
      L.hasFDerivAt
  rw [hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hL)

/-- A bound by a power implies the bound by a larger power. -/
lemma mono (hg : HasGrowthDegree g k) (hkl : k ≤ l) : HasGrowthDegree g l :=
  HasLocalPolynomialGrowth.mono hg hkl

/-- Constants are bounded. -/
lemma const (c : ℝ) : HasGrowthDegree (fun _ => c) 0 :=
  HasLocalPolynomialGrowth.of_timeSpace (c := fun _ => c) contDiff_const

/-- The components of the velocity grow linearly. -/
lemma apply (i : Fin 3) : HasGrowthDegree (fun v => v i) 1 := HasLocalPolynomialGrowth.apply i

/-- The sum of two weights. -/
lemma add (hg : HasGrowthDegree g k) (hh : HasGrowthDegree h k) :
    HasGrowthDegree (fun v => g v + h v) k := HasLocalPolynomialGrowth.add hg hh

/-- The degrees of growth add in a product. -/
lemma mul (hg : HasGrowthDegree g k) (hh : HasGrowthDegree h l) :
    HasGrowthDegree (fun v => g v * h v) (k + l) := HasLocalPolynomialGrowth.mul hg hh

/-- The components of the velocity relative to a fixed velocity grow linearly. -/
lemma apply_sub (i : Fin 3) (a : ℝ) : HasGrowthDegree (fun v => v i - a) 1 := by
  simpa only [sub_eq_add_neg] using (apply i).add ((const (-a)).mono zero_le_one)

/-- The product of a weight and a constant. -/
lemma const_mul (hg : HasGrowthDegree g k) (c : ℝ) :
    HasGrowthDegree (fun v => c * g v) k := by
  simpa using (const c).mul hg

/-- The product of a weight and a component of the velocity. -/
lemma mul_apply (hg : HasGrowthDegree g k) (i : Fin 3) :
    HasGrowthDegree (fun v => g v * v i) (k + 1) := hg.mul (apply i)

/-- The kinetic energy of a particle grows quadratically. -/
lemma kineticEnergy (s : ChargedParticle) : HasGrowthDegree s.kineticEnergy 2 := by
  have h (i : Fin 3) := ((apply i).mul (apply i)).const_mul (s.mass / 2)
  have he : s.kineticEnergy = fun v => s.mass / 2 * (v 0 * v 0) + s.mass / 2 * (v 1 * v 1) +
      s.mass / 2 * (v 2 * v 2) := by
    funext v
    rw [ChargedParticle.kineticEnergy, ← real_inner_self_eq_norm_sq, inner_eq_three]
    ring
  rw [he]
  exact ((h 0).add (h 1)).add (h 2)

end HasGrowthDegree

/-!

## B. Decaying distribution functions

-/

/-- The distribution function `f(t, x, v)` is continuously differentiable. The function and its
derivative are bounded by a multiple of `(1 + |v|)⁻ᴺ`, uniformly in a neighbourhood of every time
and position. -/
structure HasDecayingVelocities (f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (N : ℕ) :
    Prop where
  /-- The distribution function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 ↿f
  /-- Near every time and position, the distribution function and its derivative are bounded by
  `C (1 + ‖v‖)⁻ᴺ`. -/
  exists_bound : ∀ q : Time × Space, ∃ C, ∀ᶠ p in 𝓝 q, ∀ v : EuclideanSpace ℝ (Fin 3),
    |f p.1 p.2 v| ≤ C * ((1 + ‖v‖) ^ N)⁻¹ ∧
      ‖fderiv ℝ ↿f (p.1, p.2, v)‖ ≤ C * ((1 + ‖v‖) ^ N)⁻¹

/-- A distribution function with a speed limit at every time decays at every rate. -/
lemma HasBoundedVelocities.hasDecayingVelocities
    {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ} (h : HasBoundedVelocities f R)
    (N : ℕ) : HasDecayingVelocities f N := by
  refine ⟨h.contDiff, fun q => ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall q.1 1).exists_bound_of_continuousOn
    h.continuous_limit.continuousOn
  have hK : IsCompact (Metric.closedBall q 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) M) :=
    (isCompact_closedBall q 1).prod (isCompact_closedBall 0 M)
  have hj : Continuous fun z : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      (z.1.1, z.1.2, z.2) := by fun_prop
  have hw : Continuous fun z : (Time × Space) × EuclideanSpace ℝ (Fin 3) => (1 + ‖z.2‖) ^ N := by
    fun_prop
  have hf0 : Continuous fun z : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      f z.1.1 z.1.2 z.2 := h.contDiff.continuous.comp hj
  have hf1 : Continuous fun z : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      ‖fderiv ℝ ↿f (z.1.1, z.1.2, z.2)‖ :=
    ((h.contDiff.continuous_fderiv one_ne_zero).comp hj).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z => (1 + ‖z.2‖) ^ N *
    f z.1.1 z.1.2 z.2) (hw.mul hf0).continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun z => (1 + ‖z.2‖) ^ N *
    ‖fderiv ℝ ↿f (z.1.1, z.1.2, z.2)‖) (hw.mul hf1).continuousOn
  refine ⟨max 0 (max C D), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds q one_pos] with p hp v
  have hpos : 0 < (1 + ‖v‖) ^ N := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, le_div_iff₀ hpos]
  have hRM : R p.1 ≤ M := (le_abs_self _).trans (hM p.1
    ((le_max_left _ _).trans (Metric.mem_closedBall.mp hp)))
  rcases le_or_gt ‖v‖ M with hv | hv
  · have hm : (p, v) ∈ Metric.closedBall q 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) M := ⟨hp, by simpa using hv⟩
    have h1 := hC _ hm
    have h2 := hD _ hm
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at h1
    rw [norm_mul, Real.norm_eq_abs, norm_norm, abs_of_pos hpos] at h2
    constructor
    · rw [mul_comm]
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [mul_comm]
      exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hz : ↿f =ᶠ[𝓝 (p.1, p.2, v)] fun _ => 0 := by
      have ho : IsOpen {z : Time × Space × EuclideanSpace ℝ (Fin 3) | R z.1 < ‖z.2.2‖} :=
        isOpen_lt (h.continuous_limit.comp continuous_fst) (by fun_prop)
      filter_upwards [ho.mem_nhds (hRM.trans_lt hv)] with z hz
      exact h.eq_zero z.1 z.2.1 z.2.2 hz
    have h0 : fderiv ℝ ↿f (p.1, p.2, v) = 0 := by
      rw [hz.fderiv_eq]
      simp
    rw [h.eq_zero _ _ _ (hRM.trans_lt hv), h0]
    simp

namespace HasDecayingVelocities

variable {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {N M k : ℕ}
  {g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Decay at some rate implies decay at every smaller rate. -/
lemma mono (h : HasDecayingVelocities f N) (hMN : M ≤ N) : HasDecayingVelocities f M := by
  refine ⟨h.contDiff, fun q => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound q
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC.self_of_nhds 0).1
  refine ⟨C, hC.mono fun p hp v => ?_⟩
  have h1 : C * ((1 + ‖v‖) ^ N)⁻¹ ≤ C * ((1 + ‖v‖) ^ M)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [norm_nonneg v]) hMN)) hC0
  exact ⟨(hp v).1.trans h1, (hp v).2.trans h1⟩

/-- The distribution function at fixed time and position is continuously differentiable. -/
lemma contDiff_velocity (h : HasDecayingVelocities f N) (t : Time) (x : Space) :
    ContDiff ℝ 1 (f t x) :=
  h.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-!

## C. The existence of moments

-/

/-- The function `(1 + |v|)⁻⁴` is integrable on the three-dimensional velocity space. -/
lemma _root_.KineticTheory.integrable_inv_one_add_norm_pow_four :
    Integrable fun v : EuclideanSpace ℝ (Fin 3) => ((1 + ‖v‖) ^ 4)⁻¹ := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (r := 4)
    (by simp; norm_num)
  refine h.congr (Eventually.of_forall fun v => ?_)
  have h0 : 0 ≤ 1 + ‖v‖ := by positivity
  simp only [Real.rpow_neg h0]
  norm_cast

/-- A product of a function that grows as `(1 + |v|)ᵏ` and a function that decays as
`(1 + |v|)⁻ᴺ` is bounded by a multiple of `(1 + |v|)⁻⁴` if `k + 4 ≤ N`. -/
lemma _root_.KineticTheory.mul_le_inv_one_add_norm_pow_four (hkN : k + 4 ≤ N) {a b C D : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b) {v : EuclideanSpace ℝ (Fin 3)} (h1 : a ≤ C * (1 + ‖v‖) ^ k)
    (h2 : b ≤ D * ((1 + ‖v‖) ^ N)⁻¹) : a * b ≤ C * D * ((1 + ‖v‖) ^ 4)⁻¹ := by
  have hr : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hr0 : 0 < 1 + ‖v‖ := by linarith
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (ha.trans h1) (by positivity)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hb.trans h2) (by positivity)
  calc a * b ≤ (C * (1 + ‖v‖) ^ k) * (D * ((1 + ‖v‖) ^ N)⁻¹) := mul_le_mul h1 h2 hb (ha.trans h1)
    _ = C * D * ((1 + ‖v‖) ^ k * ((1 + ‖v‖) ^ N)⁻¹) := by ring
    _ ≤ C * D * ((1 + ‖v‖) ^ 4)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hD)
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hr hkN

/-- The moments of the distribution function with weights of polynomial growth exist. -/
lemma integrable_mul (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) : Integrable fun v => g v * f t x v := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨D, hD⟩ := h.exists_bound (t, x)
  refine (integrable_inv_one_add_norm_pow_four.const_mul (C * D)).mono'
    (hg.contDiff.continuous.mul (h.contDiff_velocity t x).continuous).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul]
  exact mul_le_inv_one_add_norm_pow_four hkN (norm_nonneg _) (norm_nonneg _) (hC v).1
    (hD.self_of_nhds v).1

/-- The moments with the derivative of a weight exist. -/
lemma integrable_fderiv_mul (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun v => fderiv ℝ g v w * f t x v := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨D, hD⟩ := h.exists_bound (t, x)
  refine (integrable_inv_one_add_norm_pow_four.const_mul (C * ‖w‖ * D)).mono'
    (((hg.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (h.contDiff_velocity t x).continuous).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_mul]
  refine mul_le_inv_one_add_norm_pow_four hkN (norm_nonneg _) (norm_nonneg _) ?_
    (hD.self_of_nhds v).1
  calc ‖fderiv ℝ g v w‖ ≤ ‖fderiv ℝ g v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (1 + ‖v‖) ^ k * ‖w‖ := mul_le_mul_of_nonneg_right (hC v).2 (norm_nonneg _)
    _ = _ := by ring

/-- The velocity derivative of the distribution function in terms of the derivative in all
variables. -/
lemma fderiv_velocity (h : HasDecayingVelocities f N) (t : Time) (x : Space)
    (v w : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (f t x) v w = fderiv ℝ ↿f (t, x, v) (0, 0, w) := by
  have hd : HasFDerivAt (f t x) ((fderiv ℝ ↿f (t, x, v)).comp
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Time).prod
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ _)))) v :=
    HasFDerivAt.comp (f := fun v => (t, x, v)) v
      (h.contDiff.differentiable one_ne_zero _).hasFDerivAt ((hasFDerivAt_const t v).prodMk
        ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
  rw [hd.fderiv]
  rfl

/-- The moments of the velocity derivative of the distribution function exist. -/
lemma integrable_mul_fderiv (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun v => g v * fderiv ℝ (f t x) v w := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨D, hD⟩ := h.exists_bound (t, x)
  have hw : ‖((0 : Time), (0 : Space), w)‖ = ‖w‖ := by simp [Prod.norm_def]
  refine (integrable_inv_one_add_norm_pow_four.const_mul (C * (D * ‖w‖))).mono'
    (hg.contDiff.continuous.mul (((h.contDiff_velocity t x).continuous_fderiv
      one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul]
  refine mul_le_inv_one_add_norm_pow_four hkN (norm_nonneg _) (norm_nonneg _) (hC v).1 ?_
  rw [h.fderiv_velocity]
  calc ‖fderiv ℝ ↿f (t, x, v) (0, 0, w)‖
      ≤ ‖fderiv ℝ ↿f (t, x, v)‖ * ‖((0 : Time), (0 : Space), w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ D * ((1 + ‖v‖) ^ N)⁻¹ * ‖w‖ := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right (hD.self_of_nhds v).2 (norm_nonneg _)
    _ = _ := by ring

/-!

## D. Derivatives of moments

-/

/-- The inclusion `(τ, ξ) ↦ (τ, ξ, 0)` of the increments of time and position in those of all
variables of a distribution function. -/
noncomputable def timeSpaceInclusion :
    Time × Space →L[ℝ] Time × Space × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ Time Space).prod ((ContinuousLinearMap.snd ℝ Time Space).prod 0)

/-- The inclusion maps the pair of a time and a position to the same point with the velocity zero.
-/
private lemma incl_apply (p : Time × Space) : timeSpaceInclusion p = (p.1, p.2, 0) := rfl

/-- The inclusion of time and position in the space of time, position and velocity has at most the
norm one. -/
private lemma norm_incl_le : ‖timeSpaceInclusion‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simp [incl_apply, Prod.norm_def]

/-- The derivative of the product of a weight and the distribution function with respect to time and
position at a fixed velocity. -/
private lemma hasFDerivAt_parameter (h : HasDecayingVelocities f N) (p : Time × Space)
    (v : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun p : Time × Space => g v * f p.1 p.2 v)
      (g v • (fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion) p :=
  (HasFDerivAt.comp (f := fun p : Time × Space => (p.1, p.2, v)) p
    (h.contDiff.differentiable one_ne_zero _).hasFDerivAt
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const v p)))).const_mul (g v)

/-- The derivative with respect to time and position of the weighted distribution function is
continuous in the velocity. -/
private lemma continuous_parameter (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (p : Time × Space) :
    Continuous fun v => g v • (fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion :=
  hg.contDiff.continuous.smul (((h.contDiff.continuous_fderiv one_ne_zero).comp
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => (p.1, p.2, v))).clm_comp
      continuous_const)

/-- The derivative with respect to time and position of the weighted distribution function is at
most `C D / (1 + ‖v‖)⁴`, if `C` and `D` are the constants in the bounds for the weight and for the
derivative of the distribution function. -/
private lemma norm_parameter_le (hkN : k + 4 ≤ N) {C D : ℝ} {p : Time × Space}
    {v : EuclideanSpace ℝ (Fin 3)} (hC : |g v| ≤ C * (1 + ‖v‖) ^ k)
    (hD : ‖fderiv ℝ ↿f (p.1, p.2, v)‖ ≤ D * ((1 + ‖v‖) ^ N)⁻¹) :
    ‖g v • (fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion‖ ≤ C * D * ((1 + ‖v‖) ^ 4)⁻¹ := by
  rw [norm_smul]
  refine mul_le_inv_one_add_norm_pow_four hkN (norm_nonneg _) (norm_nonneg _) hC ?_
  calc ‖(fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion‖
      ≤ ‖fderiv ℝ ↿f (p.1, p.2, v)‖ * ‖timeSpaceInclusion‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ ↿f (p.1, p.2, v)‖ * 1 :=
      mul_le_mul_of_nonneg_left norm_incl_le (norm_nonneg _)
    _ ≤ _ := by rwa [mul_one]

/-- The derivative with respect to time and position of the weighted distribution function is
integrable over the velocities. -/
private lemma integrable_parameter (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (p : Time × Space) :
    Integrable fun v => g v • (fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨D, hD⟩ := h.exists_bound p
  exact (integrable_inv_one_add_norm_pow_four.const_mul (C * D)).mono'
    (h.continuous_parameter hg p).aestronglyMeasurable
    (Eventually.of_forall fun v => norm_parameter_le hkN (hC v).1 (hD.self_of_nhds v).2)

/-- A moment is a differentiable function of time and position. Its derivative is the integral of
the derivative. -/
lemma hasFDerivAt_moment (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (q : Time × Space) :
    HasFDerivAt (fun p : Time × Space => ∫ v, g v * f p.1 p.2 v)
      (∫ v, g v • (fderiv ℝ ↿f (q.1, q.2, v)).comp timeSpaceInclusion) q := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨D, hD⟩ := h.exists_bound q
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (p : Time × Space) v => g v * f p.1 p.2 v)
    (F' := fun p v => g v • (fderiv ℝ ↿f (p.1, p.2, v)).comp timeSpaceInclusion)
    (bound := fun v => C * D * ((1 + ‖v‖) ^ 4)⁻¹) hD
    (Eventually.of_forall fun p =>
      (h.integrable_mul hg hkN p.1 p.2).aestronglyMeasurable)
    (h.integrable_mul hg hkN q.1 q.2) (h.continuous_parameter hg q).aestronglyMeasurable
    (Eventually.of_forall fun v p hp => norm_parameter_le hkN (hC v).1 (hp v).2)
    (integrable_inv_one_add_norm_pow_four.const_mul _)
    (Eventually.of_forall fun v p _ => h.hasFDerivAt_parameter p v)

/-- A moment is a differentiable function of time. -/
lemma differentiable_moment_time (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (x : Space) : Differentiable ℝ fun t => ∫ v, g v * f t x v := fun t =>
  (HasFDerivAt.comp (g := fun p : Time × Space => ∫ v, g v * f p.1 p.2 v)
    (f := fun t => (t, x)) t (h.hasFDerivAt_moment hg hkN (t, x))
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))).differentiableAt

/-- A moment is a differentiable function of position. -/
lemma differentiable_moment_space (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) : Differentiable ℝ fun x => ∫ v, g v * f t x v := fun x =>
  (HasFDerivAt.comp (g := fun p : Time × Space => ∫ v, g v * f p.1 p.2 v)
    (f := fun x => (t, x)) x (h.hasFDerivAt_moment hg hkN (t, x))
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).differentiableAt

/-- The weighted time derivative of the distribution function as a component of the derivative with
respect to time and position. -/
private lemma mul_deriv_time (h : HasDecayingVelocities f N) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) : g v * ∂ₜ (fun t => f t x v) t =
      (g v • (fderiv ℝ ↿f (t, x, v)).comp timeSpaceInclusion) (1, 0) := by
  have hd : HasFDerivAt (fun t => f t x v) _ t :=
    HasFDerivAt.comp (f := fun t => (t, x, v)) t
      (h.contDiff.differentiable one_ne_zero _).hasFDerivAt
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (x, v) t))
  rw [Time.deriv_eq, hd.fderiv]
  rfl

/-- The weighted derivative of the distribution function in the position as a component of the
derivative with respect to time and position. -/
private lemma mul_deriv_space (h : HasDecayingVelocities f N) (t : Time) (x : Space)
    (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : g v * ∂[j] (fun x => f t x v) x =
      (g v • (fderiv ℝ ↿f (t, x, v)).comp timeSpaceInclusion) (0, basis j) := by
  have hd : HasFDerivAt (fun x => f t x v) _ x :=
    HasFDerivAt.comp (f := fun x => (t, x, v)) x
      (h.contDiff.differentiable one_ne_zero _).hasFDerivAt
      ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)))
  rw [Space.deriv_eq, hd.fderiv]
  rfl

/-- The moments of the time derivative of the distribution function exist. -/
lemma integrable_mul_deriv_time (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) :
    Integrable fun v => g v * ∂ₜ (fun t => f t x v) t := by
  simp only [h.mul_deriv_time]
  exact (h.integrable_parameter hg hkN (t, x)).apply_continuousLinearMap _

/-- The moments of the space derivatives of the distribution function exist. -/
lemma integrable_mul_deriv_space (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) (j : Fin 3) :
    Integrable fun v => g v * ∂[j] (fun x => f t x v) x := by
  simp only [h.mul_deriv_space]
  exact (h.integrable_parameter hg hkN (t, x)).apply_continuousLinearMap _

/-- The time derivative of a moment is the moment of the time derivative. -/
lemma deriv_time_moment (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∫ v, g v * f t x v) t = ∫ v, g v * ∂ₜ (fun t => f t x v) t := by
  have hd := HasFDerivAt.comp (g := fun p : Time × Space => ∫ v, g v * f p.1 p.2 v)
    (f := fun t => (t, x)) t (h.hasFDerivAt_moment hg hkN (t, x))
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))
  simp only [h.mul_deriv_time]
  rw [← ContinuousLinearMap.integral_apply (h.integrable_parameter hg hkN (t, x)), Time.deriv_eq]
  exact congrArg (fun L => L 1) hd.fderiv

/-- The space derivative of a moment is the moment of the space derivative. -/
lemma deriv_space_moment (h : HasDecayingVelocities f N) (hg : HasGrowthDegree g k)
    (hkN : k + 4 ≤ N) (t : Time) (x : Space) (j : Fin 3) :
    ∂[j] (fun x => ∫ v, g v * f t x v) x = ∫ v, g v * ∂[j] (fun x => f t x v) x := by
  have hd := HasFDerivAt.comp (g := fun p : Time × Space => ∫ v, g v * f p.1 p.2 v)
    (f := fun x => (t, x)) x (h.hasFDerivAt_moment hg hkN (t, x))
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simp only [h.mul_deriv_space]
  rw [← ContinuousLinearMap.integral_apply (h.integrable_parameter hg hkN (t, x)), Space.deriv_eq]
  exact congrArg (fun L => L (basis j)) hd.fderiv

end HasDecayingVelocities

end KineticTheory
