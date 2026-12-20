/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.BouncePeriod
public import Alpha.Mathematics.ForMathlib.PlaneRotationAverage
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-!

# The adiabatic invariance of the bounce action

A bound on the change of the bounce action in a slowly varying potential.

## i. Overview

A particle of mass `m` oscillates along a field line in the effective potential `U(x, r)`, where the
parameter `r = ε t` changes slowly with time. The energy of the particle is not constant. This
module proves that the bounce action `J = ∮ m v dx`, evaluated at the instantaneous values of the
parameter and the energy, changes by at most a constant times `ε` during a time of the order of
`1 / ε`, in which the well changes by a finite amount.

The well is described by a coordinate `z` in which the potential is the sum of its minimum and
`z² / 2`. The position is a function of `z` and `r` with continuous second derivatives and with a
positive derivative in `z` for `|z| < Z`. A separatrix corresponds to a maximum of the potential,
where such a coordinate does not exist. The particle has an energy of at most `R² / 2` above the
minimum with `R < Z`, and this condition keeps the motion away from a separatrix.

With `p = √m v` the points `(z, p)` with the same energy form a circle. The frozen motion is a
rotation along the circle with variable speed. The rate of change of the action has average zero
over the frozen motion, and it is removed by a correction of the order of `ε`. The corrected action
has a rate of change of the order of `ε²`.

The constants are not given explicitly. Existence of the coordinate `z` is a hypothesis about the
well. It is verified here for quadratic wells with variable center, depth and frequency.

## ii. Key results

- `ClassicalMechanics.WellCoordinate` : A family of potential wells with a regular coordinate.
- `ClassicalMechanics.IsSlowWellMotion` : The equation of motion in a slowly varying well.
- `ClassicalMechanics.WellCoordinate.action` : The bounce action.
- `ClassicalMechanics.WellCoordinate.exists_abs_action_sub_le` : The change of the action of a
  confined particle.
- `ClassicalMechanics.WellCoordinate.exists_action_invariance` : Confinement and invariance of the
  action over times of the order of `1 / ε`.
- `ClassicalMechanics.quadraticWellCoordinate` : The coordinate of a quadratic well.

## iii. Table of contents

- A. Wells with a regular coordinate
- B. The bounce action in the coordinate of the well
- C. The corrected action
- D. Invariance over long times
- E. Quadratic wells

## iv. References

* T. G. Northrop, The Adiabatic Motion of Charged Particles. [ref: northrop_1963]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace ClassicalMechanics

open MeasureTheory Set Filter Topology

/-!

## A. Wells with a regular coordinate

-/

/-- A family of potential wells `U(x, r)` with the parameter `r` and a coordinate `z` in which the
potential is `z² / 2` above its minimum, for `|z| < Z`. -/
structure WellCoordinate (U : ℝ → ℝ → ℝ) (Z : ℝ) where
  /-- The minimum of the potential as a function of the parameter. -/
  bottom : ℝ → ℝ
  /-- The position as a function of the coordinate and the parameter. -/
  position : ℝ × ℝ → ℝ
  /-- The position has continuous second derivatives. -/
  contDiff_position : ContDiff ℝ 2 position
  /-- The position increases with the coordinate. -/
  deriv_position_pos : ∀ z r, |z| < Z → 0 < fderiv ℝ position (z, r) (1, 0)
  /-- The potential is a quadratic function of the coordinate. -/
  potential_eq : ∀ z r, |z| < Z → U (position (z, r)) r = bottom r + z ^ 2 / 2
  /-- The potential is a differentiable function of the position. -/
  differentiable_potential : ∀ r, Differentiable ℝ fun x => U x r

/-- The equations `dx/dt = v` and `m dv/dt = -∂U/∂x` for the potential `U(x, ε t)`. -/
structure IsSlowWellMotion (m : ℝ) (U : ℝ → ℝ → ℝ) (ε : ℝ) (x v : ℝ → ℝ) : Prop where
  /-- The velocity is the derivative of the position. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  /-- The equation of motion. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt v (-deriv (fun y => U y (ε * t)) (x t) / m) t

/-- The total energy of a particle at the time `t`. -/
noncomputable def slowWellEnergy (m : ℝ) (U : ℝ → ℝ → ℝ) (ε : ℝ) (x v : ℝ → ℝ)
    (t : ℝ) : ℝ := m * v t ^ 2 / 2 + U (x t) (ε * t)

namespace WellCoordinate

variable {U : ℝ → ℝ → ℝ} {Z : ℝ} (w : WellCoordinate U Z)

/-- A particle at the position `x` with velocity `v` lies in the well with the parameter `r`, and
its energy is at most `R² / 2` above the minimum of the potential. -/
def Confined (m R r x v : ℝ) : Prop := ∃ z, x = w.position (z, r) ∧ z ^ 2 + m * v ^ 2 ≤ R ^ 2

/-- The bounce action of a particle with energy `E` in the well with the parameter `r`. The integral
extends over the part of the well in which the potential is at most `R² / 2` above its minimum. -/
noncomputable def action (m R r E : ℝ) : ℝ :=
  bounceAction m (fun x => U x r) (w.position (-R, r)) (w.position (R, r)) E

/-- The derivative of the position with respect to the coordinate. -/
private lemma hasDerivAt_position_fst (z r : ℝ) :
    HasDerivAt (fun z => w.position (z, r)) (fderiv ℝ w.position (z, r) (1, 0)) z :=
  (w.contDiff_position.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z _))

/-- The derivatives of the position scaled with `√m`. -/
private lemma fderiv_sqrt_mul_position (m : ℝ) (p a : ℝ × ℝ) :
    fderiv ℝ (fun p => √m * w.position p) p a = √m * fderiv ℝ w.position p a := by
  rw [fderiv_const_mul (w.contDiff_position.differentiable two_ne_zero _)]
  rfl

/-- The position is a strictly increasing function of the coordinate. -/
lemma strictMonoOn_position (r : ℝ) :
    StrictMonoOn (fun z => w.position (z, r)) (Ioo (-Z) Z) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
    (fun z _ => (w.hasDerivAt_position_fst z r).continuousAt.continuousWithinAt)
    (f' := fun z => fderiv ℝ w.position (z, r) (1, 0))
    (fun z _ => (w.hasDerivAt_position_fst z r).hasDerivWithinAt) fun z hz => ?_
  rw [interior_Ioo] at hz
  exact w.deriv_position_pos z r (abs_lt.mpr hz)

/-- The force in terms of the coordinate. -/
private lemma deriv_potential {z r : ℝ} (hz : |z| < Z) :
    deriv (fun y => U y r) (w.position (z, r)) * fderiv ℝ w.position (z, r) (1, 0) = z := by
  have h1 := (w.differentiable_potential r (w.position (z, r))).hasDerivAt.comp z
    (w.hasDerivAt_position_fst z r)
  have h2 : HasDerivAt (fun z => w.bottom r + z ^ 2 / 2) z z := by
    refine (((hasDerivAt_pow 2 z).div_const 2).const_add (w.bottom r)).congr_deriv ?_
    simp
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_Ioo (a := -Z) (b := Z)).mem_nhds (abs_lt.mp hz)] with y hy
  exact w.potential_eq y r (abs_lt.mpr hy)

/-!

## B. The bounce action in the coordinate of the well

-/

/-- The bounce action is the area enclosed by the orbit of the frozen motion, which is a circle in
the coordinates `z` and `√m v`. -/
lemma action_eq_circleAction {m R r z v : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hRZ : R < Z)
    (h : z ^ 2 + m * v ^ 2 ≤ R ^ 2) :
    w.action m R r (m * v ^ 2 / 2 + U (w.position (z, r)) r) =
      circleAction (fun p => √m * w.position p) (z, √m * v, r) := by
  have hsm : √m ^ 2 = m := Real.sq_sqrt hm.le
  have hz : |z| ≤ R := abs_le_of_sq_le_sq (by nlinarith [mul_nonneg hm.le (sq_nonneg v)]) hR
  have hsub : Icc (-R) R ⊆ Ioo (-Z) Z := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmono := (w.strictMonoOn_position r).mono hsub
  have hcont : ContinuousOn (fun z => w.position (z, r)) (Icc (-R) R) :=
    fun z _ => (w.hasDerivAt_position_fst z r).continuousAt.continuousWithinAt
  have hRR : -R ≤ R := by linarith
  have himage : (fun z => w.position (z, r)) '' Icc (-R) R =
      Icc (w.position (-R, r)) (w.position (R, r)) := by
    refine subset_antisymm ?_ (intermediate_value_Icc hRR hcont)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hRR) hu hu.1,
      hmono.monotoneOn hu (right_mem_Icc.mpr hRR) hu.2⟩
  have hfd (u : ℝ) : fderiv ℝ (fun p => √m * w.position p) (u, r) (1, 0) =
      √m * fderiv ℝ w.position (u, r) (1, 0) := by
    rw [fderiv_const_mul (w.contDiff_position.differentiable two_ne_zero _)]
    rfl
  rw [circleAction_eq_setIntegral (contDiff_const.mul (w.contDiff_position.of_le (by norm_num))) _
    hR (by rw [mul_pow, hsm]; exact h), action, bounceAction, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun u _ => (w.hasDerivAt_position_fst u r).hasDerivWithinAt) hmono.injOn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have huZ : |u| < Z := abs_lt.mpr (hsub hu)
  have hpos := w.deriv_position_pos u r huZ
  simp only [smul_eq_mul]
  rw [hfd, w.potential_eq u r huZ, w.potential_eq z r (hz.trans_lt hRZ), abs_of_pos hpos,
    mul_pow, hsm, show 2 * m * (m * v ^ 2 / 2 + (w.bottom r + z ^ 2 / 2) -
      (w.bottom r + u ^ 2 / 2)) = m * (z ^ 2 + m * v ^ 2 - u ^ 2) by ring, Real.sqrt_mul hm.le]
  ring

/-!

## C. The corrected action

-/

/-- The coordinate of a position `x` in the well at the parameter `r`. -/
noncomputable def coordinate (r x : ℝ) : ℝ :=
  Function.invFunOn (fun z => w.position (z, r)) (Ioo (-Z) Z) x

/-- The coordinate of a position in the well. -/
lemma coordinate_position {z r : ℝ} (hz : |z| < Z) : w.coordinate r (w.position (z, r)) = z :=
  (w.strictMonoOn_position r).injOn.leftInvOn_invFunOn (abs_lt.mp hz)

/-- A linear form on the plane in terms of its values on the unit vectors. -/
private lemma linearForm_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h1 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A linear form on three-dimensional space in terms of its values on the unit vectors. -/
private lemma linearForm_triple (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b c : ℝ) :
    L (a, b, c) = a * L (1, 0, 0) + b * L (0, 1, 0) + c * L (0, 0, 1) := by
  have h1 : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
    ext <;> simp
  rw [h1, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- If a linear form `L` on the plane does not vanish on the first unit vector, then the map that
takes `(z, r)` to `(L (z, r), r)` is invertible. -/
private lemma exists_equiv_prod_snd {L : ℝ × ℝ →L[ℝ] ℝ} (hL : L (1, 0) ≠ 0) :
    ∃ f : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((L (1, 0))⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ -
      L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (ContinuousLinearMap.ext fun p => ?_) (ContinuousLinearMap.ext fun p => ?_), rfl⟩
  · have h := linearForm_pair L ((L (1, 0))⁻¹ * (p.1 - L (0, 1) * p.2)) p.2
    ext
    · simp [h]
      field_simp
      ring
    · simp
  · have h := linearForm_pair L p.1 p.2
    ext
    · simp [h]
      field_simp
      ring
    · simp

/-- Near a time at which a path lies in the well its coordinate is a differentiable function of
time. -/
private lemma exists_coordinate {x : ℝ → ℝ} {ε t₀ v₀ z₀ : ℝ} (hx : HasDerivAt x v₀ t₀)
    (hz₀ : |z₀| < Z) (hx₀ : x t₀ = w.position (z₀, ε * t₀)) :
    ∃ ζ' : ℝ, HasDerivAt (fun t => w.coordinate (ε * t) (x t)) ζ' t₀ ∧
      ∀ᶠ t in 𝓝 t₀, x t = w.position (w.coordinate (ε * t) (x t), ε * t) := by
  obtain ⟨f', hf'⟩ := exists_equiv_prod_snd (w.deriv_position_pos z₀ (ε * t₀) hz₀).ne'
  have hΦ : HasStrictFDerivAt (fun p : ℝ × ℝ => (w.position p, p.2)) (f' : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (z₀, ε * t₀) := by
    rw [hf']
    exact (w.contDiff_position.hasStrictFDerivAt two_ne_zero).prodMk hasStrictFDerivAt_snd
  have hpath : HasDerivAt (fun t => (x t, ε * t)) (v₀, ε) t₀ := by
    refine hx.prodMk ?_
    simpa using (hasDerivAt_id t₀).const_mul ε
  have hinv := hΦ.to_localInverse.hasFDerivAt
  have hat : (w.position (z₀, ε * t₀), ε * t₀) = (x t₀, ε * t₀) := by rw [hx₀]
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t₀
    (hinv.comp_hasDerivAt_of_eq t₀ hpath hat)
  set ζ : ℝ → ℝ := fun t => (hΦ.localInverse _ _ _ (x t, ε * t)).1 with hζ
  have hζ0 : ζ t₀ = z₀ := by
    simp only [hζ]
    rw [← hat]
    exact congrArg Prod.fst hΦ.localInverse_apply_image
  have hpos : ∀ᶠ t in 𝓝 t₀, x t = w.position (ζ t, ε * t) := by
    have h2 := hpath.continuousAt.tendsto.eventually (hat ▸ hΦ.eventually_right_inverse)
    filter_upwards [h2] with t ht
    have h3 : w.position (hΦ.localInverse _ _ _ (x t, ε * t)) = x t := congrArg Prod.fst ht
    have h4 : (hΦ.localInverse _ _ _ (x t, ε * t)).2 = ε * t := congrArg Prod.snd ht
    have h5 : hΦ.localInverse _ _ _ (x t, ε * t) = (ζ t, ε * t) := Prod.ext rfl h4
    rw [← h5, h3]
  have h1' : HasDerivAt ζ _ t₀ := h1
  have hlt : ∀ᶠ t in 𝓝 t₀, |ζ t| < Z :=
    h1'.continuousAt.abs.eventually_lt_const (show |ζ t₀| < Z by rwa [hζ0])
  have heq : ∀ᶠ t in 𝓝 t₀, w.coordinate (ε * t) (x t) = ζ t := by
    filter_upwards [hpos, hlt] with t h2 h3
    rw [h2, w.coordinate_position h3]
  refine ⟨_, h1'.congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [hpos, heq] with t h2 h3
  rw [h3]
  exact h2

/-- The equation of motion for the scaled momentum `√m v` in terms of the coordinate `z` of the
well. The rate of change of the scaled momentum times the derivative of the scaled position `√m x`
with respect to `z` is `-z`. -/
private lemma scaledForce_mul_fderiv_position {m z r : ℝ} (hm : 0 < m) (hz : |z| < Z) :
    √m * (-deriv (fun y => U y r) (w.position (z, r)) / m) *
      (√m * fderiv ℝ w.position (z, r) (1, 0)) = -z := by
  calc _ = -(√m * √m / m * (deriv (fun y => U y r) (w.position (z, r)) *
        fderiv ℝ w.position (z, r) (1, 0))) := by ring
    _ = -z := by
        rw [w.deriv_potential hz, Real.mul_self_sqrt hm.le, div_self hm.ne', one_mul]

/-- The rate of change of the corrected action is of second order in `ε`. The function `g` is the
correction. -/
private lemma hasDerivAt_correctedAction {m ε t₀ z₀ : ℝ} {x v : ℝ → ℝ} (hm : 0 < m)
    (h : IsSlowWellMotion m U ε x v) (hz₀ : |z₀| < Z) (hx₀ : x t₀ = w.position (z₀, ε * t₀))
    {X : ℝ × ℝ → ℝ} (hX : X = fun p => √m * w.position p) {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgX : ∀ q, fderiv ℝ g q (q.2.1, -q.1, 0) =
      fderiv ℝ X (q.1, q.2.2) (1, 0) * fderiv ℝ (circleAction X) q (0, 0, 1) -
        fderiv ℝ (circleAction X) q (1, 0, 0) * fderiv ℝ X (q.1, q.2.2) (0, 1)) :
    HasDerivAt (fun t => circleAction X (w.coordinate (ε * t) (x t), √m * v t, ε * t) -
        ε * g (w.coordinate (ε * t) (x t), √m * v t, ε * t))
      (-(ε ^ 2 * (fderiv ℝ g (z₀, √m * v t₀, ε * t₀) (0, 0, 1) -
        fderiv ℝ X (z₀, ε * t₀) (0, 1) / fderiv ℝ X (z₀, ε * t₀) (1, 0) *
          fderiv ℝ g (z₀, √m * v t₀, ε * t₀) (1, 0, 0)))) t₀ := by
  obtain ⟨ζ', hζ, hpos⟩ := w.exists_coordinate (h.hasDerivAt_position t₀) hz₀ hx₀
  have hζ0 : w.coordinate (ε * t₀) (x t₀) = z₀ := by rw [hx₀, w.coordinate_position hz₀]
  have hX2 : ContDiff ℝ 2 X := hX ▸ contDiff_const.mul w.contDiff_position
  have hXd (a : ℝ × ℝ) : fderiv ℝ X (z₀, ε * t₀) a = √m * fderiv ℝ w.position (z₀, ε * t₀) a := by
    rw [hX, w.fderiv_sqrt_mul_position]
  have hXz : 0 < fderiv ℝ X (z₀, ε * t₀) (1, 0) := by
    rw [hXd]
    exact mul_pos (Real.sqrt_pos.mpr hm) (w.deriv_position_pos z₀ _ hz₀)
  set q : ℝ → ℝ × ℝ × ℝ := fun t => (w.coordinate (ε * t) (x t), √m * v t, ε * t) with hq
  set P' := √m * (-deriv (fun y => U y (ε * t₀)) (x t₀) / m) with hP'
  have hεt : HasDerivAt (fun t => ε * t) ε t₀ := by simpa using (hasDerivAt_id t₀).const_mul ε
  have hqd : HasDerivAt q (ζ', P', ε) t₀ :=
    hζ.prodMk (((h.hasDerivAt_velocity t₀).const_mul _).prodMk hεt)
  have hq0 : q t₀ = (z₀, √m * v t₀, ε * t₀) := by simp only [hq, hζ0]
  -- The equations for the coordinate and the scaled momentum.
  have hz' : √m * v t₀ = ζ' * fderiv ℝ X (z₀, ε * t₀) (1, 0) +
      ε * fderiv ℝ X (z₀, ε * t₀) (0, 1) := by
    have h1 : HasDerivAt (fun t => w.position (w.coordinate (ε * t) (x t), ε * t))
        (fderiv ℝ w.position (z₀, ε * t₀) (ζ', ε)) t₀ :=
      (w.contDiff_position.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq t₀
        (hζ.prodMk hεt) (by rw [hζ0])
    rw [(h.hasDerivAt_position t₀).unique (h1.congr_of_eventuallyEq hpos), hXd, hXd,
      linearForm_pair]
    ring
  have hp' : P' * fderiv ℝ X (z₀, ε * t₀) (1, 0) = -z₀ := by
    rw [hXd, hP', hx₀, w.scaledForce_mul_fderiv_position hm hz₀]
  have hJ1 : ContDiff ℝ 1 (circleAction X) :=
    contDiff_circleAction (n := 1) (hX2.of_le (by norm_num))
  have hd := ((hJ1.differentiable one_ne_zero (q t₀)).hasFDerivAt.comp_hasDerivAt t₀ hqd).fun_sub
    (((hg.differentiable one_ne_zero (q t₀)).hasFDerivAt.comp_hasDerivAt t₀ hqd).const_mul ε)
  refine hd.congr_deriv ?_
  have hrot := fderiv_circleAction_rotation (hX2.of_le (by norm_num)) (z₀, √m * v t₀, ε * t₀)
  have hgq := hgX (z₀, √m * v t₀, ε * t₀)
  simp only at hrot hgq
  rw [hq0, linearForm_triple _ ζ' P' ε, linearForm_triple _ ζ' P' ε]
  rw [linearForm_triple] at hrot hgq
  have h1 := hXz.ne'
  have h2 : ζ' = (√m * v t₀ - ε * fderiv ℝ X (z₀, ε * t₀) (0, 1)) /
      fderiv ℝ X (z₀, ε * t₀) (1, 0) := by
    rw [eq_div_iff h1]
    linarith
  have h3 : P' = -z₀ / fderiv ℝ X (z₀, ε * t₀) (1, 0) := by rw [eq_div_iff h1, hp']
  rw [h2, h3]
  field_simp
  linear_combination hrot - ε * hgq

/-!

## D. Invariance over long times

-/

/-- The bounds that a confined particle satisfies. -/
private lemma abs_le_of_confined {m R z v : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (h : z ^ 2 + m * v ^ 2 ≤ R ^ 2) : |z| ≤ R ∧ |√m * v| ≤ R := by
  have h1 : (√m * v) ^ 2 = m * v ^ 2 := by rw [mul_pow, Real.sq_sqrt hm.le]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [mul_nonneg hm.le (sq_nonneg v)]) hR,
    abs_le_of_sq_le_sq (by rw [h1]; nlinarith [sq_nonneg z]) hR⟩

/-- The coordinate and the scaled momentum of a confined particle. -/
private lemma coordinate_of_confined {m R r x v : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hRZ : R < Z)
    (h : w.Confined m R r x v) :
    |w.coordinate r x| ≤ R ∧ |√m * v| ≤ R ∧ x = w.position (w.coordinate r x, r) := by
  obtain ⟨z, rfl, hzR⟩ := h
  obtain ⟨h1, h2⟩ := abs_le_of_confined hm hR hzR
  rw [w.coordinate_position (h1.trans_lt hRZ)]
  exact ⟨h1, h2, rfl⟩

/-- The bounce action of a confined particle as the area enclosed by a circle in the coordinate of
the well and the scaled momentum. -/
private lemma action_eq_circleAction_coordinate {m R r x v : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hRZ : R < Z) (h : w.Confined m R r x v) :
    w.action m R r (m * v ^ 2 / 2 + U x r) =
      circleAction (fun p => √m * w.position p) (w.coordinate r x, √m * v, r) := by
  obtain ⟨z, rfl, hzR⟩ := h
  rw [w.action_eq_circleAction hm hR hRZ hzR,
    w.coordinate_position ((abs_le_of_confined hm hR hzR).1.trans_lt hRZ)]

/-- An approximate invariant `A` with a bounded correction `ε G`. If `A - ε G` changes at a rate of
at most `C₂ ε²` and `G` is at most `C₁`, then over a time of at most `Λ / ε` the change of `A` is of
first order in `ε`. -/
private lemma abs_sub_le_of_corrected {A G D : ℝ → ℝ} {ε T Λ C₁ C₂ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hεT : ε * T ≤ Λ) (hC₂ : 0 ≤ C₂)
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => A t - ε * G t) (-(ε ^ 2 * D t)) t)
    (hG : ∀ t ∈ Icc 0 T, |G t| ≤ C₁) (hD : ∀ t ∈ Icc 0 T, |D t| ≤ C₂) :
    |A T - A 0| ≤ (2 * C₁ + C₂ * Λ) * ε := by
  have h0 := left_mem_Icc.mpr hT
  have h1 := right_mem_Icc.mpr hT
  have hmean := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ε ^ 2 * C₂) (fun t ht => (hder t ht).hasDerivWithinAt) (fun t ht => by
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left (hD t ht) (sq_nonneg ε)) h0 h1
  rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hT] at hmean
  have h2 : |G T - G 0| ≤ C₁ + C₁ := (abs_sub _ _).trans (add_le_add (hG T h1) (hG 0 h0))
  calc |A T - A 0| = |A T - ε * G T - (A 0 - ε * G 0) + ε * (G T - G 0)| := by ring_nf
    _ ≤ |A T - ε * G T - (A 0 - ε * G 0)| + ε * |G T - G 0| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hε]
    _ ≤ ε ^ 2 * C₂ * T + ε * (C₁ + C₁) :=
        add_le_add hmean (mul_le_mul_of_nonneg_left h2 hε)
    _ = ε * C₂ * (ε * T) + 2 * C₁ * ε := by ring
    _ ≤ ε * C₂ * Λ + 2 * C₁ * ε := by gcongr
    _ = (2 * C₁ + C₂ * Λ) * ε := by ring

/-- Invariance of the bounce action as long as the particle remains in the interior of the well. The
constant `C` depends on the well, on the bound `R` for the energy and on the range `Λ` of the
parameter. It does not depend on the rate of change `ε` or on the orbit. If the energy above the
bottom of the well is at most `R² / 2` up to the time `T`, the action changes by at most `C ε`. -/
lemma exists_abs_action_sub_le {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hRZ : R < Z) (Λ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (ε T : ℝ) (x v : ℝ → ℝ), 0 ≤ ε → 0 ≤ T → ε * T ≤ Λ →
      IsSlowWellMotion m U ε x v → (∀ t ∈ Icc 0 T, w.Confined m R (ε * t) (x t) (v t)) →
        |w.action m R (ε * T) (slowWellEnergy m U ε x v T) -
          w.action m R 0 (slowWellEnergy m U ε x v 0)| ≤ C * ε := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ × ℝ → ℝ, X = fun p => √m * w.position p := ⟨_, rfl⟩
  have hX2 : ContDiff ℝ 2 X := hX ▸ contDiff_const.mul w.contDiff_position
  obtain ⟨g, hg, hgX⟩ := exists_circleAction_corrector hX2
  have hXpos (z r : ℝ) (hz : |z| < Z) : 0 < fderiv ℝ X (z, r) (1, 0) := by
    rw [hX, w.fderiv_sqrt_mul_position]
    exact mul_pos (Real.sqrt_pos.mpr hm) (w.deriv_position_pos z r hz)
  have hK : IsCompact (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (0 : ℝ) Λ)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hDg (a : ℝ × ℝ × ℝ) : Continuous fun q => fderiv ℝ g q a :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDX (a : ℝ × ℝ) : Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ X (q.1, q.2.2) a :=
    ((hX2.continuous_fderiv two_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hne (q : ℝ × ℝ × ℝ) (hq : q ∈ Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (0 : ℝ) Λ)) :
      fderiv ℝ X (q.1, q.2.2) (1, 0) ≠ 0 := (hXpos _ _ ((abs_le.mpr hq.1).trans_lt hRZ)).ne'
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ × ℝ => fderiv ℝ g q (0, 0, 1) - fderiv ℝ X (q.1, q.2.2) (0, 1) /
      fderiv ℝ X (q.1, q.2.2) (1, 0) * fderiv ℝ g q (1, 0, 0))
    ((hDg _).continuousOn.sub (((hDX _).continuousOn.div (hDX _).continuousOn hne).mul
      (hDg _).continuousOn))
  refine ⟨2 * |C₁| + |C₂| * |Λ|, by positivity, fun ε T x v hε hT hεT h hconf => ?_⟩
  set q : ℝ → ℝ × ℝ × ℝ := fun t => (w.coordinate (ε * t) (x t), √m * v t, ε * t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : q t ∈ Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (0 : ℝ) Λ) := by
    obtain ⟨h1, h2, -⟩ := w.coordinate_of_confined hm hR hRZ (hconf t ht)
    exact ⟨abs_le.mp h1, abs_le.mp h2, mul_nonneg hε ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hε).trans hεT⟩
  have hact (t : ℝ) (ht : t ∈ Icc 0 T) :
      w.action m R (ε * t) (slowWellEnergy m U ε x v t) = circleAction X (q t) := by
    rw [slowWellEnergy, w.action_eq_circleAction_coordinate hm hR hRZ (hconf t ht), hX]
  have h0 := hact 0 (left_mem_Icc.mpr hT)
  rw [mul_zero] at h0
  rw [h0, hact T (right_mem_Icc.mpr hT)]
  refine abs_sub_le_of_corrected (A := fun t => circleAction X (q t)) (G := fun t => g (q t))
    hε hT (hεT.trans (le_abs_self Λ)) (abs_nonneg C₂) (fun t ht => ?_)
    (fun t ht => (hC₁ _ (hmem t ht)).trans (le_abs_self _))
    (fun t ht => (hC₂ _ (hmem t ht)).trans (le_abs_self _))
  obtain ⟨h1, -, h3⟩ := w.coordinate_of_confined hm hR hRZ (hconf t ht)
  exact w.hasDerivAt_correctedAction hm h (h1.trans_lt hRZ) h3 hX hg hgX

/-- The action of a particle with the greatest energy for which confinement is considered. -/
private lemma action_edge {m R r : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hRZ : R < Z) :
    w.action m R r (w.bottom r + R ^ 2 / 2) =
      circleAction (fun p => √m * w.position p) (R, 0, r) := by
  have h := w.action_eq_circleAction (r := r) (z := R) (v := 0) hm hR hRZ (by simp)
  rw [w.potential_eq R r (by rwa [abs_of_nonneg hR])] at h
  simpa using h
/-- The action of a particle in terms of its greatest coordinate `R`, the turning point. -/
private lemma action_eq_circleAction_turningPoint {m R r z v : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hRZ : R < Z) (h : z ^ 2 + m * v ^ 2 = R ^ 2) :
    w.action m R r (m * v ^ 2 / 2 + U (w.position (z, r)) r) =
      circleAction (fun p => √m * w.position p) (R, 0, r) := by
  have hz : |z| ≤ R := (abs_le_of_confined hm hR h.le).1
  rw [← w.action_edge hm hR hRZ, w.potential_eq z r (hz.trans_lt hRZ), ← h]
  ring_nf

/-- The set of times in a bounded interval at which a particle on a continuous path is confined is
closed. -/
private lemma isClosed_confined_inter {m R ε a b : ℝ} (hm : 0 < m) (hR : 0 ≤ R) {x v : ℝ → ℝ}
    (hx : Continuous x) (hv : Continuous v) :
    IsClosed ({τ | w.Confined m R (ε * τ) (x τ) (v τ)} ∩ Icc a b) := by
  have hcl : IsClosed {p : ℝ × ℝ | x p.1 = w.position (p.2, ε * p.1) ∧
      p.2 ^ 2 + m * v p.1 ^ 2 ≤ R ^ 2} := by
    have h1 : Continuous fun p : ℝ × ℝ => w.position (p.2, ε * p.1) :=
      w.contDiff_position.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ => p.2 ^ 2 + m * v p.1 ^ 2 := by fun_prop
    exact (isClosed_eq (hx.comp continuous_fst) h1).inter (isClosed_le h2 continuous_const)
  have hcpt := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := -R) (b := R))).inter_right hcl
  convert! (hcpt.image continuous_fst).isClosed using 1
  ext τ
  constructor
  · rintro ⟨⟨z, hz, hzR⟩, hτ⟩
    exact ⟨(τ, z), ⟨⟨hτ, abs_le.mp (abs_le_of_confined hm hR hzR).1⟩, hz, hzR⟩, rfl⟩
  · rintro ⟨⟨τ', z⟩, ⟨⟨hτ, -⟩, hz, hzR⟩, rfl⟩
    exact ⟨⟨z, hz, hzR⟩, hτ⟩

/-- A particle with an energy of less than `R² / 2` above the bottom of the well at the time `τ`
remains confined for some time. -/
private lemma eventually_confined {m R ε τ z : ℝ} {x v : ℝ → ℝ} (h : IsSlowWellMotion m U ε x v)
    (hzZ : |z| < Z) (hz : x τ = w.position (z, ε * τ)) (hlt : z ^ 2 + m * v τ ^ 2 < R ^ 2) :
    ∀ᶠ t in 𝓝 τ, w.Confined m R (ε * t) (x t) (v t) := by
  obtain ⟨ζ', hζ, hpos⟩ := w.exists_coordinate (h.hasDerivAt_position τ) hzZ hz
  have hcont : ContinuousAt (fun t => w.coordinate (ε * t) (x t) ^ 2 + m * v t ^ 2) τ :=
    (hζ.continuousAt.pow 2).add
      (continuousAt_const.mul ((h.hasDerivAt_velocity τ).continuousAt.pow 2))
  have hev := hcont.eventually_lt_const (u := R ^ 2) (by
    simpa only [hz, w.coordinate_position hzZ] using hlt)
  filter_upwards [hpos, hev] with t h1 h2
  exact ⟨_, h1, h2.le⟩


/-- The adiabatic invariance of the bounce action. A particle starts in the well with an action of
at most `J`, and `J` is less than the action at the energy `R² / 2` above the bottom of the well for
every value of the parameter between `0` and `Λ`. If the parameter changes at a sufficiently small
rate `ε`, the particle remains in the well with an energy of at most `R² / 2` above the bottom until
the parameter reaches `Λ`, which is a time of the order of `1 / ε`. During all of this time the
action differs from its initial value by at most `C ε`. -/
lemma exists_action_invariance {m R Λ J : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hRZ : R < Z)
    (hΛ : 0 ≤ Λ) (hJ : ∀ r ∈ Icc 0 Λ, J < w.action m R r (w.bottom r + R ^ 2 / 2)) :
    ∃ C ε₀, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ (ε : ℝ) (x v : ℝ → ℝ), 0 ≤ ε → ε ≤ ε₀ →
      IsSlowWellMotion m U ε x v → w.Confined m R 0 (x 0) (v 0) →
        w.action m R 0 (slowWellEnergy m U ε x v 0) ≤ J →
          ∀ t, 0 ≤ t → ε * t ≤ Λ → w.Confined m R (ε * t) (x t) (v t) ∧
            |w.action m R (ε * t) (slowWellEnergy m U ε x v t) -
              w.action m R 0 (slowWellEnergy m U ε x v 0)| ≤ C * ε := by
  obtain ⟨C, hC, hmain⟩ := w.exists_abs_action_sub_le hm hR hRZ Λ
  have hXc : ContDiff ℝ 1 fun p => √m * w.position p :=
    contDiff_const.mul (w.contDiff_position.of_le (by norm_num))
  -- The distance from the action at the edge is bounded from below.
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hΛ)
    (f := fun r => circleAction (fun p => √m * w.position p) (R, 0, r))
    (((contDiff_circleAction (n := 1) hXc).continuous.comp (by fun_prop)).continuousOn)
  set d := circleAction (fun p => √m * w.position p) (R, 0, r₀) - J
  have hd0 : 0 < d := by
    have h := hJ r₀ hr₀
    rw [w.action_edge hm hR hRZ] at h
    exact sub_pos.mpr h
  refine ⟨C, d / (2 * (C + 1)), hC, by positivity, fun ε x v hε hε₀ h h0 hJ0 t ht htΛ => ?_⟩
  have hsmall : C * ε < d := by
    rw [le_div_iff₀ (by positivity)] at hε₀
    nlinarith [mul_nonneg hC hε]
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (h.hasDerivAt_position t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (h.hasDerivAt_velocity t).continuousAt
  -- Confinement on the whole interval.
  have hall : Icc 0 t ⊆ {τ | w.Confined m R (ε * τ) (x τ) (v τ)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_
      (by simpa using h0) fun τ hτ hsub => ?_
    · exact w.isClosed_confined_inter hm hR hxc hvc
    · have hτΛ : ε * τ ≤ Λ := (mul_le_mul_of_nonneg_left hτ.2.le hε).trans htΛ
      have hact := hmain ε τ x v hε hτ.1 hτΛ h hsub
      obtain ⟨z, hz, hzR⟩ := hsub (right_mem_Icc.mpr hτ.1)
      have hzZ := (abs_le_of_confined hm hR hzR).1.trans_lt hRZ
      have hlt : z ^ 2 + m * v τ ^ 2 < R ^ 2 := by
        refine lt_of_le_of_ne hzR fun heq => ?_
        have h1 : w.action m R (ε * τ) (slowWellEnergy m U ε x v τ) =
            circleAction (fun p => √m * w.position p) (R, 0, ε * τ) := by
          rw [slowWellEnergy, hz, w.action_eq_circleAction_turningPoint hm hR hRZ heq]
        have h2 : circleAction (fun p => √m * w.position p) (R, 0, r₀) ≤
            circleAction (fun p => √m * w.position p) (R, 0, ε * τ) :=
          hmin ⟨mul_nonneg hε hτ.1, hτΛ⟩
        rw [h1] at hact
        linarith [(abs_le.mp hact).2]
      exact mem_nhdsWithin_of_mem_nhds (w.eventually_confined h hzZ hz hlt)
  exact ⟨hall (right_mem_Icc.mpr ht), hmain ε t x v hε ht htΛ h hall⟩

end WellCoordinate

/-!

## E. Quadratic wells

-/

/-- The coordinate of the quadratic well `U(x, r) = U₀(r) + k(r)² (x - c(r))² / 2`. The depth `U₀`,
the center `c` and the stiffness `k²` depend on the parameter. -/
noncomputable def quadraticWellCoordinate (U₀ c k : ℝ → ℝ) (hc : ContDiff ℝ 2 c)
    (hk : ContDiff ℝ 2 k) (hk0 : ∀ r, 0 < k r) (Z : ℝ) :
    WellCoordinate (fun x r => U₀ r + k r ^ 2 * (x - c r) ^ 2 / 2) Z where
  bottom := U₀
  position p := c p.2 + p.1 / k p.2
  contDiff_position := (hc.comp contDiff_snd).add
    (contDiff_fst.div (hk.comp contDiff_snd) fun p => (hk0 p.2).ne')
  deriv_position_pos z r _ := by
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => c p.2 + p.1 / k p.2) (z, r) :=
      (((hc.comp contDiff_snd).add (contDiff_fst.div (hk.comp contDiff_snd)
        fun p : ℝ × ℝ => (hk0 p.2).ne')).differentiable two_ne_zero) _
    have h1 := hd.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z r))
    have h2 : HasDerivAt (fun z => c r + z / k r) (1 / k r) z :=
      ((hasDerivAt_id z).div_const (k r)).const_add (c r)
    rw [h1.unique h2]
    exact one_div_pos.mpr (hk0 r)
  potential_eq z r _ := by
    have h := (hk0 r).ne'
    field_simp
    ring
  differentiable_potential r := by fun_prop

end ClassicalMechanics
