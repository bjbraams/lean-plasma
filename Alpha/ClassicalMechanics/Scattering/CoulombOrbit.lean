/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.Scattering.CoulombScattering
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!

# Deflection in the two-body Coulomb problem

The deflection angle in a Coulomb collision as a function of the impact parameter.

## i. Overview

The relative motion of two charged particles satisfies `m r'' = K r / |r|³`, where `m` is the
reduced mass and `K = q_a q_b / (4π ε₀)`. The angular momentum per unit mass `L = r ⨯ v` is
constant, and so is the vector `v ⨯ L + (K / m) r / |r|`, which is the Laplace-Runge-Lenz vector up
to a factor.

In a scattering orbit the distance tends to infinity at early and at late times, and the velocity
tends to the limits `vi` and `vf`. The unit vector `r / |r|` then tends to `-vi / |vi|` and to
`vf / |vf|`. The conservation of energy gives `|vf| = |vi| = g`, and the impact parameter `b` is
defined by `|L| = g b`. Equality of the limits of the conserved vector determines the angle `χ`
between `vi` and `vf`. The result is `tan (χ / 2) = b₉₀ / b`, with `b₉₀ = |K| / (m g²)`. The angle
is the same for attraction and repulsion.

## ii. Key results

- `ClassicalMechanics.IsCoulombScattering` : A scattering orbit.
- `ClassicalMechanics.IsCoulombScattering.angularMomentum_eq` : The conservation of angular
  momentum.
- `ClassicalMechanics.IsCoulombScattering.energy_eq` : The conservation of energy.
- `ClassicalMechanics.IsCoulombScattering.lenz_eq` : The conservation of the
  Laplace-Runge-Lenz vector.
- `ClassicalMechanics.IsCoulombScattering.tan_half_angle` : The angle of deflection.

## iii. Table of contents

- A. Scattering orbits
- B. The conserved quantities
- C. The asymptotic directions
- D. The angle of deflection

## iv. References

* R. Fitzpatrick, Plasma Physics: An Introduction, second edition, CRC Press, 2022, Section 3.6
  on pages 49 to 52: the relative motion with the reduced mass, its conserved quantities, and the
  deflection law (3.64). [ref: fitzpatrick_2022]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, Cambridge University
  Press, 2002, Section 3.1 on pages 25 and 26: the reduction to the reduced mass `m_a m_b / (m_a +
  m_b)` in the Lagrangian (3.6), and the deflection of the relative velocity (3.7).
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace ClassicalMechanics

open Filter InnerProductSpace Matrix Space Topology

/-!

## A. Scattering orbits

-/

/-- The relative position `r` and the velocity `v` of two particles on a scattering orbit. The
reduced mass is `m`, the product of the charges enters through `K`, and the velocities at early and
late times are `vi` and `vf`. -/
structure IsCoulombScattering (m K : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (vi vf : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The reduced mass is positive. -/
  mass_pos : 0 < m
  /-- The particles do not meet. -/
  ne_zero : ∀ t, r t ≠ 0
  /-- The velocity is the derivative of the relative position. -/
  velocity : ∀ t, HasDerivAt r (v t) t
  /-- The equation of motion. -/
  acceleration : ∀ t, HasDerivAt v ((K / (m * ‖r t‖ ^ 3)) • r t) t
  /-- The distance is unbounded at early times. -/
  distance_atBot : Tendsto (fun t => ‖r t‖) atBot atTop
  /-- The distance is unbounded at late times. -/
  distance_atTop : Tendsto (fun t => ‖r t‖) atTop atTop
  /-- The velocity at early times. -/
  velocity_atBot : Tendsto v atBot (𝓝 vi)
  /-- The velocity at late times. -/
  velocity_atTop : Tendsto v atTop (𝓝 vf)
  /-- The particles approach each other with nonzero speed. -/
  speed_ne_zero : vi ≠ 0

namespace IsCoulombScattering

variable {m K : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {vi vf : EuclideanSpace ℝ (Fin 3)}

/-!

## B. The conserved quantities

-/

/-- The derivative of a cross product with respect to time. -/
private lemma hasDerivAt_cross {u w : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' w' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => u t ⨯ₑ₃ w t) (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') t := by
  have hproj {w : ℝ → EuclideanSpace ℝ (Fin 3)} {w' : EuclideanSpace ℝ (Fin 3)}
      (hw : HasDerivAt w w' t) (i : Fin 3) : HasDerivAt (fun t => w t i) (w' i) t :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have hu' := hproj hu
  have hw' := hproj hw
  have key (i : Fin 3) : HasDerivAt (fun t => (u t ⨯ₑ₃ w t) i) ((u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') i) t := by
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, cross_apply_zero]
      exact (((hu' 1).mul (hw' 2)).sub ((hu' 2).mul (hw' 1))).congr_deriv (by ring)
    · simp only [Fin.mk_one, PiLp.add_apply, cross_apply_one]
      exact (((hu' 2).mul (hw' 0)).sub ((hu' 0).mul (hw' 2))).congr_deriv (by ring)
    · simp only [Fin.reduceFinMk, PiLp.add_apply, cross_apply_two]
      exact (((hu' 0).mul (hw' 1)).sub ((hu' 1).mul (hw' 0))).congr_deriv (by ring)
  refine hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivWithinAt_univ.mp
    (hasFDerivWithinAt_euclidean.mpr fun i => hasFDerivWithinAt_univ.mpr ?_))
  refine (key i).hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- The angular momentum per unit mass is constant. -/
lemma angularMomentum_eq (h : IsCoulombScattering m K r v vi vf) (t t' : ℝ) :
    r t ⨯ₑ₃ v t = r t' ⨯ₑ₃ v t' := by
  have hd (t : ℝ) : HasDerivAt (fun t => r t ⨯ₑ₃ v t) 0 t := by
    refine (hasDerivAt_cross (h.velocity t) (h.acceleration t)).congr_deriv ?_
    rw [Space.cross_self_eq_zero, Space.cross_smul_right, Space.cross_self_eq_zero, smul_zero,
      add_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t'

/-- The derivative of the distance. -/
private lemma hasDerivAt_distance (h : IsCoulombScattering m K r v vi vf) (t : ℝ) :
    HasDerivAt (fun t => ‖r t‖) (⟪r t, v t⟫_ℝ / ‖r t‖) t := by
  have h1 := (h.velocity t).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.ne_zero t)))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_deriv ?_
  ring

/-- The energy `|v|² / 2 + K / (m |r|)` per unit mass is constant. -/
lemma energy_eq (h : IsCoulombScattering m K r v vi vf) (t t' : ℝ) :
    ‖v t‖ ^ 2 / 2 + K / m * ‖r t‖⁻¹ = ‖v t'‖ ^ 2 / 2 + K / m * ‖r t'‖⁻¹ := by
  have hd (t : ℝ) : HasDerivAt (fun t => ‖v t‖ ^ 2 / 2 + K / m * ‖r t‖⁻¹) 0 t := by
    have hr := norm_ne_zero_iff.mpr (h.ne_zero t)
    have hm := h.mass_pos.ne'
    refine (((h.acceleration t).norm_sq.div_const 2).add
      (((h.hasDerivAt_distance t).inv hr).const_mul (K / m))).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t'

/-- The vector `v ⨯ L + (K / m) r / |r|` is constant. -/
lemma lenz_eq (h : IsCoulombScattering m K r v vi vf) (t t' : ℝ) :
    v t ⨯ₑ₃ (r t ⨯ₑ₃ v t) + (K / m) • ‖r t‖⁻¹ • r t =
      v t' ⨯ₑ₃ (r t' ⨯ₑ₃ v t') + (K / m) • ‖r t'‖⁻¹ • r t' := by
  set L := r 0 ⨯ₑ₃ v 0 with hL
  have hLt (t : ℝ) : r t ⨯ₑ₃ v t = L := h.angularMomentum_eq t 0
  simp only [hLt]
  have hd (t : ℝ) : HasDerivAt (fun t => v t ⨯ₑ₃ L + (K / m) • ‖r t‖⁻¹ • r t) 0 t := by
    have hr := norm_ne_zero_iff.mpr (h.ne_zero t)
    have hm := h.mass_pos.ne'
    refine ((hasDerivAt_cross (h.acceleration t) (hasDerivAt_const t L)).add
      ((((h.hasDerivAt_distance t).inv hr).smul (h.velocity t)).const_smul (K / m))).congr_deriv ?_
    have hz : v t ⨯ₑ₃ (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      simp
    have hcr : r t ⨯ₑ₃ L = ⟪r t, v t⟫_ℝ • r t - ‖r t‖ ^ 2 • v t := by
      rw [← hLt t, Space.cross_anticomm, Space.cross_cross_eq, real_inner_self_eq_norm_sq,
        real_inner_comm, neg_sub]
    rw [hz, add_zero, Space.cross_smul_left, hcr]
    simp only [smul_sub, smul_add, smul_smul]
    have e1 : K / (m * ‖r t‖ ^ 3) * ‖r t‖ ^ 2 = K / m * ‖r t‖⁻¹ := by field_simp
    have e2 : K / m * (-(⟪r t, v t⟫_ℝ / ‖r t‖) / ‖r t‖ ^ 2) =
        -(K / (m * ‖r t‖ ^ 3) * ⟪r t, v t⟫_ℝ) := by field_simp
    rw [e1, e2]
    module
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t'

/-!

## C. The asymptotic directions

-/

/-- If the velocity has a limit at late times, then the position divided by the time has the same
limit. -/
private lemma tendsto_inv_smul {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hr : ∀ t, HasDerivAt r (v t) t) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun t : ℝ => t⁻¹ • r t) atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
  set T₁ := max T 1 with hT₁
  set C := ‖r T₁ - T₁ • w‖ with hC
  refine ⟨max T₁ (2 * C / ε + 1), fun t ht => ?_⟩
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
  have hT0 : 0 < T₁ := zero_lt_one.trans_le (le_max_right _ _)
  have ht0 : 0 < t := hT0.trans_le ht1
  have hbound : ‖(r t - t • w) - (r T₁ - T₁ • w)‖ ≤ ε / 2 * ‖t - T₁‖ := by
    refine (convex_Ici T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => r t - t • w) (f' := fun t => v t - w) (fun s _ => ?_) (fun s hs => ?_)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht1)
    · have h1 := (hr s).sub ((hasDerivAt_id s).smul_const w)
      rw [one_smul] at h1
      exact h1.hasDerivWithinAt
    · rw [← _root_.dist_eq_norm]
      exact (hT s ((le_max_left _ _).trans hs)).le
  rw [Real.norm_of_nonneg (by linarith)] at hbound
  have h2 : ‖r t - t • w‖ ≤ ε / 2 * (t - T₁) + C := by
    calc ‖r t - t • w‖ = ‖((r t - t • w) - (r T₁ - T₁ • w)) + (r T₁ - T₁ • w)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hbound _)
  have h3 : C < ε / 2 * t := by
    have h4 : 2 * C / ε < t := by linarith [(le_max_right T₁ (2 * C / ε + 1)).trans ht]
    rw [div_lt_iff₀ hε] at h4
    linarith
  have h5 : t⁻¹ • r t - w = t⁻¹ • (r t - t • w) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [_root_.dist_eq_norm, h5, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ht0]
  nlinarith

/-- The direction of the position at late times is that of the velocity. -/
private lemma tendsto_direction {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hr : ∀ t, HasDerivAt r (v t) t) (hv : Tendsto v atTop (𝓝 w))
    (hw : w ≠ 0) : Tendsto (fun t => ‖r t‖⁻¹ • r t) atTop (𝓝 (‖w‖⁻¹ • w)) := by
  have h1 := tendsto_inv_smul hr hv
  refine ((h1.norm.inv₀ (norm_ne_zero_iff.mpr hw)).smul h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul, mul_inv, inv_inv,
    mul_right_comm, mul_inv_cancel₀ ht.ne', one_mul]

/-- The speeds at early and late times are equal. -/
lemma norm_velocity_eq (h : IsCoulombScattering m K r v vi vf) : ‖vf‖ = ‖vi‖ := by
  have hlim {l : Filter ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hd : Tendsto (fun t => ‖r t‖) l atTop)
      (hv : Tendsto v l (𝓝 w)) : Tendsto (fun t => ‖v t‖ ^ 2 / 2 + K / m * ‖r t‖⁻¹) l
        (𝓝 (‖w‖ ^ 2 / 2 + K / m * 0)) :=
    ((hv.norm.pow 2).div_const 2).add (hd.inv_tendsto_atTop.const_mul _)
  have hcon (l : Filter ℝ) : Tendsto (fun t => ‖v t‖ ^ 2 / 2 + K / m * ‖r t‖⁻¹) l
      (𝓝 (‖v 0‖ ^ 2 / 2 + K / m * ‖r 0‖⁻¹)) :=
    tendsto_const_nhds.congr fun t => h.energy_eq 0 t
  have h1 := tendsto_nhds_unique (hlim h.distance_atTop h.velocity_atTop) (hcon _)
  have h2 := tendsto_nhds_unique (hlim h.distance_atBot h.velocity_atBot) (hcon _)
  have h3 : ‖vf‖ ^ 2 = ‖vi‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

/-- The directions of the position at early and late times. -/
lemma tendsto_directions (h : IsCoulombScattering m K r v vi vf) :
    Tendsto (fun t => ‖r t‖⁻¹ • r t) atTop (𝓝 (‖vi‖⁻¹ • vf)) ∧
      Tendsto (fun t => ‖r t‖⁻¹ • r t) atBot (𝓝 (-(‖vi‖⁻¹ • vi))) := by
  have hne : vf ≠ 0 := by
    rw [← norm_ne_zero_iff, h.norm_velocity_eq]
    exact norm_ne_zero_iff.mpr h.speed_ne_zero
  constructor
  · rw [← h.norm_velocity_eq]
    exact tendsto_direction h.velocity h.velocity_atTop hne
  · have h1 := tendsto_direction (r := fun t => r (-t)) (v := fun t => -v (-t)) (w := -vi)
      (fun t => by
        have h2 := (h.velocity (-t)).scomp t (hasDerivAt_neg t)
        rwa [neg_one_smul] at h2)
      ((h.velocity_atBot.comp tendsto_neg_atTop_atBot).neg) (neg_ne_zero.mpr h.speed_ne_zero)
    rw [norm_neg, smul_neg] at h1
    refine (h1.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    simp

/-!

## D. The angle of deflection

-/

/-- The equality of the conserved vector at early and late times. -/
lemma lenz_limits (h : IsCoulombScattering m K r v vi vf) :
    vf ⨯ₑ₃ (r 0 ⨯ₑ₃ v 0) + (K / m) • ‖vi‖⁻¹ • vf =
      vi ⨯ₑ₃ (r 0 ⨯ₑ₃ v 0) - (K / m) • ‖vi‖⁻¹ • vi := by
  set L := r 0 ⨯ₑ₃ v 0 with hL
  have hLt (t : ℝ) : r t ⨯ₑ₃ v t = L := h.angularMomentum_eq t 0
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w ⨯ₑ₃ L := by
    have hlin : (fun w : EuclideanSpace ℝ (Fin 3) => w ⨯ₑ₃ L) =
        (LinearMap.mk ⟨fun w => w ⨯ₑ₃ L, fun x y => Space.cross_add_left x y L⟩
          fun c x => Space.cross_smul_left x L c : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := rfl
    rw [hlin]
    exact LinearMap.continuous_of_finiteDimensional _
  have hlim {l : Filter ℝ} {w n : EuclideanSpace ℝ (Fin 3)} (hv : Tendsto v l (𝓝 w))
      (hn : Tendsto (fun t => ‖r t‖⁻¹ • r t) l (𝓝 n)) :
      Tendsto (fun t => v t ⨯ₑ₃ L + (K / m) • ‖r t‖⁻¹ • r t) l (𝓝 (w ⨯ₑ₃ L + (K / m) • n)) :=
    ((hc.tendsto w).comp hv).add (hn.const_smul _)
  have hcon (l : Filter ℝ) : Tendsto (fun t => v t ⨯ₑ₃ L + (K / m) • ‖r t‖⁻¹ • r t) l
      (𝓝 (v 0 ⨯ₑ₃ L + (K / m) • ‖r 0‖⁻¹ • r 0)) :=
    tendsto_const_nhds.congr fun t => by
      have h1 := h.lenz_eq 0 t
      rwa [hLt t] at h1
  have h1 := tendsto_nhds_unique (hlim h.velocity_atTop h.tendsto_directions.1) (hcon _)
  have h2 := tendsto_nhds_unique (hlim h.velocity_atBot h.tendsto_directions.2) (hcon _)
  rw [h1, ← h2, smul_neg, ← sub_eq_add_neg]

/-- The angular momentum is perpendicular to the velocities at early and late times. -/
lemma inner_angularMomentum (h : IsCoulombScattering m K r v vi vf) :
    ⟪vi, r 0 ⨯ₑ₃ v 0⟫_ℝ = 0 ∧ ⟪vf, r 0 ⨯ₑ₃ v 0⟫_ℝ = 0 := by
  have hz (t : ℝ) : ⟪v t, r 0 ⨯ₑ₃ v 0⟫_ℝ = 0 := by
    rw [← h.angularMomentum_eq t 0, real_inner_comm, Space.inner_cross_right_self]
  have hlim {l : Filter ℝ} [l.NeBot] {w : EuclideanSpace ℝ (Fin 3)} (hv : Tendsto v l (𝓝 w)) :
      ⟪w, r 0 ⨯ₑ₃ v 0⟫_ℝ = 0 := by
    refine tendsto_nhds_unique (hv.inner tendsto_const_nhds) ?_
    simp only [hz]
    exact tendsto_const_nhds
  exact ⟨hlim h.velocity_atBot, hlim h.velocity_atTop⟩

/-- An angle `χ` between `0` and `π` with `(1 - cos χ) c² = (1 + cos χ) k²` and `c > 0` satisfies
`tan (χ / 2) = |k| / c`. -/
private lemma tan_half_eq_of_cos {χ c k : ℝ} (hχ0 : 0 ≤ χ) (hχπ : χ ≤ Real.pi) (hc : 0 < c)
    (h : (1 - Real.cos χ) * c ^ 2 = (1 + Real.cos χ) * k ^ 2) :
    Real.tan (χ / 2) = |k| / c := by
  have hhalf : Real.cos χ = 2 * Real.cos (χ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hsc := Real.sin_sq_add_cos_sq (χ / 2)
  have hkey : (Real.sin (χ / 2) * c) ^ 2 = (k * Real.cos (χ / 2)) ^ 2 := by
    have hs : Real.sin (χ / 2) ^ 2 = 1 - Real.cos (χ / 2) ^ 2 := by linarith
    rw [mul_pow, hs]
    rw [hhalf] at h
    linear_combination h / 2
  have hs0 : 0 ≤ Real.sin (χ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hc0 : 0 ≤ Real.cos (χ / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have habs := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hkey)
  rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hc0] at habs
  have hcne : Real.cos (χ / 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at habs
    have h1 : Real.sin (χ / 2) = 0 := (mul_eq_zero.mp habs).resolve_right hc.ne'
    rw [h0, h1] at hsc
    norm_num at hsc
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcne hc.ne', habs]

/-- The angle of deflection `χ` in a Coulomb collision with the relative speed `g = |vi|` and the
impact parameter `b = |L| / g` satisfies `tan (χ / 2) = b₉₀ / b`, where `b₉₀ = |K| / (m g²)`. -/
lemma tan_half_angle (h : IsCoulombScattering m K r v vi vf) {b : ℝ} (hb : 0 < b)
    (hL : ‖r 0 ⨯ₑ₃ v 0‖ = ‖vi‖ * b) :
    Real.tan (InnerProductGeometry.angle vi vf / 2) = |K| / (m * ‖vi‖ ^ 2) / b := by
  set L := r 0 ⨯ₑ₃ v 0 with hLdef
  set g := ‖vi‖ with hg
  have hg0 : 0 < g := norm_pos_iff.mpr h.speed_ne_zero
  have hm := h.mass_pos
  set χ := InnerProductGeometry.angle vi vf with hχ
  have hgp : ‖vf‖ = g := h.norm_velocity_eq
  have hcos : ⟪vi, vf⟫_ℝ = g ^ 2 * Real.cos χ := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hgp, ← hχ]
    ring
  obtain ⟨hp1, hp2⟩ := h.inner_angularMomentum
  -- The conserved vector relates the sum and the difference of the velocities.
  have hvec : (vf - vi) ⨯ₑ₃ L = -((K / m * g⁻¹) • (vf + vi)) := by
    have h1 := h.lenz_limits
    rw [← hLdef] at h1
    rw [Space.cross_sub_left, smul_add, ← smul_smul, ← smul_smul]
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    module
  have hnorm : ‖vf - vi‖ ^ 2 * (g * b) ^ 2 = (K / m * g⁻¹) ^ 2 * ‖vf + vi‖ ^ 2 := by
    have h1 := congrArg (fun x => ‖x‖ ^ 2) hvec
    have h2 : ⟪vf - vi, L⟫_ℝ = 0 := by rw [inner_sub_left, hp1, hp2, sub_zero]
    have h3 : ‖(vf - vi) ⨯ₑ₃ L‖ ^ 2 = ‖vf - vi‖ ^ 2 * ‖L‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Space.inner_cross_cross, h2, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, zero_mul, sub_zero]
    simp only [h3, hL, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    rw [mul_pow, mul_pow]
    exact h1
  have hdiff : ‖vf - vi‖ ^ 2 = 2 * g ^ 2 * (1 - Real.cos χ) := by
    rw [norm_sub_sq_real, hgp, real_inner_comm, hcos, ← hg]
    ring
  have hsum : ‖vf + vi‖ ^ 2 = 2 * g ^ 2 * (1 + Real.cos χ) := by
    rw [norm_add_sq_real, hgp, real_inner_comm, hcos, ← hg]
    ring
  have hkey : (1 - Real.cos χ) * (g * b) ^ 2 = (1 + Real.cos χ) * (K / m * g⁻¹) ^ 2 := by
    rw [hdiff, hsum] at hnorm
    have hg2 : 2 * g ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hg2 ?_
    linear_combination hnorm
  rw [tan_half_eq_of_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _) (mul_pos hg0 hb) hkey, abs_mul, abs_div, abs_of_pos hm,
    abs_of_pos (inv_pos.mpr hg0)]
  field_simp

end IsCoulombScattering

end ClassicalMechanics
