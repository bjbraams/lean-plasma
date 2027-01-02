/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PhyslibAlpha.KineticTheory.Maxwellian.SpeedMoments
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# The electrical conductivity in the Lorentz model

The current in a weak electric field when electrons collide only with ions.

## i. Overview

In the Lorentz model the electrons collide with ions of infinite mass, and the deflection frequency
is `ν(v) = C / v³`. A weak electric field `E` perturbs a Maxwellian `M` to `M (1 + h)`, with
`h = q (E ⬝ v) / (k_B T ν(|v|))`. This is the response of the first angular harmonic to the force,
which is the solution for the operator of pitch-angle scattering. The electric current
`∫ q v h M dv` is parallel to the field. It gives the conductivity
`σ = 8 n q² v_T³ / (√π m C)`,
where `v_T² = 2 k_B T / m`. The coefficient `C` is proportional to the density of the electrons, to
the charge number `Z` of the ions and to the Coulomb logarithm. Therefore `σ` is proportional to
`T^(3/2) / (Z log Λ)` and independent of the density.

An estimate of the conductivity uses a Maxwellian that moves with a uniform velocity. The friction
on this distribution defines the collision frequency `ν_m = 4 C / (3 √π v_T³)`, and the conductivity
would be `n q² / (m ν_m)`. The conductivity of the Lorentz model is larger by the factor
`32 / (3π)`, which is about `3.4`, because fast electrons collide less. With collisions among
electrons the factor is smaller. For `Z = 1` the numerical solution of Spitzer and Härm gives about
`1.96`. That value is quoted for comparison and is not derived here.

## ii. Key results

- `Plasma.integral_inner_mul_inner_mul_radial` : The average over directions.
- `ClassicalMechanics.ChargedParticle.lorentzConductivity` : The conductivity.
- `ClassicalMechanics.ChargedParticle.integral_current_lorentz` : The electric current.
- `ClassicalMechanics.ChargedParticle.lorentzFrictionFrequency` : The collision frequency of a
  moving Maxwellian.
- `ClassicalMechanics.ChargedParticle.integral_friction_lorentz` : The friction on a moving
  Maxwellian.
- `ClassicalMechanics.ChargedParticle.lorentzConductivity_eq_mul` : The comparison of the
  conductivities.
- `ClassicalMechanics.ChargedParticle.lorentzConductivity_coulomb` : The scaling with the
  temperature.

## iii. Table of contents

- A. The average over directions
- B. The conductivity
- C. Comparison with a moving Maxwellian
- D. The scaling with temperature and charge

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* L. Spitzer and R. Härm, Transport phenomena in a completely ionized gas.
  [ref: spitzer_haerm_1953]
-/

@[expose] public section

open KineticTheory KineticTheory.VelocityDistribution
open ClassicalMechanics ClassicalMechanics.ChargedParticle
open InnerProductSpace MeasureTheory

namespace Plasma

/-!

## A. The average over directions

-/

/-- The integral of a product of two coordinates and a function of the speed does not change under a
linear isometry. -/
private lemma integral_comp_isometry_coord {g : ℝ → ℝ}
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), (U v) i * (U v) j * g ‖v‖ =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * g ‖v‖ := by
  have h := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    fun v : EuclideanSpace ℝ (Fin 3) => v i * v j * g ‖v‖
  simpa using h

/-- The integral of the product of two different coordinates and a function of the speed is zero,
since it changes its sign under a reflection. -/
private lemma integral_coord_mul_coord_radial {g : ℝ → ℝ} {i j : Fin 3} (hij : i ≠ j) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * g ‖v‖ = 0 := by
  have h := integral_comp_isometry_coord (g := g) (LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) i j
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : (LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) v i *
        (LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) v j * g ‖v‖ =
        -(v i * v j * g ‖v‖) := by
    simp [hij.symm]
  simp only [h2, integral_neg] at h
  linarith

/-- The integral of the square of a coordinate and a function of the speed is the same for all
coordinates. -/
private lemma integral_coord_sq_mul_radial {g : ℝ → ℝ} (i j : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * v i * g ‖v‖ =
      ∫ v : EuclideanSpace ℝ (Fin 3), v j * v j * g ‖v‖ := by
  have h := integral_comp_isometry_coord (g := g)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) i i
  rw [← h]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The integral of a product of two components of the velocity and a function of the speed is one
third of the integral with the squared speed. The components refer to the vectors `a` and `b`. -/
lemma integral_inner_mul_inner_mul_radial (a b : EuclideanSpace ℝ (Fin 3)) {g : ℝ → ℝ}
    (hg : Integrable fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2 * g ‖v‖)
    (hgm : AEStronglyMeasurable fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ * g ‖v‖ =
      ⟪a, b⟫_ℝ / 3 * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * g ‖v‖ := by
  -- The integrals of products of two coordinates.
  have hi (i j : Fin 3) : Integrable fun v : EuclideanSpace ℝ (Fin 3) => v i * v j * g ‖v‖ := by
    refine hg.mono ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      v i * v j).aestronglyMeasurable.mul hgm) (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_norm, sq]
    gcongr
    · exact PiLp.norm_apply_le v i
    · exact PiLp.norm_apply_le v j
  set I := ∫ v : EuclideanSpace ℝ (Fin 3), v 0 * v 0 * g ‖v‖ with hI
  have hsum : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * g ‖v‖ = 3 * I := by
    have h (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 * g ‖v‖ = ∑ i, v i * v i * g ‖v‖ := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [sq]
    simp only [h]
    rw [integral_finsetSum _ fun i _ => hi i i,
      Finset.sum_congr rfl fun i _ => integral_coord_sq_mul_radial i 0]
    simp [hI]
  have hexp (v : EuclideanSpace ℝ (Fin 3)) : ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ * g ‖v‖ =
      ∑ i, ∑ j, a i * b j * (v i * v j * g ‖v‖) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrow (i : Fin 3) : ∫ v : EuclideanSpace ℝ (Fin 3), ∑ j, a i * b j * (v i * v j * g ‖v‖) =
      a i * b i * I := by
    rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _, Finset.sum_eq_single i]
    · rw [integral_const_mul, integral_coord_sq_mul_radial i 0]
    · intro j _ hj
      rw [integral_const_mul, integral_coord_mul_coord_radial hj.symm, mul_zero]
    · simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _,
    Finset.sum_congr rfl fun i _ => hrow i, hsum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma
open Electromagnetism (FreeSpace)

variable (s : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature} {n C : ℝ}

/-!

## B. The conductivity

-/

/-- The conductivity `8 n q² v_T³ / (√π m C)` for the deflection frequency `C / v³`. -/
noncomputable def lorentzConductivity (T : Temperature) (n C : ℝ) : ℝ :=
  8 * n * s.charge ^ 2 * thermalSpeed s.mass kB T ^ 3 / (√Real.pi * s.mass * C)

/-- The moment of fifth order of the speed. -/
private lemma integral_fifth (hT : 0 < (T : ℝ)) (n : ℝ) :
    ∫ v, ‖v‖ ^ 5 * maxwellian s.mass kB T n 0 v = n * thermalSpeed s.mass kB T ^ 5 *
        (12 / √Real.pi) := by
  have h := integral_norm_pow_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT 5
  simp only [sub_zero] at h
  have h1 : Real.Gamma (((5 : ℕ) + 3) / 2) = 6 := by
    have h2 : (((5 : ℕ) : ℝ) + 3) / 2 = (3 : ℕ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h3 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [h, h1, h3]
  have : √Real.pi ≠ 0 := by positivity
  field_simp
  ring

/-- Products of a power of the speed and a Maxwellian at rest are integrable. -/
private lemma integrable_pow (hT : 0 < (T : ℝ)) (n : ℝ) (p : ℕ) :
    Integrable fun v => ‖v‖ ^ p * maxwellian s.mass kB T n 0 v := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [maxwellian]
  refine Integrable.of_integral_ne_zero ?_
  have h := integral_norm_pow_mul_maxwellian s.mass_pos kB (n := n) (u := 0) hT p
  simp only [sub_zero] at h
  rw [h]
  have h1 := thermalSpeed_pos s.mass_pos kB T hT
  have h2 : 0 < Real.Gamma (((p : ℝ) + 3) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- The component along the vector `e` of the electric current that is carried by the response
`q (E ⬝ v) / (k_B T ν)` to the electric field `E`, for the deflection frequency `ν = C / v³`. -/
lemma integral_current_lorentz (hT : 0 < (T : ℝ)) (n : ℝ) (hC : C ≠ 0)
    (E e : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.charge * ⟪e, v⟫_ℝ * (s.charge * ⟪E, v⟫_ℝ / (kB * T * (C / ‖v‖ ^ 3)) *
      maxwellian s.mass kB T n 0 v) = s.lorentzConductivity kB T n C * ⟪e, E⟫_ℝ := by
  set g : ℝ → ℝ := fun y => y ^ 3 * (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3 *
    Real.exp (-(y ^ 2 / thermalSpeed s.mass kB T ^ 2))) with hg
  have hgM (v : EuclideanSpace ℝ (Fin 3)) : g ‖v‖ = ‖v‖ ^ 3 * maxwellian s.mass kB T n 0 v := by
    simp [hg, maxwellian]
  have hg2 (v : EuclideanSpace ℝ (Fin 3)) :
      ‖v‖ ^ 2 * g ‖v‖ = ‖v‖ ^ 5 * maxwellian s.mass kB T n 0 v := by
    rw [hgM]
    ring
  have h := integral_inner_mul_inner_mul_radial e E (g := g)
    (by simpa only [hg2] using s.integrable_pow kB hT n 5)
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖).aestronglyMeasurable
  simp only [hg2, s.integral_fifth kB hT] at h
  have hkT : kB * (T : ℝ) ≠ 0 := (mul_pos kB.val_pos hT).ne'
  have hfun (v : EuclideanSpace ℝ (Fin 3)) : s.charge * ⟪e, v⟫_ℝ * (s.charge * ⟪E, v⟫_ℝ /
      (kB * T * (C / ‖v‖ ^ 3)) * maxwellian s.mass kB T n 0 v) =
        s.charge ^ 2 / (kB * T * C) * (⟪e, v⟫_ℝ * ⟪E, v⟫_ℝ * g ‖v‖) := by
    rw [hgM]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have := norm_ne_zero_iff.mpr hv
      field_simp
  simp only [hfun]
  rw [integral_const_mul, h, lorentzConductivity]
  have hm := s.mass_ne_zero
  have hv2 := mass_mul_thermalSpeed_sq_div_two s.mass_pos kB T
  have hpi : √Real.pi ≠ 0 := by positivity
  rw [← hv2]
  have hvt := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  field_simp
  ring

/-!

## C. Comparison with a moving Maxwellian

-/

/-- The collision frequency `4 C / (3 √π v_T³)` of a slowly moving Maxwellian. -/
noncomputable def lorentzFrictionFrequency (T : Temperature) (C : ℝ) : ℝ :=
  4 * C / (3 * √Real.pi * thermalSpeed s.mass kB T ^ 3)

/-- The mean inverse speed of a Maxwellian at rest, and its integrability. -/
private lemma integral_inv_norm (hT : 0 < (T : ℝ)) (n : ℝ) :
    Integrable (fun v => ‖v‖⁻¹ * maxwellian s.mass kB T n 0 v) ∧
      ∫ v, ‖v‖⁻¹ * maxwellian s.mass kB T n 0 v =
        2 * n / (√Real.pi * thermalSpeed s.mass kB T) := by
  set a := thermalSpeed s.mass kB T with ha
  have ha0 : 0 < a := thermalSpeed_pos s.mass_pos kB T hT
  have hV : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * (y⁻¹ * Real.exp (-(y ^ 2 / a ^ 2))) = a ^ 2 / 2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := (a ^ 2)⁻¹)
      two_pos (by norm_num) (by positivity)
    have h1 : ((a ^ 2)⁻¹ : ℝ) ^ (-((1 : ℝ) + 1) / 2) = a ^ 2 := by
      rw [show (-((1 : ℝ) + 1) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one] at h
    rw [show a ^ 2 / 2 = a ^ 2 * (1 / 2) * 1 by ring, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [Real.rpow_one, Real.rpow_ofNat]
    rw [neg_mul, inv_mul_eq_div]
    field_simp
  have hint1 (c : ℝ) : ∫ v, ‖v‖⁻¹ * maxwellian s.mass kB T c 0 v = 2 * c / (√Real.pi * a) := by
    have h1 (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖⁻¹ * maxwellian s.mass kB T c 0 v =
        c / (√Real.pi * a) ^ 3 * (‖v‖⁻¹ * Real.exp (-(‖v‖ ^ 2 / a ^ 2))) := by
      rw [maxwellian, ← ha, sub_zero]
      ring
    simp only [h1]
    rw [integral_const_mul,
      integral_fun_norm_addHaar volume fun y => y⁻¹ * Real.exp (-(y ^ 2 / a ^ 2))]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul,
      nsmul_eq_mul, hV, hrad]
    have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
    have hp0 : √Real.pi ≠ 0 := by positivity
    push_cast
    nth_rw 2 [← hpi]
    field_simp
    ring
  refine ⟨?_, hint1 n⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [maxwellian]
  · exact Integrable.of_integral_ne_zero (by rw [hint1]; positivity)

/-- The friction force along the vector `e` on a Maxwellian that moves with the small velocity `u`,
to first order in `u`. The perturbation is `m (u ⬝ v) / (k_B T)`, and each electron loses momentum
at the rate `m v ν(|v|)` with the deflection frequency `ν = C / v³`. -/
lemma integral_friction_lorentz (hT : 0 < (T : ℝ)) (n C : ℝ) (u e : EuclideanSpace ℝ (Fin 3)) :
    ∫ v, s.mass * ⟪e, v⟫_ℝ * (C / ‖v‖ ^ 3) *
      (s.mass * ⟪u, v⟫_ℝ / (kB * T) * maxwellian s.mass kB T n 0 v) =
        s.mass * n * s.lorentzFrictionFrequency kB T C * ⟪e, u⟫_ℝ := by
  set g : ℝ → ℝ := fun y => (y ^ 3)⁻¹ * (n / (√Real.pi * thermalSpeed s.mass kB T) ^ 3 *
    Real.exp (-(y ^ 2 / thermalSpeed s.mass kB T ^ 2))) with hg
  have hgM (v : EuclideanSpace ℝ (Fin 3)) : g ‖v‖ = (‖v‖ ^ 3)⁻¹ * maxwellian s.mass kB T n 0 v := by
    simp [hg, maxwellian]
  have hg2 (v : EuclideanSpace ℝ (Fin 3)) :
      ‖v‖ ^ 2 * g ‖v‖ = ‖v‖⁻¹ * maxwellian s.mass kB T n 0 v := by
    rw [hgM]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have := norm_ne_zero_iff.mpr hv
      field_simp
  obtain ⟨h1, h2⟩ := s.integral_inv_norm kB hT n
  have h := integral_inner_mul_inner_mul_radial e u (g := g) (by simpa only [hg2] using h1)
    (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖).aestronglyMeasurable
  simp only [hg2, h2] at h
  have hfun (v : EuclideanSpace ℝ (Fin 3)) : s.mass * ⟪e, v⟫_ℝ * (C / ‖v‖ ^ 3) *
      (s.mass * ⟪u, v⟫_ℝ / (kB * T) * maxwellian s.mass kB T n 0 v) =
        s.mass ^ 2 * C / (kB * T) * (⟪e, v⟫_ℝ * ⟪u, v⟫_ℝ * g ‖v‖) := by
    rw [hgM]
    ring
  simp only [hfun]
  rw [integral_const_mul, h, lorentzFrictionFrequency,
    ← mass_mul_thermalSpeed_sq_div_two s.mass_pos kB T]
  have hm := s.mass_ne_zero
  have hpi : √Real.pi ≠ 0 := by positivity
  have hvt := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  field_simp
  ring

/-- The conductivity of the Lorentz model is larger by the factor `32 / (3π)` than that of a moving
Maxwellian, `n q² / (m ν_m)`. -/
lemma lorentzConductivity_eq_mul (hT : 0 < (T : ℝ)) (n : ℝ) (hC : C ≠ 0) :
    s.lorentzConductivity kB T n C = 32 / (3 * Real.pi) *
      (n * s.charge ^ 2 / (s.mass * s.lorentzFrictionFrequency kB T C)) := by
  have hm := s.mass_ne_zero
  have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hp0 : √Real.pi ≠ 0 := by positivity
  have hvt := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  rw [lorentzConductivity, lorentzFrictionFrequency]
  nth_rw 2 [← hpi]
  field_simp
  ring

/-!

## D. The scaling with temperature and charge

-/

/-- For Coulomb collisions with ions of charge number `Z` in a neutral plasma the coefficient is
`C = Z n q⁴ log Λ / (4π ε₀² m²)`. The conductivity is then proportional to `T^(3/2) / (Z log Λ)` and
independent of the density. -/
lemma lorentzConductivity_coulomb (hn : n ≠ 0) (hq : s.charge ≠ 0) {𝓕 : FreeSpace}
    {Z logΛ : ℝ} (hZ : Z ≠ 0) (hL : logΛ ≠ 0) (T : Temperature) :
    s.lorentzConductivity kB T n
        (Z * n * s.charge ^ 4 * logΛ / (4 * Real.pi * 𝓕.ε₀ ^ 2 * s.mass ^ 2)) =
      64 * √2 * √Real.pi * 𝓕.ε₀ ^ 2 * (kB * T) ^ (3 / 2 : ℝ) /
        (Z * s.charge ^ 2 * √s.mass * logΛ) := by
  have hε := 𝓕.ε₀_ne_zero
  have hm := s.mass_pos
  have hkT : 0 ≤ kB * (T : ℝ) := mul_nonneg kB.val_nonneg T.val.2
  have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hp0 : √Real.pi ≠ 0 := by positivity
  have hv : thermalSpeed s.mass kB T = √2 * √(kB * T) / √s.mass := by
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_div (by positivity),
      ← Real.sqrt_sq (thermalSpeed_nonneg s.mass kB T), thermalSpeed_sq s.mass_pos, mul_assoc]
  have h32 : (kB * (T : ℝ)) ^ (3 / 2 : ℝ) = √(kB * T) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hkT]
    norm_num
  have h2 : √2 ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt zero_le_two]
  have hmm : √s.mass ^ 2 = s.mass := Real.sq_sqrt hm.le
  have hm0 : √s.mass ≠ 0 := by positivity
  rw [lorentzConductivity, hv, h32, div_pow, mul_pow, h2]
  nth_rw 2 3 [← hmm]
  nth_rw 2 [← hpi]
  field_simp
  ring

end ClassicalMechanics.ChargedParticle
