/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.Maxwellian.Basic
public import Alpha.Plasma.Equilibrium.HarrisSheet
public import Alpha.Plasma.KineticEquation.VlasovMaxwell
import Alpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# The kinetic Harris sheet

An exact stationary solution of the Vlasov–Maxwell system for a plane current sheet.

## i. Overview

The Harris sheet is an exact stationary solution of the Vlasov–Maxwell system. The magnetic field is
`B₀ tanh (x / a)` along the second axis and there is no electric field. Each species has the density
`n₀ / cosh² (x / a)` and a Maxwellian velocity distribution with uniform temperature `T` and uniform
drift `V` along the third axis. The energy `m v² / 2` and the canonical momentum
`P = m v_z - q B₀ a log cosh (x / a)` along the third axis are first integrals, and the distribution
is a multiple of `exp (-(m v² / 2 - V P) / (k_B T))` if

`q V B₀ a = 2 k_B T`.

The drifts of electrons and positive ions are therefore opposite. Charge neutrality requires
`∑ q n₀ = 0`, and Ampère's law then requires that the pressure at the center balances the magnetic
pressure far from the sheet, `∑ n₀ k_B T = B₀² / (2 μ₀)`. The current density and the pressure are
those of the fluid equilibrium.

## ii. Key results

- `Plasma.HarrisSheet.harrisDistribution` : The drifting Maxwellian of a species.
- `Plasma.HarrisSheet.harrisDistribution_eq` : The distribution in terms of first integrals.
- `Plasma.HarrisSheet.isVlasovSolution_iff` : The condition on the drift.
- `Plasma.HarrisSheet.isVlasovMaxwellSolution` : The stationary solution.

## iii. Table of contents

- A. The distribution functions
- B. The Vlasov equation
- C. Maxwell's equations

## iv. References

* E. G. Harris, On a plasma sheath separating regions of oppositely directed magnetic field.
  [ref: harris_1962]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism InnerProductSpace Matrix Space Time
  KineticTheory.VelocityDistribution

namespace HarrisSheet

variable (H : HarrisSheet) (s : ChargedParticle) (kB : BoltzmannConstant) (T : Temperature)
  {n₀ V : ℝ}

/-!

## A. The distribution functions

-/

/-- The magnetic field of the sheet as a vector field in space. The first axis is normal to the
sheet and the field is along the second axis. -/
noncomputable def sheetField (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  H.magneticField (x 0) • EuclideanSpace.single 1 1

/-- The density `n₀ / cosh² (x / a)`. -/
noncomputable def harrisDensity (n₀ x : ℝ) : ℝ := n₀ / Real.cosh (x / H.a) ^ 2

/-- The Maxwellian with the density `n₀ / cosh² (x / a)` and the drift `V` along the third axis. -/
noncomputable def harrisDistribution (n₀ V : ℝ) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  maxwellian s.mass kB T (H.harrisDensity n₀ (x 0)) (V • EuclideanSpace.single 2 1) v

/-- The distribution function at a point is a Maxwellian. -/
lemma harrisDistribution_apply (n₀ V : ℝ) (x : Space) : H.harrisDistribution s kB T n₀ V x =
    maxwellian s.mass kB T (H.harrisDensity n₀ (x 0)) (V • EuclideanSpace.single 2 1) := rfl

/-- The canonical momentum along the third axis, with the component `-B₀ a log cosh (x / a)` of the
vector potential. -/
noncomputable def sheetMomentum (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.mass * v 2 - s.charge * (H.B₀ * H.a * Real.log (Real.cosh (x 0 / H.a)))

/-- The squared distance to the drift velocity. -/
private lemma norm_sub_drift_sq (V : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v - V • EuclideanSpace.single 2 1‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + (v 2 - V) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp

/-- If `q V B₀ a = 2 k_B T` then the distribution function is a multiple of
`exp (-(m v² / 2 - V P) / (k_B T))`, where `P` is the canonical momentum. -/
lemma harrisDistribution_eq (hT : 0 < (T : ℝ)) (hV : s.charge * V * H.B₀ * H.a = 2 * (kB * T))
    (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    H.harrisDistribution s kB T n₀ V x v =
      n₀ / (√Real.pi * thermalSpeed s.mass kB T) ^ 3 * Real.exp
          (-(s.mass * V ^ 2 / (2 * (kB * T)))) *
        Real.exp (-((s.kineticEnergy v - V * H.sheetMomentum s x v) / (kB * T))) := by
  have hm := s.mass_pos
  have hkT : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hc := Real.cosh_pos (x 0 / H.a)
  have hexp : (Real.cosh (x 0 / H.a) ^ 2)⁻¹ =
      Real.exp (-(2 * Real.log (Real.cosh (x 0 / H.a)))) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hc, sq]
  have hkin : s.kineticEnergy v = s.mass * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 2 := by
    have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [kineticEnergy, ← h1]
    ring
  rw [harrisDistribution, maxwellian, norm_sub_drift_sq, thermalSpeed_sq s.mass_pos, harrisDensity,
    div_eq_mul_inv, div_eq_mul_inv n₀ (Real.cosh _ ^ 2), hexp,
    mul_assoc _ (Real.exp (-(s.mass * _ / _))), ← Real.exp_add, hkin, sheetMomentum]
  have h2 : n₀ * Real.exp (-(2 * Real.log (Real.cosh (x 0 / H.a)))) *
      ((√Real.pi * thermalSpeed s.mass kB T) ^ 3)⁻¹ *
        Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + (v 2 - V) ^ 2) / (2 * kB * T / s.mass))) =
      n₀ / (√Real.pi * thermalSpeed s.mass kB T) ^ 3 *
        Real.exp (-(2 * Real.log (Real.cosh (x 0 / H.a))) +
          -((v 0 ^ 2 + v 1 ^ 2 + (v 2 - V) ^ 2) / (2 * kB * T / s.mass))) := by
    rw [Real.exp_add]
    ring
  rw [h2]
  congr 2
  generalize Real.log (Real.cosh (x 0 / H.a)) = L
  have hk := kB.val_pos.ne'
  have hT' := hT.ne'
  have hm' := hm.ne'
  field_simp
  linear_combination 2 * L * hV

/-!

## B. The Vlasov equation

-/

/-- The derivative of the density is the density times `-(2 / a) tanh (x / a)`. -/
private lemma hasDerivAt_harrisDensity (n₀ x : ℝ) :
    HasDerivAt (H.harrisDensity n₀)
      (-(2 / H.a * Real.tanh (x / H.a)) * H.harrisDensity n₀ x) x := by
  have hc := (Real.cosh_pos (x / H.a)).ne'
  have ha := H.a_pos.ne'
  have h1 := (((hasDerivAt_id' x).div_const H.a).cosh.fun_pow 2).fun_inv (pow_ne_zero 2 hc)
  refine (h1.const_mul n₀).congr_deriv ?_
  rw [harrisDensity, Real.tanh_eq_sinh_div_cosh]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- The power of the magnetic force in the frame with the drift velocity `V e_z`, divided by the
mass. Only the normal component of the velocity contributes. -/
private lemma inner_sub_drift_lorentzForce (t : Time) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v - V • EuclideanSpace.single 2 1,
      s.mass⁻¹ • s.lorentzForce 0 (fun _ => H.sheetField) t x v⟫_ℝ =
        -(s.charge / s.mass * V * v 0 * H.magneticField (x 0)) := by
  simp only [lorentzForce, sheetField, inner_eq_three, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two, smul_eq_mul,
    Pi.zero_apply, PiLp.zero_apply, PiLp.single_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, mul_one, zero_sub,
    zero_add, mul_neg, zero_ne_one, sub_self, add_zero]
  ring

/-- The left side of the Vlasov equation for the distribution of the sheet. -/
lemma kineticDeriv_harrisDistribution (t : Time) (x : Space) (v : EuclideanSpace ℝ (Fin 3))
    (hT : 0 < (T : ℝ)) :
    kineticDeriv s.mass (s.lorentzForce 0 fun _ => H.sheetField)
        (fun _ => H.harrisDistribution s kB T n₀ V) t x v =
      (s.charge * V * H.B₀ / (kB * T) - 2 / H.a) * Real.tanh (x 0 / H.a) * v 0 *
        H.harrisDistribution s kB T n₀ V x v := by
  have hm := s.mass_pos.ne'
  have hk := kB.val_pos.ne'
  have hT' := hT.ne'
  have hvt := (thermalSpeed_pos s.mass_pos kB T hT).ne'
  set w := (√Real.pi * thermalSpeed s.mass kB T) ^ 3
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v =>
    Real.exp (-(‖v - V • EuclideanSpace.single 2 1‖ ^ 2 / thermalSpeed s.mass kB T ^ 2)) with hg
  have hf (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : H.harrisDistribution s kB T n₀ V x v =
      H.harrisDensity n₀ (x 0) / w * g v := rfl
  -- The derivatives with respect to the position.
  have hx (j : Fin 3) : ∂[j] (fun x => H.harrisDistribution s kB T n₀ V x v) x =
      if j = 0 then -(2 / H.a * Real.tanh (x 0 / H.a)) * H.harrisDistribution s kB T n₀ V x v
        else 0 := by
    have h1 : HasFDerivAt (fun x : Space => x 0) (fderiv ℝ (fun x : Space => x 0) x) x :=
      (by fun_prop : DifferentiableAt ℝ (fun x : Space => x 0) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Space => H.harrisDensity n₀ (x 0)) _ x :=
      (H.hasDerivAt_harrisDensity n₀ (x 0)).comp_hasFDerivAt (f := fun x : Space => x 0) x h1
    have h3 := (h2.mul_const w⁻¹).mul_const (g v)
    have h4 : fderiv ℝ (fun x : Space => x 0) x (Space.basis j) = if j = 0 then 1 else 0 := by
      rw [← Space.deriv_eq, Space.deriv_component]
    simp only [hf, div_eq_mul_inv (H.harrisDensity n₀ _) w]
    rw [Space.deriv_eq, h3.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, h4]
    split_ifs <;> ring
  -- The derivative with respect to the velocity.
  have hv (y : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (H.harrisDistribution s kB T n₀ V x) v y =
      -(2 * ⟪v - V • EuclideanSpace.single 2 1, y⟫_ℝ / thermalSpeed s.mass kB T ^ 2) *
        H.harrisDistribution s kB T n₀ V x v := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v - V • EuclideanSpace.single 2 1)
        (ContinuousLinearMap.id ℝ _) v := (hasFDerivAt_id v).sub_const _
    have h2 := (((h1.norm_sq.mul_const (thermalSpeed s.mass kB T ^ 2)⁻¹).fun_neg).exp).const_mul
      (H.harrisDensity n₀ (x 0) / w)
    have h3 : HasFDerivAt (H.harrisDistribution s kB T n₀ V x) _ v := h2
    rw [h3.fderiv]
    simp only [hf, hg, _root_.smul_apply, _root_.neg_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv]
    ring
  have ht : ∂ₜ (fun _ : Time => H.harrisDistribution s kB T n₀ V x v) t = 0 := by
    simp [Time.deriv_eq]
  rw [kineticDeriv, ht, ← map_smul, hv, H.inner_sub_drift_lorentzForce s,
    thermalSpeed_sq s.mass_pos]
  simp only [hx, Fin.sum_univ_three, smul_eq_mul, magneticField]
  simp only [Fin.isValue, ↓reduceIte, neg_mul, mul_neg, _root_.one_ne_zero, mul_zero, add_zero,
    Fin.reduceEq, zero_add]
  field_simp
  ring

/-- The distribution function satisfies the Vlasov equation in the field of the sheet if and only if
the drift velocity satisfies `q V B₀ a = 2 k_B T`. -/
lemma isVlasovSolution_iff (hT : 0 < (T : ℝ)) (hn : n₀ ≠ 0) :
    IsVlasovSolution s.mass (s.lorentzForce 0 fun _ => H.sheetField)
        (fun _ => H.harrisDistribution s kB T n₀ V) ↔
      s.charge * V * H.B₀ * H.a = 2 * (kB * T) := by
  have ha := H.a_pos.ne'
  have hk := kB.val_pos.ne'
  have hT' := hT.ne'
  have hiff : s.charge * V * H.B₀ / (kB * T) - 2 / H.a = 0 ↔
      s.charge * V * H.B₀ * H.a = 2 * (kB * T) := by
    rw [sub_eq_zero, div_eq_div_iff (mul_ne_zero hk hT') ha]
  rw [← hiff]
  constructor
  · intro h
    have h1 := h.equation 0 (H.a • Space.basis 0) (EuclideanSpace.single 0 1)
    rw [H.kineticDeriv_harrisDistribution s kB T _ _ _ hT] at h1
    have hx : (H.a • Space.basis 0 : Space) 0 = H.a := by simp
    have h2 : H.harrisDistribution s kB T n₀ V (H.a • Space.basis 0)
        (EuclideanSpace.single 0 1) ≠ 0 := by
      have := (thermalSpeed_pos s.mass_pos kB T hT).ne'
      have := (Real.cosh_pos ((H.a • Space.basis 0 : Space) 0 / H.a)).ne'
      have := Real.pi_pos
      unfold harrisDistribution maxwellian harrisDensity
      positivity
    have h3 : Real.tanh (1 : ℝ) ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.mpr one_pos).ne' (Real.cosh_pos 1).ne'
    rw [hx, div_self ha] at h1
    simpa [h2, h3] using h1
  · intro h
    refine ⟨fun t x v => ?_, ?_⟩
    · rw [H.kineticDeriv_harrisDistribution s kB T _ _ _ hT, h]
      ring
    · have h1 : Differentiable ℝ fun q : Time × Space × EuclideanSpace ℝ (Fin 3) =>
          q.2.1 0 / H.a := by fun_prop
      have h2 : Differentiable ℝ fun q : Time × Space × EuclideanSpace ℝ (Fin 3) =>
          ‖q.2.2 - V • EuclideanSpace.single 2 1‖ ^ 2 :=
        (by fun_prop : Differentiable ℝ fun q : Time × Space × EuclideanSpace ℝ (Fin 3) =>
          q.2.2 - V • EuclideanSpace.single 2 1).norm_sq ℝ
      simp only [harrisDistribution, maxwellian, harrisDensity, Function.HasUncurry.uncurry, id_eq,
        div_eq_mul_inv]
      exact (((h1.cosh.pow 2).inv fun q => (pow_pos (Real.cosh_pos _) 2).ne').const_mul n₀
        |>.mul_const _).mul (h2.mul_const _).neg.exp

/-!

## C. Maxwell's equations

-/

/-- The curl and the divergence of the magnetic field of the sheet. -/
lemma curl_sheetField (𝓕 : FreeSpace) (x : Space) :
    (∇ ⨯ H.sheetField) x =
      (𝓕.μ₀ * H.currentDensity 𝓕 (x 0)) • EuclideanSpace.single 2 1 ∧
      (∇ ⬝ H.sheetField) x = 0 := by
  have h1 (j : Fin 3) : ∂[j] (fun x : Space => H.magneticField (x 0)) x =
      if j = 0 then 𝓕.μ₀ * H.currentDensity 𝓕 (x 0) else 0 := by
    have h2 : HasFDerivAt (fun x : Space => x 0) (fderiv ℝ (fun x : Space => x 0) x) x :=
      (by fun_prop : DifferentiableAt ℝ (fun x : Space => x 0) x).hasFDerivAt
    have h3 : HasFDerivAt (fun x : Space => H.magneticField (x 0)) _ x :=
      (H.hasDerivAt_magneticField 𝓕 (x 0)).comp_hasFDerivAt (f := fun x : Space => x 0) x h2
    have h4 : fderiv ℝ (fun x : Space => x 0) x (Space.basis j) = if j = 0 then 1 else 0 := by
      rw [← Space.deriv_eq, Space.deriv_component]
    rw [Space.deriv_eq, h3.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, h4, mul_ite, mul_one, mul_zero]
  have h0 (j : Fin 3) : ∂[j] (fun _ : Space => (0 : ℝ)) x = 0 := by simp [Space.deriv_eq]
  have c0 : (fun x => H.sheetField x 0) = fun _ => 0 := by funext x; simp [sheetField]
  have c1 : (fun x => H.sheetField x 1) = fun x => H.magneticField (x 0) := by
    funext x
    simp [sheetField]
  have c2 : (fun x => H.sheetField x 2) = fun _ => 0 := by funext x; simp [sheetField]
  constructor
  · refine ext_three ?_ ?_ ?_ <;> simp [curl, c0, c1, c2, h1, h0]
  · simp [Space.div, Fin.sum_univ_three, c0, c1, c2, h1, h0]

/-- The magnetic field of the sheet is differentiable. -/
lemma differentiable_sheetField (𝓕 : FreeSpace) : Differentiable ℝ H.sheetField := fun x =>
  ((H.hasDerivAt_magneticField 𝓕 (x 0)).differentiableAt.comp x
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x 0) x)).smul_const _

/-- The kinetic Harris sheet. Let the drift velocities of the species satisfy
`q V B₀ a = 2 k_B T`, let the charge density at the center vanish, and let the pressure at the
center be `B₀² / (2 μ₀)`. Then the distribution functions and the magnetic field of the sheet are a
stationary solution of the Vlasov–Maxwell system without an electric field. -/
lemma isVlasovMaxwellSolution {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (T : ι → Temperature) {n₀ V : ι → ℝ} (hT : ∀ i, 0 < (T i : ℝ)) (hn : ∀ i, n₀ i ≠ 0)
    (hB : H.B₀ ≠ 0) (hV : ∀ i, (s i).charge * V i * H.B₀ * H.a = 2 * (kB * T i))
    (hneutral : ∑ i, (s i).charge * n₀ i = 0)
    (hpressure : ∑ i, n₀ i * (kB * T i) = H.B₀ ^ 2 / (2 * 𝓕.μ₀)) :
    IsVlasovMaxwellSolution 𝓕 s (fun i _ => H.harrisDistribution (s i) kB (T i) (n₀ i) (V i)) 0
      fun _ => H.sheetField := by
  have hc (x : Space) : (Real.cosh (x 0 / H.a)) ≠ 0 := (Real.cosh_pos _).ne'
  have hμ := 𝓕.μ₀_ne_zero
  have ha := H.a_pos.ne'
  have hBd : Differentiable ℝ ↿(fun _ => H.sheetField : MagneticField) := fun q =>
    (H.differentiable_sheetField 𝓕 q.2).comp q differentiableAt_snd
  refine ⟨fun i => (H.isVlasovSolution_iff (s i) kB (T i) (hT i) (hn i)).mpr (hV i),
    ⟨fun t x => ?_, fun t x => ?_, differentiable_const _, hBd⟩, fun t x => ?_, fun t x =>
      (H.curl_sheetField 𝓕 x).2⟩
  · have h1 : (0 : ElectricField) t = fun _ => 0 := rfl
    rw [h1]
    simp [Time.deriv_eq]
  · have h1 : ∂ₜ (fun t => (0 : ElectricField) t x) t = 0 := by simp [Time.deriv_eq]
    have hflux (i : ι) : particleFlux (H.harrisDistribution (s i) kB (T i) (n₀ i) (V i) x) =
        (H.harrisDensity (n₀ i) (x 0) * V i) • EuclideanSpace.single 2 1 := by
      have hne : H.harrisDensity (n₀ i) (x 0) ≠ 0 := div_ne_zero (hn i) (pow_ne_zero 2 (hc x))
      have hd := density_maxwellian (s i).mass_pos kB (u := V i • EuclideanSpace.single 2 1)
        (n := H.harrisDensity (n₀ i) (x 0)) (hT i)
      rw [harrisDistribution_apply, particleFlux_eq (by rwa [hd]), hd,
        meanVelocity_maxwellian (s i).mass_pos _ (hT i) hne, smul_smul]
    rw [h1, (H.curl_sheetField 𝓕 x).1, kineticCurrentDensity, smul_zero, smul_zero, add_zero]
    simp only [hflux, smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    congr 1
    have h2 (i : ι) : (s i).charge * (H.harrisDensity (n₀ i) (x 0) * V i) =
        n₀ i * (kB * T i) * (2 / (H.B₀ * H.a) / Real.cosh (x 0 / H.a) ^ 2) := by
      have h3 := hV i
      have := hc x
      rw [harrisDensity]
      field_simp
      linear_combination n₀ i * h3
    simp only [h2]
    rw [← Finset.sum_mul, hpressure, currentDensity]
    have := hc x
    field_simp
  · have h1 : (∇ ⬝ (0 : ElectricField) t) x = 0 := by
      simp [Space.div, Space.deriv_eq]
    have h2 : kineticChargeDensity s
        (fun i _ => H.harrisDistribution (s i) kB (T i) (n₀ i) (V i)) t x = 0 := by
      simp only [kineticChargeDensity, harrisDistribution_apply,
        density_maxwellian (s _).mass_pos _ (hT _)]
      have h3 (i : ι) : (s i).charge * H.harrisDensity (n₀ i) (x 0) =
          (s i).charge * n₀ i * (Real.cosh (x 0 / H.a) ^ 2)⁻¹ := by
        rw [harrisDensity]
        ring
      simp only [h3]
      rw [← Finset.sum_mul, hneutral, zero_mul]
    rw [h1, h2, zero_div]

/-- The sum of the pressures of the species is the pressure of the fluid equilibrium without
background plasma. -/
lemma sum_pressure_eq {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (T : ι → Temperature) {n₀ V : ι → ℝ} (hT : ∀ i, 0 < (T i : ℝ)) (hn : ∀ i, n₀ i ≠ 0)
    (hpressure : ∑ i, n₀ i * (kB * T i) = H.B₀ ^ 2 / (2 * 𝓕.μ₀)) (x : Space) :
    H.p₀ + ∑ i, VelocityDistribution.pressure
      (H.harrisDistribution (s i) kB (T i) (n₀ i) (V i) x) (s i).mass =
      H.pressure 𝓕 (x 0) := by
  have hc : Real.cosh (x 0 / H.a) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 (i : ι) : VelocityDistribution.pressure
      (H.harrisDistribution (s i) kB (T i) (n₀ i) (V i) x) (s i).mass =
      n₀ i * (kB * T i) * (Real.cosh (x 0 / H.a) ^ 2)⁻¹ := by
    have hne : H.harrisDensity (n₀ i) (x 0) ≠ 0 := div_ne_zero (hn i) (pow_ne_zero 2 hc)
    rw [harrisDistribution_apply, pressure_maxwellian (s i).mass_pos _ (hT i) hne, harrisDensity]
    ring
  simp only [h1]
  rw [← Finset.sum_mul, hpressure, pressure, div_eq_mul_inv]
  ring

end HarrisSheet

end Plasma
