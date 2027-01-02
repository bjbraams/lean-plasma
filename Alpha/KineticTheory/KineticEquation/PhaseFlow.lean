/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Alpha.KineticTheory.KineticEquation.Basic
import Alpha.Mathematics.ForMathlib.VolumePreservingFlow
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!

# The flow of particles in phase space

The distribution function is constant along the orbits of the particles.

## i. Overview

The motion of all particles of a species in given electric and magnetic fields is a flow on the
phase space of positions and velocities. The flow takes the position and velocity of a particle at
the time zero to those at another time. The existence of the flow is assumed here and not proved.

The Lorentz force has no divergence with respect to the velocity, so that the flow preserves the
volume of phase space. Solutions of the Vlasov equation are transported by the flow, and therefore
the integral of any function of the distribution function is conserved.

## ii. Key results

- `ChargedParticle.IsPhaseFlow` : The flow of particles in phase space.
- `ChargedParticle.IsPhaseFlow.measurePreserving` : Liouville's theorem.
- `ChargedParticle.IsVlasovSolution.comp_phaseFlow` : The transport of solutions by the flow.
- `ChargedParticle.IsVlasovSolution.integral_comp_eq` : The conservation of integrals over phase
  space.

## iii. Table of contents

- A. The flow
- B. Conservation of volume
- C. Transport of solutions

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open KineticTheory
open Time Space Electromagnetism Matrix MeasureTheory

/-!

## A. The flow

-/

/-- The map `Φ t` takes the position and velocity at time zero of every particle of
species `S` in the fields `E` and `B` to the position and velocity at time `t`. It is twice
continuously differentiable and bijective. -/
structure IsPhaseFlow (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (Φ : Time → Space × EuclideanSpace ℝ (Fin 3) → Space × EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The flow is twice continuously differentiable in time, position and velocity. -/
  contDiff : ContDiff ℝ 2 ↿Φ
  /-- At time zero the flow is the identity. -/
  initial : ∀ z, Φ 0 z = z
  /-- The flow at each time is bijective. -/
  bijective : ∀ t, Function.Bijective (Φ t)
  /-- The position of each particle follows a solution of the equation of motion. -/
  trajectory : ∀ z, S.IsSolution E B fun t => (Φ t z).1
  /-- The second component of the flow is the velocity of the particle. -/
  velocity : ∀ z t, ∂ₜᵥ (fun t => (Φ t z).1) t = (Φ t z).2

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {Φ : Time → Space × EuclideanSpace ℝ (Fin 3) → Space × EuclideanSpace ℝ (Fin 3)}

/-- The vector field `(v, F / m)` on phase space, where `F` is the Lorentz force. -/
noncomputable def phaseVelocity (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (t : Time) (z : Space × EuclideanSpace ℝ (Fin 3)) : Space × EuclideanSpace ℝ (Fin 3) :=
  (∑ j, z.2 j • basis j, S.mass⁻¹ • S.lorentzForce E B t z.1 z.2)

/-- The flow as a function of a real time parameter satisfies the equations of motion. -/
private lemma IsPhaseFlow.hasDerivAt (h : S.IsPhaseFlow E B Φ)
    (z : Space × EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun r : ℝ => Φ (r • (1 : Time)) z)
      (S.phaseVelocity E B (r • (1 : Time)) (Φ (r • (1 : Time)) z)) r := by
  have hx := (h.trajectory z).differentiable_position
  have hv := (h.trajectory z).differentiable_velocity
  have hline : HasDerivAt (fun r : ℝ => r • (1 : Time)) (1 : Time) r := by
    simpa using (hasDerivAt_id r).smul_const (1 : Time)
  have hfun : (fun t => (Φ t z).2) = ∂ₜᵥ fun t => (Φ t z).1 :=
    funext fun t => (h.velocity z t).symm
  have hpos : fderiv ℝ (fun t => (Φ t z).1) (r • (1 : Time)) 1 =
      ∑ j, (Φ (r • (1 : Time)) z).2 j • basis j := by
    ext i
    rw [← h.velocity]
    simp [derivVec_space hx, deriv_space hx, Time.deriv_eq, basis_apply]
  have hvel : fderiv ℝ (fun t => (Φ t z).2) (r • (1 : Time)) 1 =
      S.mass⁻¹ • S.lorentzForce E B (r • (1 : Time)) (Φ (r • (1 : Time)) z).1
        (Φ (r • (1 : Time)) z).2 := by
    rw [hfun, ← h.velocity, ← (h.trajectory z).acceleration_eq, Time.deriv_eq]
  have hv' : Differentiable ℝ fun t => (Φ t z).2 := by
    rwa [hfun]
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • (1 : Time)) r
    (hx (r • (1 : Time))).hasFDerivAt hline
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • (1 : Time)) r
    (hv' (r • (1 : Time))).hasFDerivAt hline
  rw [hpos] at h1
  rw [hvel] at h2
  exact HasDerivAt.prodMk h1 h2

/-!

## B. Conservation of volume

-/

/-- The Lorentz force is a differentiable function of position and velocity if the fields are
differentiable functions of position. -/
private lemma differentiable_lorentzForce {t : Time} (hE : Differentiable ℝ (E t))
    (hB : Differentiable ℝ (B t)) : Differentiable ℝ ↿(S.lorentzForce E B t) := by
  have h1 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) => E t z.1 :=
    hE.comp differentiable_fst
  have h2 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) => B t z.1 :=
    hB.comp differentiable_fst
  refine differentiable_euclidean.mpr fun i => ?_
  fin_cases i <;>
  simp only [Function.HasUncurry.uncurry, id, lorentzForce, PiLp.smul_apply, PiLp.add_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two] <;>
  fun_prop

/-- The vector field on phase space has no divergence. -/
private lemma trace_fderiv_phaseVelocity {t : Time} {z : Space × EuclideanSpace ℝ (Fin 3)}
    (hF : Differentiable ℝ ↿(S.lorentzForce E B t)) :
    LinearMap.trace ℝ _ (fderiv ℝ (S.phaseVelocity E B t) z :
      Space × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Space × EuclideanSpace ℝ (Fin 3)) = 0 := by
  have hd1 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      ∑ j, z.2 j • (basis j : Space) := by fun_prop
  have hd2 : Differentiable ℝ fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      S.mass⁻¹ • S.lorentzForce E B t z.1 z.2 := hF.fun_const_smul _
  have hfd (w : Space × EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (S.phaseVelocity E B t) z w =
      (fderiv ℝ (fun z : Space × EuclideanSpace ℝ (Fin 3) => ∑ j, z.2 j • (basis j : Space)) z w,
        fderiv ℝ (fun z : Space × EuclideanSpace ℝ (Fin 3) =>
          S.mass⁻¹ • S.lorentzForce E B t z.1 z.2) z w) := by
    exact congrArg (fun L => L w) ((hd1 z).hasFDerivAt.prodMk (hd2 z).hasFDerivAt).fderiv
  have h1 (w : Space) : fderiv ℝ (fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      ∑ j, z.2 j • (basis j : Space)) z (w, 0) = 0 := by
    have hg : Differentiable ℝ fun v : EuclideanSpace ℝ (Fin 3) =>
        ∑ j, v j • (basis j : Space) := by fun_prop
    have hl := (hg z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := Space) (p := z))
    exact (congrArg (fun L => L (w, 0)) hl.fderiv).trans (map_zero (fderiv ℝ _ z.2))
  have h2 (i : Fin 3) : (fderiv ℝ (fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      S.mass⁻¹ • S.lorentzForce E B t z.1 z.2) z (0, EuclideanSpace.single i 1)) i =
        S.mass⁻¹ * fderiv ℝ (fun v => S.lorentzForce E B t z.1 v i) z.2
          (EuclideanSpace.single i 1) := by
    have hFi : Differentiable ℝ fun v => S.lorentzForce E B t z.1 v i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp
        (hF.comp ((differentiable_const z.1).prodMk differentiable_id))
    have hl : HasFDerivAt (fun v => (S.mass⁻¹ • S.lorentzForce E B t z.1 v) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (fun z : Space ×
          EuclideanSpace ℝ (Fin 3) => S.mass⁻¹ • S.lorentzForce E B t z.1 z.2) z).comp
            (.inr ℝ Space _))) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.2
        (HasFDerivAt.comp (f := fun v => (z.1, v)) z.2 (hd2 z).hasFDerivAt
          ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)))
    exact congrArg (fun L => L (EuclideanSpace.single i 1))
      (hl.unique ((hFi z.2).hasFDerivAt.const_mul S.mass⁻¹))
  classical
  let e := (basis (d := 3)).toBasis.prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, e, Module.Basis.prod_repr_inl,
    Module.Basis.prod_repr_inr, ContinuousLinearMap.coe_coe, hfd,
    Sum.elim_inl, Sum.elim_inr, Module.Basis.prod_apply, Function.comp_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, h1, map_zero, _root_.zero_apply, Finset.sum_const_zero, zero_add,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, h2, ← Finset.mul_sum,
    sum_deriv_lorentzForce, mul_zero]

/-- **Liouville's theorem.** The flow of charged particles in an electromagnetic field preserves the
volume of phase space. -/
lemma IsPhaseFlow.measurePreserving (h : S.IsPhaseFlow E B Φ) (hE : ∀ t, Differentiable ℝ (E t))
    (hB : ∀ t, Differentiable ℝ (B t)) (t : Time) :
    MeasurePreserving (Φ t) (volume.prod volume) (volume.prod volume) := by
  have ht : t.val • (1 : Time) = t := by
    ext
    simp
  have hb (r : ℝ) : Differentiable ℝ (S.phaseVelocity E B (r • (1 : Time))) := by
    refine Differentiable.prodMk (by fun_prop)
      ((differentiable_lorentzForce (hE _) (hB _)).fun_const_smul _)
  have hline : ContDiff ℝ 2 fun p : ℝ × (Space × EuclideanSpace ℝ (Fin 3)) =>
      (p.1 • (1 : Time), p.2) := by fun_prop
  have hflow := measurePreserving_flow (volume.prod volume) (Φ := fun r : ℝ => Φ (r • (1 : Time)))
    (b := fun r : ℝ => S.phaseVelocity E B (r • (1 : Time))) (h.contDiff.comp hline)
    (fun z => by simp only [zero_smul, h.initial]) (fun r z => h.hasDerivAt z r) hb
    (fun r z => trace_fderiv_phaseVelocity (differentiable_lorentzForce (hE _) (hB _))) t.val
      (h.bijective _)
  rwa [ht] at hflow

/-!

## C. Transport of solutions

-/

variable {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A solution of the Vlasov equation is transported by the flow. -/
lemma IsVlasovSolution.comp_phaseFlow (hf : S.IsVlasovSolution E B f)
    (h : S.IsPhaseFlow E B Φ) (t : Time) (z : Space × EuclideanSpace ℝ (Fin 3)) :
    f t (Φ t z).1 (Φ t z).2 = f 0 z.1 z.2 := by
  have h1 := hf.eq_on_trajectory (h.trajectory z) t 0
  rwa [h.velocity, h.velocity, h.initial] at h1

/-- The integral over phase space of a function of the distribution function is conserved for
solutions of the Vlasov equation on the whole space. If the integral does not exist at one time, it
does not exist at any time. -/
lemma IsVlasovSolution.integral_comp_eq (hf : S.IsVlasovSolution E B f)
    (h : S.IsPhaseFlow E B Φ) (hE : ∀ t, Differentiable ℝ (E t))
    (hB : ∀ t, Differentiable ℝ (B t)) (t : Time) (G : ℝ → ℝ) :
    ∫ z : Space × EuclideanSpace ℝ (Fin 3), G (f t z.1 z.2) ∂(volume.prod volume) =
      ∫ z : Space × EuclideanSpace ℝ (Fin 3), G (f 0 z.1 z.2) ∂(volume.prod volume) := by
  have hc : Continuous (Φ t) :=
    h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← (h.measurePreserving hE hB t).integral_comp
    (hc.measurableEmbedding (h.bijective t).injective)]
  simp only [hf.comp_phaseFlow h]

end ClassicalMechanics.ChargedParticle
