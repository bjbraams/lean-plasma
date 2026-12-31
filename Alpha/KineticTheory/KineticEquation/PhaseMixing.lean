/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.KineticEquation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Alpha.Mathematics.ForMathlib.FourierDecay
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-!

# Free streaming and phase mixing

Density perturbations of free particles decay because the velocities differ.

## i. Overview

Particles without forces move with constant velocity. The distribution function at time `t` is
`f₀ (x - t v, v)` if it was `f₀ (x, v)` initially. It satisfies the Vlasov equation without fields.
Particles with different velocities move apart, and the perturbations of the density decay, although
the norms of the distribution function on phase space do not change.

The Fourier transform of the density at the wavevector `k` and time `t` is the Fourier transform of
the initial distribution function with respect to the position, at `k`, and with respect to the
velocity, at `t k`. It tends to zero for `k ≠ 0`. The rate depends on the smoothness in velocity. If
the transform with respect to the position has `N` integrable derivatives with respect to the
velocity, then the density decays at least as fast as `t^(-N)`.

The wavevector is measured in cycles per unit length, as in Mathlib's Fourier transform, and the
usual wavevector is `2 π k`.

## ii. Key results

- `KineticTheory.freeStreaming` : The distribution function of free particles.
- `KineticTheory.isVlasovSolution_freeStreaming` : It satisfies the Vlasov equation without fields.
- `KineticTheory.fourier_density_freeStreaming` : The Fourier transform of the density.
- `KineticTheory.tendsto_fourier_density_freeStreaming` : Phase mixing.
- `KineticTheory.norm_fourier_density_freeStreaming_le` : The rate of decay for smooth functions.
- `KineticTheory.eLpNorm_freeStreaming` : The conservation of the norms on phase space.

## iii. Table of contents

- A. Free streaming
- B. The Fourier transform of the density
- C. Phase mixing
- D. Conservation of norms

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace KineticTheory

open ClassicalMechanics Filter FourierTransform MeasureTheory Space Topology VelocityDistribution

open scoped Real

/-!

## A. Free streaming

-/

/-- The distribution function at time `t` of free particles, for the initial distribution function
`f₀`. A particle with the position `x` and the velocity `v` at time `t` was at `x - t v`
initially. -/
noncomputable def freeStreaming (f₀ : Space → VelocityDistribution) (t : Time) (x : Space) :
    VelocityDistribution :=
  fun v => f₀ (x - t.val • basis.repr.symm v) v

/-- Free streaming does not change the distribution function at the initial time. -/
@[simp]
lemma freeStreaming_zero (f₀ : Space → VelocityDistribution) : freeStreaming f₀ 0 = f₀ := by
  funext x v
  simp [freeStreaming]

/-- Free streaming for the time `t₁` and then `t₂` is free streaming for the time `t₁ + t₂`. -/
lemma freeStreaming_freeStreaming (f₀ : Space → VelocityDistribution) (t₁ t₂ : Time) :
    freeStreaming (freeStreaming f₀ t₁) t₂ = freeStreaming f₀ (t₁ + t₂) := by
  funext x v
  simp only [freeStreaming, Time.add_val, add_smul]
  congr 1
  abel

/-- The distribution function of free particles satisfies the Vlasov equation without electric and
magnetic field. -/
lemma isVlasovSolution_freeStreaming (S : ChargedParticle) {f₀ : Space → VelocityDistribution}
    (hf : Differentiable ℝ ↿f₀) : S.IsVlasovSolution 0 0 (freeStreaming f₀) := by
  have hd : Differentiable ℝ ↿(freeStreaming f₀) := by
    have h : Differentiable ℝ fun z : Time × Space × EuclideanSpace ℝ (Fin 3) =>
        (z.2.1 - z.1.val • basis.repr.symm z.2.2, z.2.2) := by
      have ht : Differentiable ℝ Time.val := Time.val_differentiable
      have hr : Differentiable ℝ (basis.repr.symm : EuclideanSpace ℝ (Fin 3) → Space) :=
        basis.repr.symm.toContinuousLinearEquiv.differentiable
      have h1 : Differentiable ℝ fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => z.1.val :=
        ht.comp differentiable_fst
      have h2 : Differentiable ℝ fun z : Time × Space × EuclideanSpace ℝ (Fin 3) =>
          (basis.repr.symm z.2.2 : Space) :=
        hr.comp (f := fun z : Time × Space × EuclideanSpace ℝ (Fin 3) => z.2.2) (by fun_prop)
      exact Differentiable.prodMk (Differentiable.sub (by fun_prop) (h1.fun_smul h2))
        (by fun_prop)
    exact hf.comp h
  refine ⟨fun t x v => ?_, hd⟩
  have hF : S.lorentzForce 0 0 t x v = 0 := by
    simp [ChargedParticle.lorentzForce]
  have hsum : ∑ j, v j • (basis j : Space) = basis.repr.symm v := by
    ext i
    simp [basis_apply]
  rw [ChargedParticle.vlasovOperator_eq_fderiv (hd _), hF, smul_zero, hsum,
    ← (hd _).lineDeriv_eq_fderiv]
  -- the distribution function is constant along the trajectory
  have hline (r : ℝ) : ↿(freeStreaming f₀) ((t, x, v) + r • ((1 : Time), basis.repr.symm v,
      (0 : EuclideanSpace ℝ (Fin 3)))) = freeStreaming f₀ t x v := by
    change f₀ (x + r • basis.repr.symm v - (t + r • (1 : Time)).val •
      basis.repr.symm (v + r • 0)) (v + r • 0) = _
    rw [smul_zero, add_zero, freeStreaming, Time.add_val, Time.smul_real_val, Time.one_val, mul_one,
      add_smul]
    congr 1
    abel
  simp only [lineDeriv, hline, _root_.deriv_const]
  rfl

/-- The flow of free particles preserves the volume in phase space. -/
lemma measurePreserving_freeStreaming (t : Time) :
    MeasurePreserving fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      (z.1 - t.val • basis.repr.symm z.2, z.2) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 3) × Space =>
      z.2 - t.val • basis.repr.symm z.1 :=
    continuous_snd.sub ((basis.repr.symm.continuous.comp continuous_fst).fun_const_smul _)
  have h : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 3) × Space =>
      (z.1, z.2 - t.val • basis.repr.symm z.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun v x => x - t.val • basis.repr.symm v) hc.measurable
      (Eventually.of_forall fun v => (measurePreserving_sub_right volume _).map_eq)
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

/-!

## B. The Fourier transform of the density

-/

/-- Free streaming multiplies the Fourier transform with respect to the position, at a fixed
velocity, by a phase. -/
lemma fourier_freeStreaming (f₀ : Space → VelocityDistribution) (t : Time)
    (v : EuclideanSpace ℝ (Fin 3)) (k : Space) :
    𝓕 (fun x => (freeStreaming f₀ t x v : ℂ)) k =
      𝐞 (-inner ℝ v (t.val • basis.repr k)) • 𝓕 (fun x => (f₀ x v : ℂ)) k := by
  set w : Space := t.val • basis.repr.symm v with hw
  have hinner : inner ℝ v (t.val • basis.repr k) = inner ℝ w k := by
    rw [hw, inner_smul_left, inner_smul_right, ← basis.repr.inner_map_map (basis.repr.symm v),
      LinearIsometryEquiv.apply_symm_apply]
    simp
  have h := integral_sub_right_eq_self (μ := volume)
    (fun x : Space => 𝐞 (-inner ℝ (x + w) k) • (f₀ x v : ℂ)) w
  simp only [sub_add_cancel] at h
  rw [hinner, Real.fourier_eq, Real.fourier_eq, Circle.smul_def, ← integral_smul]
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    smul_eq_mul]
  ring

/-- The Fourier transform of the density of free particles at time `t` and at the wavevector `k`. It
is the Fourier transform of the initial distribution function with respect to the position, at `k`,
and with respect to the velocity, at `t k`. -/
lemma fourier_density_freeStreaming {f₀ : Space → VelocityDistribution} (hf : Integrable ↿f₀)
    (t : Time) (k : Space) :
    𝓕 (fun x => (density (freeStreaming f₀ t x) : ℂ)) k =
      𝓕 (fun v => 𝓕 (fun x => (f₀ x v : ℂ)) k) (t.val • basis.repr k) := by
  have hft : Integrable fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      (freeStreaming f₀ t z.1 z.2 : ℂ) :=
    ((measurePreserving_freeStreaming t).integrable_comp_of_integrable hf).ofReal
  have hint : Integrable (Function.uncurry fun (x : Space) (v : EuclideanSpace ℝ (Fin 3)) =>
      𝐞 (-inner ℝ x k) • (freeStreaming f₀ t x v : ℂ)) (volume.prod volume) := by
    refine hft.bdd_smul (φ := fun z : Space × EuclideanSpace ℝ (Fin 3) =>
      (𝐞 (-inner ℝ z.1 k) : ℂ)) 1 ?_ (Eventually.of_forall fun z => (Circle.norm_coe _).le)
    exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_fst.inner continuous_const).neg)).aestronglyMeasurable
  rw [Real.fourier_eq, Real.fourier_eq]
  simp only [density, ← integral_complex_ofReal, Circle.smul_def, ← integral_smul]
  simp only [← Circle.smul_def]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun v => fourier_freeStreaming f₀ t v k)

/-!

## C. Phase mixing

-/

/-- Phase mixing. The Fourier transform of the density of free particles at a nonzero wavevector
tends to zero for large times. -/
lemma tendsto_fourier_density_freeStreaming {f₀ : Space → VelocityDistribution}
    (hf : Integrable ↿f₀) {k : Space} (hk : k ≠ 0) :
    Tendsto (fun t : Time => 𝓕 (fun x => (density (freeStreaming f₀ t x) : ℂ)) k) atTop (𝓝 0) := by
  simp only [fourier_density_freeStreaming hf]
  have h1 : Tendsto (𝓕 fun v => 𝓕 (fun x => (f₀ x v : ℂ)) k) (cocompact _) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  refine h1.comp ?_
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have ht : Tendsto Time.val atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_ge_atTop (⟨b⟩ : Time)
  have h2 := (tendsto_abs_atTop_atTop.comp ht).atTop_mul_const (norm_pos_iff.mpr hk)
  refine h2.congr fun t => ?_
  rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, Function.comp_apply]

/-- If the Fourier transform with respect to the position of the initial distribution function has
`N` integrable derivatives with respect to the velocity, then the Fourier transform of the density
decays at least as fast as `t^(-N)`. -/
lemma norm_fourier_density_freeStreaming_le {f₀ : Space → VelocityDistribution}
    (hf : Integrable ↿f₀) {k : Space} (hk : k ≠ 0) {N : ℕ}
    (hg : ContDiff ℝ N fun v => 𝓕 (fun x => (f₀ x v : ℂ)) k)
    (hgi : ∀ j ≤ N, Integrable (iteratedFDeriv ℝ j fun v => 𝓕 (fun x => (f₀ x v : ℂ)) k))
    {t : Time} (ht : 0 < t.val) :
    ‖𝓕 (fun x => (density (freeStreaming f₀ t x) : ℂ)) k‖ ≤
      (∫ v, ‖iteratedFDeriv ℝ N (fun v => 𝓕 (fun x => (f₀ x v : ℂ)) k) v‖) /
        (2 * π * t.val * ‖k‖) ^ N := by
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h := Real.pow_mul_norm_fourier_le hg hgi (t.val • basis.repr k)
  rw [fourier_density_freeStreaming hf, le_div_iff₀ (by positivity), mul_comm]
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht, LinearIsometryEquiv.norm_map,
    ← mul_assoc] at h

/-!

## D. Conservation of norms

-/

/-- The norms of the distribution function on phase space do not change during free streaming. -/
lemma eLpNorm_freeStreaming {f₀ : Space → VelocityDistribution} {p : ENNReal}
    (hf : AEStronglyMeasurable ↿f₀) (t : Time) :
    eLpNorm ↿(freeStreaming f₀ t) p = eLpNorm ↿f₀ p :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_freeStreaming t)

end KineticTheory
