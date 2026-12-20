/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-!

# Free streaming and phase mixing

Density perturbations of free particles decay because the velocities differ.

## i. Overview

Particles without forces move with constant velocity. In one dimension with period `L` the
distribution function at time `t` is `f (x - v t, v)` if it was `f (x, v)` initially. Particles with
different velocities move apart, and the perturbations of the density decay, although the
distribution function does not.

The Fourier coefficient of the density with wavenumber `2 π n / L` at time `t` is the Fourier
transform with respect to velocity of the same coefficient of the initial distribution function, at
the frequency `n t / L`. It tends to zero for `n ≠ 0`. The rate of decay depends on the smoothness
in velocity. The norms of the distribution function on phase space do not change.

## ii. Key results

- `KineticTheory.freeStreaming` : The distribution function of free particles.
- `KineticTheory.fourierCoeff_density_freeStreaming` : The Fourier coefficients of the density.
- `KineticTheory.tendsto_fourierCoeff_density_freeStreaming` : Phase mixing.
- `KineticTheory.norm_fourierCoeff_density_freeStreaming_le` : A rate of decay.
- `KineticTheory.eLpNorm_freeStreaming` : The conservation of the norms on phase space.

## iii. Table of contents

- A. Free streaming
- B. The Fourier coefficients of the density
- C. Phase mixing
- D. Conservation of norms

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory Filter Topology FourierTransform

open scoped Real

variable {L : ℝ}

/-!

## A. Free streaming

-/

/-- The distribution function at time `t` of free particles with positions on a circle of length
`L`, for the initial distribution function `f`. -/
def freeStreaming (f : AddCircle L × ℝ → ℂ) (t : ℝ) (z : AddCircle L × ℝ) : ℂ :=
  f (z.1 - ((z.2 * t : ℝ) : AddCircle L), z.2)

/-- Free streaming does not change the distribution function at the initial time. -/
@[simp]
lemma freeStreaming_zero (f : AddCircle L × ℝ → ℂ) : freeStreaming f 0 = f := by
  funext z
  simp [freeStreaming]

/-- Free streaming for the time `t₁` and then `t₂` is free streaming for the time `t₁ + t₂`. -/
lemma freeStreaming_freeStreaming (f : AddCircle L × ℝ → ℂ) (t₁ t₂ : ℝ) :
    freeStreaming (freeStreaming f t₁) t₂ = freeStreaming f (t₁ + t₂) := by
  funext z
  simp only [freeStreaming, mul_add, AddCircle.coe_add]
  congr 2
  abel

/-- Free streaming satisfies the kinetic equation without forces, `∂f/∂t + v ∂f/∂x = 0`. If the
initial distribution function has the derivative `g'` with respect to the position at `x - v t`,
then `g'` is the derivative with respect to the position at `x` at the time `t`, and `-v g'` is the
derivative with respect to time. -/
lemma hasDerivAt_freeStreaming {f : AddCircle L × ℝ → ℂ} {g' : ℂ} {t x v : ℝ}
    (hg : HasDerivAt (fun y : ℝ => f ((y : AddCircle L), v)) g' (x - v * t)) :
    HasDerivAt (fun t => freeStreaming f t ((x : AddCircle L), v)) (-(v * g')) t ∧
      HasDerivAt (fun x : ℝ => freeStreaming f t ((x : AddCircle L), v)) g' x := by
  simp only [freeStreaming, ← AddCircle.coe_sub]
  constructor
  · have h := hg.scomp t (((hasDerivAt_id t).const_mul v).const_sub x)
    refine h.congr_deriv ?_
    simp
  · have h := hg.scomp x ((hasDerivAt_id x).sub_const (v * t))
    refine h.congr_deriv ?_
    simp

variable [hL : Fact (0 < L)]

/-- The flow of free particles preserves the measure on phase space. -/
lemma measurePreserving_freeStreaming (t : ℝ) :
    MeasurePreserving
      (fun z : AddCircle L × ℝ => (z.1 - ((z.2 * t : ℝ) : AddCircle L), z.2))
      (AddCircle.haarAddCircle.prod volume) (AddCircle.haarAddCircle.prod volume) := by
  have h : MeasurePreserving
      (fun z : ℝ × AddCircle L => (z.1, z.2 - ((z.1 * t : ℝ) : AddCircle L)))
      (volume.prod AddCircle.haarAddCircle) (volume.prod AddCircle.haarAddCircle) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun v x =>
      x - ((v * t : ℝ) : AddCircle L)) ?_ (Eventually.of_forall fun v =>
        (measurePreserving_sub_right _ _).map_eq)
    have hc : Continuous fun z : ℝ × AddCircle L => z.2 - ((z.1 * t : ℝ) : AddCircle L) :=
      continuous_snd.sub ((AddCircle.continuous_mk' L).comp (by fun_prop))
    exact hc.measurable
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

/-!

## B. The Fourier coefficients of the density

-/

/-- Free streaming multiplies the Fourier coefficients at a fixed velocity by a phase. -/
lemma fourierCoeff_freeStreaming (f : AddCircle L × ℝ → ℂ) (t v : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (fun x => freeStreaming f t (x, v)) n =
      AddCircle.fourier (-n) ((v * t : ℝ) : AddCircle L) *
        AddCircle.fourierCoeff (fun x => f (x, v)) n := by
  have h := integral_sub_right_eq_self (μ := AddCircle.haarAddCircle (T := L))
    (fun x : AddCircle L => AddCircle.fourier (-n) (x + ((v * t : ℝ) : AddCircle L)) • f (x, v))
    ((v * t : ℝ) : AddCircle L)
  simp only [sub_add_cancel] at h
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_const_mul]
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  have hadd : AddCircle.fourier (-n) (x + ((v * t : ℝ) : AddCircle L)) =
      AddCircle.fourier (-n) x * AddCircle.fourier (-n) ((v * t : ℝ) : AddCircle L) := by
    simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [hadd, smul_eq_mul]
  ring

/-- The Fourier coefficient of the density of free particles at time `t` is the Fourier transform
with respect to velocity of the coefficient of the initial distribution function. -/
lemma fourierCoeff_density_freeStreaming {f : AddCircle L × ℝ → ℂ}
    (hf : Integrable f (AddCircle.haarAddCircle.prod volume)) (t : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (fun x => ∫ v, freeStreaming f t (x, v)) n =
      𝓕 (fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n) (n * t / L) := by
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.out.ne'
  have hft : Integrable (freeStreaming f t) (AddCircle.haarAddCircle.prod volume) :=
    (measurePreserving_freeStreaming t).integrable_comp_of_integrable hf
  have hint : Integrable (Function.uncurry fun (x : AddCircle L) (v : ℝ) =>
      AddCircle.fourier (-n) x • freeStreaming f t (x, v))
        (AddCircle.haarAddCircle.prod volume) := by
    refine hft.bdd_smul (φ := fun z : AddCircle L × ℝ => AddCircle.fourier (-n) z.1) 1 ?_ ?_
    · exact ((AddCircle.fourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by simp [AddCircle.fourier_apply]
  rw [AddCircle.fourierCoeff, Real.fourier_real_eq_integral_exp_smul]
  simp only [← integral_smul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  refine (fourierCoeff_freeStreaming f t v n).trans ?_
  rw [AddCircle.fourier_coe_apply]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-!

## C. Phase mixing

-/

/-- Phase mixing. Every Fourier coefficient of the density of free particles with nonzero wavenumber
tends to zero for large times. -/
lemma tendsto_fourierCoeff_density_freeStreaming {f : AddCircle L × ℝ → ℂ}
    (hf : Integrable f (AddCircle.haarAddCircle.prod volume)) {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun t => AddCircle.fourierCoeff (fun x => ∫ v, freeStreaming f t (x, v)) n) atTop
      (𝓝 0) := by
  simp only [fourierCoeff_density_freeStreaming hf]
  refine (Real.zero_at_infty_fourier _).comp ?_
  have hc : (n / L : ℝ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) hL.out.ne'
  have h : Tendsto (fun t : ℝ => n / L * t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ _ hc).isClosedEmbedding.tendsto_cocompact
  refine (h.mono_left atTop_le_cocompact).congr fun t => ?_
  ring

/-- If the Fourier coefficient of the initial distribution function has an integrable derivative
with respect to velocity, the coefficient of the density decays at least as fast as `1 / t`. -/
lemma norm_fourierCoeff_density_freeStreaming_le {f : AddCircle L × ℝ → ℂ}
    (hf : Integrable f (AddCircle.haarAddCircle.prod volume)) {n : ℤ} (hn : n ≠ 0) {t : ℝ}
    (ht : 0 < t) (hg : Integrable fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n)
    (hd : Differentiable ℝ fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n)
    (hg' : Integrable (deriv fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n)) :
    ‖AddCircle.fourierCoeff (fun x => ∫ v, freeStreaming f t (x, v)) n‖ ≤
      L / (2 * π * |(n : ℝ)| * t) *
        ∫ v, ‖deriv (fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n) v‖ := by
  have hLp := hL.out
  have hn' : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  rw [fourierCoeff_density_freeStreaming hf]
  set g := fun v => AddCircle.fourierCoeff (fun x => f (x, v)) n
  have h := congrFun (Real.fourier_deriv hg hd hg') (n * t / L)
  have hb : ‖𝓕 (deriv g) (n * t / L)‖ ≤ ∫ v, ‖deriv g v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hw : |(n * t / L : ℝ)| = |(n : ℝ)| * t / L := by
    rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos hLp]
  have hc : ‖(2 * π * Complex.I * ((n * t / L : ℝ) : ℂ) : ℂ)‖ = 2 * π * (|(n : ℝ)| * t / L) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hw, abs_of_pos Real.pi_pos]
    simp
  rw [h, norm_smul, hc] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = L * (2 * π * (|(n : ℝ)| * t / L) * ‖𝓕 g (n * t / L)‖) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hLp.le

/-!

## D. Conservation of norms

-/

/-- The norms of the distribution function on phase space do not change during free streaming, so
that phase mixing moves the perturbation to small scales in velocity without reducing it. -/
lemma eLpNorm_freeStreaming {f : AddCircle L × ℝ → ℂ} {p : ENNReal}
    (hf : AEStronglyMeasurable f (AddCircle.haarAddCircle.prod volume)) (t : ℝ) :
    eLpNorm (freeStreaming f t) p (AddCircle.haarAddCircle.prod volume) =
      eLpNorm f p (AddCircle.haarAddCircle.prod volume) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_freeStreaming t)

end KineticTheory
