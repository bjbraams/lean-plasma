/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
/-!

# Velocity moments of a distribution function

The density, mean velocity, pressure tensor and heat flux of a distribution.

## i. Overview

In kinetic theory a gas of particles of mass `m` is described by a distribution function. At a
fixed time and position this is a function `f` of the velocity, and `f v` is the number of
particles per unit volume of position space and per unit volume of velocity space. The fluid
quantities are the moments of `f`: the density `n`, the mean velocity `u`, the pressure tensor and
the heat flux. The last two are formed with the velocity `v - u` relative to the mean.

The momentum flux and the energy density are moments formed with the velocity `v` itself. They
separate into a part due to the mean flow and a part due to the pressure.

The moments that carry momentum or energy contain the particle mass `m`, a real number. The
definitions make sense for every `m`.

## ii. Key results

All names are in the namespace `Plasma.KineticTheory`.

- `VelocityDistribution` : The type of distribution functions in velocity space.
- `VelocityDistribution.density`, `VelocityDistribution.meanVelocity`,
  `VelocityDistribution.pressureTensor`, `VelocityDistribution.heatFlux` : The moments.
- `VelocityDistribution.momentumFlux_eq` : The momentum flux is the sum of `m n u u` and the
  pressure tensor.
- `VelocityDistribution.kineticEnergyDensity_eq` : The kinetic energy density is the sum of
  `m n |u|² / 2` and `3 p / 2`.
- `VelocityDistribution.heatFlux_eq_zero_of_symmetric` : The heat flux vanishes for a distribution
  that is symmetric about its mean velocity.
- `VelocityDistribution.pressureTensor_posSemidef` : The pressure tensor of a nonnegative
  distribution is positive semidefinite for `0 ≤ m`.
- `VelocityDistribution.energyFlux_eq` : The energy flux is the sum of the energy carried by the
  mean flow, the work done by the pressure and the heat flux.

## iii. Table of contents

- A. The moments
- B. Integrability
- C. The momentum flux and the energy density
- D. Symmetric distributions
- E. Nonnegative distributions
- F. The energy flux

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 5.1,
  equations (5.1.4) to (5.1.7) on page 149 for the density, the average velocity, the kinetic
  energy density and the pressure tensor, and section 5.4, equation (5.4.11) on page 159 for the
  decomposition of the momentum flux and equation (5.4.31) on page 162 for the energy flux.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Plasma

namespace KineticTheory

open MeasureTheory InnerProductSpace

/-- A distribution function in velocity space at a fixed time and position. Its value is a number of
particles per unit volume of position space and per unit volume of velocity space. -/
abbrev VelocityDistribution := EuclideanSpace ℝ (Fin 3) → ℝ

namespace VelocityDistribution

variable (f : VelocityDistribution) (m : ℝ)

/-!

## A. The moments

-/

/-- The number density `∫ f dv`. -/
noncomputable def density : ℝ := ∫ v, f v

/-- The mean velocity `(∫ v f dv) / n`, defined by components. It is zero if the density
vanishes. -/
noncomputable def meanVelocity : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (∫ v, v i * f v) / density f

/-- The momentum flux `m ∫ v v f dv`. -/
noncomputable def momentumFlux : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => m * ∫ v, v i * v j * f v

/-- The pressure tensor `m ∫ (v - u) (v - u) f dv`, where `u` is the mean velocity. -/
noncomputable def pressureTensor : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => m * ∫ v, (v i - meanVelocity f i) * (v j - meanVelocity f j) * f v

/-- The scalar pressure, one third of the trace of the pressure tensor. -/
noncomputable def pressure : ℝ := (pressureTensor f m).trace / 3

/-- The heat flux `(m / 2) ∫ |v - u|² (v - u) f dv`, defined by components. -/
noncomputable def heatFlux : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    m / 2 * ∫ v, ‖v - meanVelocity f‖ ^ 2 * (v i - meanVelocity f i) * f v

/-- The density of kinetic energy, `∫ (m |v|² / 2) f dv`. -/
noncomputable def kineticEnergyDensity : ℝ := ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * f v

/-- The components of the mean velocity. -/
lemma meanVelocity_apply (i : Fin 3) :
    meanVelocity f i = (∫ v, v i * f v) / density f := rfl

/-- The components of the pressure tensor. -/
lemma pressureTensor_apply (i j : Fin 3) : pressureTensor f m i j =
    m * ∫ v, (v i - meanVelocity f i) * (v j - meanVelocity f j) * f v := rfl

/-- The pressure tensor is symmetric. -/
lemma pressureTensor_transpose : (pressureTensor f m).transpose = pressureTensor f m := by
  ext i j
  simp only [Matrix.transpose_apply, pressureTensor_apply]
  congr 2
  funext v
  ring

/-!

## B. Integrability

-/

variable {f}

/-- The second moments exist if the density and the kinetic energy are finite. -/
lemma integrable_apply_mul_apply_mul (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (i j : Fin 3) :
    Integrable fun v => v i * v j * f v := by
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => v i * v j) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i * v j).aestronglyMeasurable
  refine h2.mono (hm.mul h0.aestronglyMeasurable) (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_norm, sq]
  gcongr
  · exact PiLp.norm_apply_le v i
  · exact PiLp.norm_apply_le v j

/-- The first moments exist if the density and the kinetic energy are finite. -/
lemma integrable_apply_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (i : Fin 3) : Integrable fun v => v i * f v := by
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => v i) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i).aestronglyMeasurable
  refine (h0.norm.add h2.norm).mono' (hm.mul h0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => ?_)
  have hv : ‖v i‖ ≤ 1 + ‖v‖ ^ 2 := by
    nlinarith [PiLp.norm_apply_le v i, sq_nonneg (‖v‖ - 1), norm_nonneg v]
  calc ‖v i * f v‖ = ‖v i‖ * ‖f v‖ := norm_mul _ _
    _ ≤ (1 + ‖v‖ ^ 2) * ‖f v‖ := by gcongr
    _ = ‖f v‖ + ‖‖v‖ ^ 2 * f v‖ := by rw [norm_mul, norm_pow, norm_norm]; ring

/-!

## C. The momentum flux and the energy density

-/

/-- The particle flux is the product of the density and the mean velocity. -/
lemma integral_apply_mul (hn : density f ≠ 0) (i : Fin 3) :
    ∫ v, v i * f v = density f * meanVelocity f i := by
  rw [meanVelocity_apply, mul_div_cancel₀ _ hn]

/-- The momentum flux is the sum of the flux `m n u u` carried by the mean flow and the pressure
tensor. -/
lemma momentumFlux_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hn : density f ≠ 0) (i j : Fin 3) :
    momentumFlux f m i j =
      m * density f * meanVelocity f i * meanVelocity f j + pressureTensor f m i j := by
  set u := meanVelocity f with hu
  have hij := integrable_apply_mul_apply_mul h0 h2 i j
  have hi := (integrable_apply_mul h0 h2 i).const_mul (u j)
  have hj := (integrable_apply_mul h0 h2 j).const_mul (u i)
  have hsplit : ∫ v, (v i - u i) * (v j - u j) * f v =
      (∫ v, v i * v j * f v) - u j * (∫ v, v i * f v) - u i * (∫ v, v j * f v) +
        u i * u j * ∫ v, f v := by
    have h1 : Integrable fun v => v i * v j * f v - u j * (v i * f v) := hij.sub hi
    have h3 : Integrable fun v => v i * v j * f v - u j * (v i * f v) - u i * (v j * f v) :=
      h1.sub hj
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub hij hi,
      ← integral_sub h1 hj, ← integral_add h3 (h0.const_mul _)]
    congr 1
    funext v
    ring
  have hd : ∫ v, f v = density f := rfl
  rw [pressureTensor_apply, ← hu, hsplit, integral_apply_mul hn, integral_apply_mul hn, ← hu, hd,
    momentumFlux, Matrix.of_apply]
  ring

/-- The kinetic energy density is half the trace of the momentum flux. -/
lemma kineticEnergyDensity_eq_trace (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    kineticEnergyDensity f m = (momentumFlux f m).trace / 2 := by
  have h (i : Fin 3) := integrable_apply_mul_apply_mul h0 h2 i i
  have h01 : Integrable fun v => v 0 * v 0 * f v + v 1 * v 1 * f v := (h 0).add (h 1)
  simp only [kineticEnergyDensity, momentumFlux, Matrix.trace_fin_three, Matrix.of_apply]
  rw [← mul_add, ← mul_add, ← integral_add (h 0) (h 1), ← integral_add h01 (h 2),
    mul_div_right_comm, ← integral_const_mul]
  congr 1
  funext v
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The kinetic energy density is the sum of the energy `m n |u|² / 2` of the mean flow and the
internal energy `3 p / 2`. -/
lemma kineticEnergyDensity_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hn : density f ≠ 0) :
    kineticEnergyDensity f m =
      density f * (1 / 2 * m * ‖meanVelocity f‖ ^ 2) + 3 / 2 * pressure f m := by
  rw [kineticEnergyDensity_eq_trace m h0 h2, pressure,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Matrix.trace_fin_three, Matrix.trace_fin_three, momentumFlux_eq m h0 h2 hn,
    momentumFlux_eq m h0 h2 hn, momentumFlux_eq m h0 h2 hn]
  ring

/-!

## D. Symmetric distributions

-/

/-- The heat flux vanishes for a distribution that is symmetric about its mean velocity. -/
lemma heatFlux_eq_zero_of_symmetric
    (h : ∀ w, f (meanVelocity f - w) = f (meanVelocity f + w)) : heatFlux f m = 0 := by
  ext i
  set u := meanVelocity f with hu
  have hodd : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * f v = 0 := by
    have hshift : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * f v = ∫ w, ‖w‖ ^ 2 * w i * f (u + w) := by
      rw [← integral_add_left_eq_self _ u]
      simp
    have hneg : ∫ w, ‖w‖ ^ 2 * w i * f (u + w) = -∫ w, ‖w‖ ^ 2 * w i * f (u + w) := by
      refine (integral_neg_eq_self (fun w => ‖w‖ ^ 2 * w i * f (u + w)) volume).symm.trans ?_
      rw [← integral_neg]
      congr 1
      funext w
      rw [norm_neg, ← sub_eq_add_neg, h, PiLp.neg_apply]
      ring
    rw [hshift]
    linarith
  simp only [heatFlux, ← hu, hodd, mul_zero, PiLp.zero_apply]

/-!

## E. Nonnegative distributions

-/

/-- A nonnegative distribution with vanishing density vanishes at almost every velocity. -/
lemma ae_eq_zero_of_density_eq_zero (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f)
    (hn : density f = 0) : f =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg hf h0).mp hn

/-- The centred second moments exist if the density and the kinetic energy are finite. -/
lemma integrable_sub_mul_sub_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable fun v => (v i - u i) * (v j - u j) * f v := by
  have h := ((integrable_apply_mul_apply_mul h0 h2 i j).sub
    ((integrable_apply_mul h0 h2 i).const_mul (u j))).sub
      ((integrable_apply_mul h0 h2 j).const_mul (u i)) |>.add (h0.const_mul (u i * u j))
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The quadratic form of the pressure tensor is the mean of `m (a ⬝ (v - u))²`. -/
lemma dotProduct_pressureTensor_mulVec (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (a : Fin 3 → ℝ) :
    a ⬝ᵥ (pressureTensor f m).mulVec a =
      m * ∫ v, (∑ i, a i * (v i - meanVelocity f i)) ^ 2 * f v := by
  set u := meanVelocity f with hu
  have hint (i j : Fin 3) := (integrable_sub_mul_sub_mul h0 h2 u i j).const_mul (a i * a j)
  have hsum (v : EuclideanSpace ℝ (Fin 3)) : (∑ i, a i * (v i - u i)) ^ 2 * f v =
      ∑ i, ∑ j, a i * a j * ((v i - u i) * (v j - u j) * f v) := by
    simp only [Fin.sum_univ_three]
    ring
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, integral_const_mul, dotProduct,
    Matrix.mulVec, pressureTensor_apply, ← hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pressure tensor of a nonnegative distribution is positive semidefinite. -/
lemma pressureTensor_posSemidef (hm : 0 ≤ m) (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) : (pressureTensor f m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact pressureTensor_transpose f m
  · rw [star_trivial, dotProduct_pressureTensor_mulVec m h0 h2]
    exact mul_nonneg hm (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf v))

/-- The scalar pressure is the mean of `m |v - u|² / 3`. -/
lemma pressure_eq_integral (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    pressure f m = m / 3 * ∫ v, ‖v - meanVelocity f‖ ^ 2 * f v := by
  set u := meanVelocity f with hu
  have h (i : Fin 3) := integrable_sub_mul_sub_mul h0 h2 u i i
  have h01 : Integrable fun v => (v 0 - u 0) * (v 0 - u 0) * f v +
    (v 1 - u 1) * (v 1 - u 1) * f v := (h 0).add (h 1)
  have hs : ∫ v, ‖v - u‖ ^ 2 * f v = (∫ v, (v 0 - u 0) * (v 0 - u 0) * f v) +
      (∫ v, (v 1 - u 1) * (v 1 - u 1) * f v) + ∫ v, (v 2 - u 2) * (v 2 - u 2) * f v := by
    rw [← integral_add (h 0) (h 1), ← integral_add h01 (h 2)]
    congr 1
    funext v
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    ring
  rw [pressure, Matrix.trace_fin_three, hs]
  simp only [pressureTensor_apply, ← hu]
  ring

/-!

## F. The energy flux

-/

variable (f) in
/-- The flux of kinetic energy `∫ (m |v|² / 2) v f dv`, defined by components. -/
noncomputable def energyFlux : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * v i * f v

/-- The integrand of the second moment relative to the velocity `u` is integrable. -/
lemma integrable_norm_sub_sq_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (u : EuclideanSpace ℝ (Fin 3)) : Integrable fun v => ‖v - u‖ ^ 2 * f v := by
  have h := ((integrable_sub_mul_sub_mul h0 h2 u 0 0).add
    (integrable_sub_mul_sub_mul h0 h2 u 1 1)).add (integrable_sub_mul_sub_mul h0 h2 u 2 2)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  ring

/-- The integrand of a first moment relative to the velocity component `c` is integrable. -/
lemma integrable_sub_apply_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (c : ℝ) (j : Fin 3) : Integrable fun v => (v j - c) * f v := by
  simp only [sub_mul]
  exact (integrable_apply_mul h0 h2 j).sub (h0.const_mul c)

/-- The first moments relative to the mean velocity are zero. -/
lemma integral_sub_meanVelocity_mul (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (hn : density f ≠ 0) (j : Fin 3) :
    ∫ v, (v j - meanVelocity f j) * f v = 0 := by
  have hd : ∫ v, f v = density f := rfl
  simp only [sub_mul]
  rw [integral_sub (integrable_apply_mul h0 h2 j) (h0.const_mul _), integral_const_mul,
    integral_apply_mul hn, hd]
  ring

/-- The energy flux is the sum of the energy `(m n |u|² / 2 + 3 p / 2) u` carried by the mean flow,
the work `P u` done by the pressure and the heat flux. -/
lemma energyFlux_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (h3 : ∀ i, Integrable fun v => ‖v - meanVelocity f‖ ^ 2 * (v i - meanVelocity f i) * f v)
    (hn : density f ≠ 0) (i : Fin 3) :
    energyFlux f m i =
      (density f * (1 / 2 * m * ‖meanVelocity f‖ ^ 2) + 3 / 2 * pressure f m) * meanVelocity f i +
        ∑ j, pressureTensor f m i j * meanVelocity f j + heatFlux f m i := by
  have hp := pressure_eq_integral m h0 h2
  set u := meanVelocity f with hu
  have hc (j : Fin 3) := integrable_sub_mul_sub_mul h0 h2 u i j
  have hw := integrable_norm_sub_sq_mul h0 h2 u
  have h1 (j : Fin 3) := integrable_sub_apply_mul h0 h2 (u j) j
  have h1z (j : Fin 3) : ∫ v, (v j - u j) * f v = 0 := integral_sub_meanVelocity_mul h0 h2 hn j
  -- The energy flux is expanded in powers of the velocity relative to the mean.
  have hsplit (v : EuclideanSpace ℝ (Fin 3)) : 1 / 2 * m * ‖v‖ ^ 2 * v i * f v =
      m / 2 * (‖v - u‖ ^ 2 * (v i - u i) * f v) + m / 2 * u i * (‖v - u‖ ^ 2 * f v) +
        (∑ j, m * u j * ((v i - u i) * (v j - u j) * f v)) +
        (∑ j, m * u i * u j * ((v j - u j) * f v)) +
        1 / 2 * m * ‖u‖ ^ 2 * ((v i - u i) * f v) + 1 / 2 * m * ‖u‖ ^ 2 * u i * f v := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      PiLp.sub_apply]
    ring
  have hA := (h3 i).const_mul (m / 2)
  have hB := hw.const_mul (m / 2 * u i)
  have hCj (j : Fin 3) := (hc j).const_mul (m * u j)
  have hDj (j : Fin 3) := (h1 j).const_mul (m * u i * u j)
  have hC := integrable_finsetSum Finset.univ fun j _ => hCj j
  have hD := integrable_finsetSum Finset.univ fun j _ => hDj j
  have hE := (h1 i).const_mul (1 / 2 * m * ‖u‖ ^ 2)
  have hF := h0.const_mul (1 / 2 * m * ‖u‖ ^ 2 * u i)
  have hd : ∫ v, f v = density f := rfl
  have hval : energyFlux f m i = ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * v i * f v := rfl
  simp only [hval, hsplit]
  rw [integral_add (by exact (((hA.add hB).add hC).add hD).add hE) hF,
    integral_add (by exact ((hA.add hB).add hC).add hD) hE,
    integral_add (by exact (hA.add hB).add hC) hD, integral_add (by exact hA.add hB) hC,
    integral_add hA hB, integral_finsetSum _ fun j _ => hCj j,
    integral_finsetSum _ fun j _ => hDj j]
  simp only [integral_const_mul, h1z, hd, hp, heatFlux, ← hu, pressureTensor_apply,
    Fin.sum_univ_three]
  ring

end VelocityDistribution

end KineticTheory

end Plasma
